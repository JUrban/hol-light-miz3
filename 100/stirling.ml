(* ========================================================================= *)
(* Stirling's approximation.                                                 *)
(* ========================================================================= *)

needs "Library/analysis.ml";;
needs "Library/transc.ml";;

override_interface("-->",`(tends_num_real)`);;

(* ------------------------------------------------------------------------- *)
(* This is a handy induction for Wallis's product below.                     *)
(* ------------------------------------------------------------------------- *)

let ODDEVEN_INDUCT = Miz3_inline.prove
 (`!P. P 0 /\ P 1 /\ (!n. P n ==> P(n + 2)) ==> !n. P n`,
  ("@binding:100/stirling.ml:14:4:ODDEVEN_INDUCT:0", {miz|!(P:num->bool).
    (P:num->bool) 0 /\
    (P:num->bool) 1 /\
    (!(n:num). (P:num->bool) (n:num) ==> (P:num->bool) ((n:num) + 2))
    ==> (!(n:num). (P:num->bool) (n:num)) [1]
proof
  let P be num->bool;
  (!(n:num). (P:num->bool) (n:num) ==> (P:num->bool) ((n:num) + 2))
  ==> (P:num->bool) 1
  ==> (P:num->bool) 0
  ==> (!(n:num). (P:num->bool) (n:num)) [2]
  proof
    assume !(n:num).
               (P:num->bool) (n:num) ==> (P:num->bool) ((n:num) + 2) [3];
    assume (P:num->bool) 1 [4];
    assume (P:num->bool) 0 [5];
    (P:num->bool) (0 + 1) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [ARITH]),5,4,3;
    (P:num->bool) 0 /\ (P:num->bool) (0 + 1) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [ADD1; GSYM ADD_ASSOC]),5,4,3,6;
    !(n:num).
        (P:num->bool) (n:num) /\ (P:num->bool) ((n:num) + 1)
        ==> (P:num->bool) ((SUC:num->num) (n:num)) /\
            (P:num->bool) ((SUC:num->num) (n:num) + 1) [8]
    proof
      let n be num;
      assume (P:num->bool) (n:num) /\ (P:num->bool) ((n:num) + 1) [9];
      (P:num->bool) ((n:num) + 1 + 1) [10]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [ARITH]),5,4,3,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [ADD1; GSYM ADD_ASSOC]),5,4,3,9,10;
    !(n:num). (P:num->bool) (n:num) /\ (P:num->bool) ((n:num) + 1) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (INDUCT_TAC),5,4,3,7,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBGOAL_THEN (parse_term "!n. P n /\\ P(n + 1)") (fun th -> MESON_TAC [th])),5,4,3,11;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A particular limit we need below.                                         *)
(* ------------------------------------------------------------------------- *)

let LN_LIM_BOUND = Miz3_inline.prove
 (`!n. ~(n = 0) ==> abs(&n * ln(&1 + &1 / &n) - &1) <= &1 / (&2 * &n)`,
  ("@binding:100/stirling.ml:25:4:LN_LIM_BOUND:0", {miz|!(n:num).
    ~((n:num) = 0)
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
         ((ln:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(n:num))))))
        ((real_of_num:num->real)1)))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_of_num:num->real)(n:num)))) [1]
proof
  let n be num;
  assume ~((n:num) = 0) [2];
  !(t:real).
      (ln:real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(n:num)))) =
      (real_add:real->real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_pow:real->num->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
        1)
       ((real_div:real->real->real)
        ((real_pow:real->num->real)
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(n:num)))
        0)
       ((real_of_num:num->real)0)))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real)
        ((real_neg:real->real) ((real_of_num:num->real)1))
       2)
      ((real_div:real->real->real)
       ((real_pow:real->num->real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)(n:num)))
       1)
      ((real_of_num:num->real)1))))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real)
        ((real_neg:real->real) ((real_of_num:num->real)1))
       3)
      ((real_div:real->real->real)
       ((real_pow:real->num->real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)(n:num)))
       2)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_pow:real->num->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       (t:real))
      2))))
      ==> (real_lt:real->real->bool) (t:real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(n:num)))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (t:real)
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((ln:real->real)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(n:num))))))
          ((real_of_num:num->real)1)))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_of_num:num->real)(n:num)))) [3]
  proof
    let t be real;
    assume (ln:real->real)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(n:num)))) =
           (real_add:real->real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             1)
            ((real_div:real->real->real)
             ((real_pow:real->num->real)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(n:num)))
             0)
            ((real_of_num:num->real)0)))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            2)
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num)))
            1)
           ((real_of_num:num->real)1))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            3)
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num)))
            2)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_pow:real->num->real)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            (t:real))
           2)))) [4];
    assume (real_lt:real->real->bool) (t:real)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(n:num))) [5];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (t:real) [6];
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (t:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)1)
        ((real_abs:real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        (t:real))) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),2,5,4;
    (real_le:real->real->bool) ((real_of_num:num->real)1)
    ((real_abs:real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "&0 < t")),2,6,5,4,7;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)1) /\
    (real_le:real->real->bool) ((real_of_num:num->real)1)
    ((real_abs:real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)1) /\
    (real_le:real->real->bool) ((real_of_num:num->real)1)
    ((real_abs:real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POS]),2,6,5,4,8;
    (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)1))
    ((real_mul:real->real->real)
     ((real_abs:real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real)))
    ((real_abs:real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real)))) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),2,6,5,4,9;
    (real_le:real->real->bool) ((real_of_num:num->real)1)
    ((real_mul:real->real->real)
     ((real_abs:real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real)))
    ((real_abs:real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real)))) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID]),2,6,5,4,10;
    (real_le:real->real->bool) ((real_of_num:num->real)1)
    ((real_abs:real->real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))
    ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real)))) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL]),2,6,5,4,11;
    (real_le:real->real->bool)
    ((real_inv:real->real)
    ((real_abs:real->real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))
    ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real)))))
    ((real_of_num:num->real)1) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_INV_LE_1),2,6,5,4,12;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_inv:real->real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))
    ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real)))))
    ((real_of_num:num->real)1) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_INV]),2,6,5,4,13;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_inv:real->real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))
    ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real)))))
    ((real_of_num:num->real)1) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(n:num))) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [real_div; REAL_MUL_LID; REAL_LE_INV_EQ; REAL_POS]),2,6,5,4,14;
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((real_abs:real->real)
     ((real_inv:real->real)
     ((real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))
     ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real)))))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(n:num))))
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(n:num)))) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RMUL),2,6,5,4,15;
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((real_abs:real->real)
     ((real_inv:real->real)
     ((real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))
     ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real)))))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(n:num))))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(n:num))) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID]),2,6,5,4,16;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)) /\
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((real_abs:real->real)
     ((real_inv:real->real)
     ((real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))
     ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real)))))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(n:num))))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(n:num))) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),2,6,5,4,17;
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2))
    ((real_mul:real->real->real)
     ((real_abs:real->real)
     ((real_inv:real->real)
     ((real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))
     ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real)))))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(n:num)))))
    ((real_mul:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(n:num)))) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),2,6,5,4,18;
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))
     ((real_abs:real->real)
     ((real_inv:real->real)
     ((real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))
     ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))))))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(n:num))))
    ((real_mul:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(n:num)))) [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_MUL_ASSOC]),2,6,5,4,19;
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real)
      ((real_abs:real->real)
      ((real_inv:real->real) ((real_of_num:num->real)2)))
     ((real_abs:real->real)
     ((real_inv:real->real)
     ((real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))
     ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))))))
    ((real_abs:real->real)
    ((real_inv:real->real) ((real_of_num:num->real)(n:num)))))
    ((real_mul:real->real->real)
     ((real_inv:real->real) ((real_of_num:num->real)2))
    ((real_inv:real->real) ((real_of_num:num->real)(n:num)))) [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),2,6,5,4,20;
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((real_abs:real->real)
     ((real_mul:real->real->real)
      ((real_inv:real->real) ((real_of_num:num->real)2))
     ((real_inv:real->real)
     ((real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))
     ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))))))
    ((real_abs:real->real)
    ((real_inv:real->real) ((real_of_num:num->real)(n:num)))))
    ((real_mul:real->real->real)
     ((real_inv:real->real) ((real_of_num:num->real)2))
    ((real_inv:real->real) ((real_of_num:num->real)(n:num)))) [22]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL]),2,6,5,4,21;
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((real_abs:real->real)
     ((real_inv:real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))
     ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))))))
    ((real_abs:real->real)
    ((real_inv:real->real) ((real_of_num:num->real)(n:num)))))
    ((real_inv:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)(n:num)))) [23]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_INV_MUL]),2,6,5,4,22;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_neg:real->real)
    ((real_mul:real->real->real)
     ((real_inv:real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))
     ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real)))))
    ((real_inv:real->real) ((real_of_num:num->real)(n:num))))))
    ((real_inv:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)(n:num)))) [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_NEG; REAL_ABS_MUL]),2,6,5,4,23;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_neg:real->real)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
     ((real_inv:real->real) ((real_of_num:num->real)(n:num))))
    ((real_mul:real->real->real)
     ((real_inv:real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))
     ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real)))))
    ((real_inv:real->real) ((real_of_num:num->real)(n:num)))))))
    ((real_inv:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)(n:num)))) [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_MUL_RINV; REAL_OF_NUM_EQ; ARITH; REAL_MUL_LID]),2,6,5,4,24;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_neg:real->real)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real)
      ((real_inv:real->real) ((real_of_num:num->real)(n:num)))
     ((real_inv:real->real) ((real_of_num:num->real)(n:num))))
    ((real_inv:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_mul:real->real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))
    ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real)))))))))
    ((real_inv:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)(n:num)))) [26]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "n * --((i * i) * a) = --((n * i) * a * i)")]),2,6,5,4,25;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
     ((real_add:real->real->real)
      ((real_inv:real->real) ((real_of_num:num->real)(n:num)))
     ((real_neg:real->real)
     ((real_mul:real->real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real) ((real_of_num:num->real)(n:num)))
      ((real_inv:real->real) ((real_of_num:num->real)(n:num))))
     ((real_inv:real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))
     ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real)))))))))
    ((real_of_num:num->real)1)))
    ((real_inv:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)(n:num)))) [27]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_OF_NUM_EQ;
  REAL_FIELD (parse_term "~(x = &0) ==> x * (inv(x) + a) - &1 = x * a")]),2,6,5,4,26;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
     ((real_add:real->real->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real)
        ((real_neg:real->real) ((real_of_num:num->real)1))
       2)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)1)
        ((real_inv:real->real) ((real_of_num:num->real)(n:num))))
       1)
      ((real_inv:real->real) ((real_of_num:num->real)1))))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real)
       ((real_neg:real->real) ((real_of_num:num->real)1))
      3)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)1)
       ((real_inv:real->real) ((real_of_num:num->real)(n:num))))
      2)
     ((real_inv:real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_pow:real->num->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))
     2)))))))
    ((real_of_num:num->real)1)))
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_inv:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)(n:num))))) [28] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_POW_1;
  REAL_POW_2;
  REAL_MUL_LNEG;
  REAL_MUL_RNEG;
  REAL_NEG_NEG;
  REAL_MUL_LID;
  REAL_INV_1;
  REAL_POW_NEG;
  REAL_POW_ONE;
  ARITH;
  REAL_MUL_RID]),2,6,5,4,27;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
     ((real_add:real->real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_pow:real->num->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
        1)
       ((real_div:real->real->real)
        ((real_pow:real->num->real)
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(n:num)))
        0)
       ((real_of_num:num->real)0)))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real)
        ((real_neg:real->real) ((real_of_num:num->real)1))
       2)
      ((real_div:real->real->real)
       ((real_pow:real->num->real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)(n:num)))
       1)
      ((real_of_num:num->real)1))))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real)
       ((real_neg:real->real) ((real_of_num:num->real)1))
      3)
     ((real_div:real->real->real)
      ((real_pow:real->num->real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)(n:num)))
      2)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_pow:real->num->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1) (t:real))
     2))))))
    ((real_of_num:num->real)1)))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)(n:num)))) [29]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_INV_0; REAL_MUL_RZERO; REAL_ADD_LID]),2,6,5,4,28;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,5,4,29;
  (?(t:real).
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (t:real) /\
       (real_lt:real->real->bool) (t:real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)(n:num))) /\
       (ln:real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)(n:num)))) =
       (real_add:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         1)
        ((real_div:real->real->real)
         ((real_pow:real->num->real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(n:num)))
         0)
        ((real_of_num:num->real)0)))
       ((real_mul:real->real->real)
        ((real_pow:real->num->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
        2)
       ((real_div:real->real->real)
        ((real_pow:real->num->real)
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(n:num)))
        1)
       ((real_of_num:num->real)1))))
       ((real_mul:real->real->real)
        ((real_pow:real->num->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
        3)
       ((real_div:real->real->real)
        ((real_pow:real->num->real)
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(n:num)))
        2)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_pow:real->num->real)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        (t:real))
       2)))))
  ==> (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       ((ln:real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)(n:num))))))
      ((real_of_num:num->real)1)))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)(n:num)))) [30]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:real") STRIP_ASSUME_TAC)),2,3;
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)(n:num))) /\
   0 < 2
   ==> (?(t:real).
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (t:real) /\
            (real_lt:real->real->bool) (t:real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)(n:num))) /\
            (ln:real->real)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)(n:num)))) =
            (real_add:real->real->real)
            ((psum:num#num->(num->real)->real) (0,2)
            (\(m:num).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 ((SUC:num->num) (m:num)))
                 ((real_div:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)1)
                   ((real_of_num:num->real)(n:num)))
                  (m:num))
                 ((real_of_num:num->real)(m:num)))))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             ((SUC:num->num) 2))
            ((real_div:real->real->real)
             ((real_pow:real->num->real)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(n:num)))
             2)
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_pow:real->num->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             (t:real))
            2))))))
  ==> (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       ((ln:real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)(n:num))))))
      ((real_of_num:num->real)1)))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)(n:num)))) [31]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [SUM_2; REAL_LT_DIV; REAL_OF_NUM_LT; LT_NZ; ARITH]),2,30;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "&1 / &n"; parse_term "2"] MCLAURIN_LN_POS)),2,31;
|miz}));;

let LN_LIM_LEMMA = Miz3_inline.prove
 (`(\n. &n * ln(&1 + &1 / &n)) --> &1`,
  ("@binding:100/stirling.ml:52:4:LN_LIM_LEMMA:0", {miz|(\(n:num).
     (real_mul:real->real->real) ((real_of_num:num->real)(n:num))
     ((ln:real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)(n:num)))))) tends_num_real
(real_of_num:num->real)1 [1]
proof
  !(n:num).
      ~((n:num) = 0)
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((ln:real->real)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(n:num))))))
          ((real_of_num:num->real)1)))
          ((real_abs:real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(n:num)))) [2]
  proof
    let n be num;
    assume ~((n:num) = 0) [3];
    ~((real_of_num:num->real)(n:num) = (real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_abs:real->real) ((real_of_num:num->real)(n:num))) /\
        (real_le:real->real->bool)
        ((real_abs:real->real) ((real_of_num:num->real)(n:num)))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_of_num:num->real)(n:num))) [4] from REAL_ARITH_TAC;
    ~((n:num) = 0)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_abs:real->real) ((real_of_num:num->real)(n:num))) /\
        (real_le:real->real->bool)
        ((real_abs:real->real) ((real_of_num:num->real)(n:num)))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_of_num:num->real)(n:num))) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_EQ]),4;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_abs:real->real) ((real_of_num:num->real)(n:num))) /\
    (real_le:real->real->bool)
    ((real_abs:real->real) ((real_of_num:num->real)(n:num)))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)(n:num))) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (UNDISCH_TAC (parse_term "~(n = 0)")),3,5;
    (real_le:real->real->bool)
    ((real_inv:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)(n:num))))
    ((real_inv:real->real)
    ((real_abs:real->real) ((real_of_num:num->real)(n:num)))) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LE_INV2),3,6;
    (real_le:real->real->bool)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)(n:num))))
    ((real_abs:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(n:num)))) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_div; REAL_MUL_LID; REAL_ABS_INV]),3,7;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
     ((ln:real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)(n:num))))))
    ((real_of_num:num->real)1)))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)(n:num)))) /\
    (real_le:real->real->bool)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)(n:num))))
    ((real_abs:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(n:num)))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [LN_LIM_BOUND]),3,8;
    ?(y:real).
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
         ((ln:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(n:num))))))
        ((real_of_num:num->real)1)))
        (y:real) /\
        (real_le:real->real->bool) (y:real)
        ((real_abs:real->real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)(n:num)))) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "&1 / (&2 * &n)")),3,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LE_TRANS),3,10;
  !(n:num).
      (n:num) >= 1
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((ln:real->real)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(n:num))))))
          ((real_of_num:num->real)1)))
          ((real_abs:real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(n:num)))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH_RULE (parse_term "n >= 1 <=> ~(n = 0)")]),2;
  ?(N:num).
      !(n:num).
          (n:num) >= (N:num)
          ==> (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((ln:real->real)
               ((real_add:real->real->real) ((real_of_num:num->real)1)
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)(n:num))))))
              ((real_of_num:num->real)1)))
              ((real_abs:real->real)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(n:num)))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "1")),11;
  (\(n:num).
       (real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)(n:num))) tends_num_real
  (real_of_num:num->real)0 /\
  (?(N:num).
       !(n:num).
           (n:num) >= (N:num)
           ==> (real_le:real->real->bool)
               ((real_abs:real->real)
               ((\(n:num).
                     (real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)(n:num))
                     ((ln:real->real)
                     ((real_add:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_of_num:num->real)(n:num))))))
                     ((real_of_num:num->real)1))
               (n:num)))
               ((real_abs:real->real)
               ((\(n:num).
                     (real_div:real->real->real)
                     ((real_of_num:num->real)1)
                     ((real_of_num:num->real)(n:num)))
               (n:num)))) [13]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SEQ_HARMONIC])),12;
  ?(f:num->real).
      (f:num->real) tends_num_real (real_of_num:num->real)0 /\
      (?(N:num).
           !(n:num).
               (n:num) >= (N:num)
               ==> (real_le:real->real->bool)
                   ((real_abs:real->real)
                   ((\(n:num).
                         (real_sub:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)(n:num))
                         ((ln:real->real)
                         ((real_add:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_div:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_of_num:num->real)(n:num))))))
                         ((real_of_num:num->real)1))
                   (n:num)))
                   ((real_abs:real->real) ((f:num->real) (n:num)))) [14]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\n. &1 / &n"))),13;
  (\(n:num).
       (real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       ((ln:real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)(n:num))))))
       ((real_of_num:num->real)1)) tends_num_real
  (real_of_num:num->real)0 [15]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SEQ_LE_0),14;
  (\(n:num).
       (real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       ((ln:real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)(n:num))))))
       ((real_of_num:num->real)1)) tends_num_real
  (real_of_num:num->real)0 /\
  (\(n:num). (real_of_num:num->real)1) tends_num_real
  (real_of_num:num->real)1 [16]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SEQ_CONST]),15;
  (\(n:num).
       (real_add:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
        ((ln:real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)(n:num))))))
       ((real_of_num:num->real)1))
       ((real_of_num:num->real)1)) tends_num_real
  (real_add:real->real->real) ((real_of_num:num->real)0)
  ((real_of_num:num->real)1) [17]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SEQ_ADD),16;
  (\(n:num).
       (real_add:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
        ((ln:real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)(n:num))))))
       ((real_of_num:num->real)1))
       ((real_of_num:num->real)1)) tends_num_real
  (real_of_num:num->real)1 [18]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_ADD_LID]),17;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV)
  [REAL_ARITH (parse_term "a = (a - &1) + &1")]),18;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemma for proving inequality via derivative and limit at infinity.        *)
(* ------------------------------------------------------------------------- *)

let POSITIVE_DIFF_LEMMA = Miz3_inline.prove
 (`!f f'. (!x. &0 < x ==> (f diffl f'(x)) x /\ f'(x) < &0) /\
          (\n. f(&n)) --> &0
          ==> !n. ~(n = 0) ==> &0 < f(&n)`,
  ("@binding:100/stirling.ml:71:4:POSITIVE_DIFF_LEMMA:0", {miz|!(f:real->real) (f':real->real).
    (!(x:real).
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
         ==> ((f:real->real) diffl (f':real->real) (x:real)) (x:real) /\
             (real_lt:real->real->bool) ((f':real->real) (x:real))
             ((real_of_num:num->real)0)) /\
    (\(n:num). (f:real->real) ((real_of_num:num->real)(n:num))) tends_num_real
    (real_of_num:num->real)0
    ==> (!(n:num).
             ~((n:num) = 0)
             ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((f:real->real) ((real_of_num:num->real)(n:num)))) [1]
proof
  !(f':real->real) (f:real->real) (n:num).
      ~((n:num) = 0)
      ==> (\(n:num). (f:real->real) ((real_of_num:num->real)(n:num))) tends_num_real
          (real_of_num:num->real)0
      ==> (!(x:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (x:real)
               ==> ((f:real->real) diffl (f':real->real) (x:real))
                   (x:real) /\
                   (real_lt:real->real->bool)
                   ((f':real->real) (x:real))
                   ((real_of_num:num->real)0))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((f:real->real) ((real_of_num:num->real)(n:num))) [2]
  proof
    let f' f be real->real;
    let n be num;
    assume ~((n:num) = 0) [3];
    assume (\(n:num). (f:real->real) ((real_of_num:num->real)(n:num))) tends_num_real
           (real_of_num:num->real)0 [4];
    assume !(x:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (x:real)
               ==> ((f:real->real) diffl (f':real->real) (x:real))
                   (x:real) /\
                   (real_lt:real->real->bool)
                   ((f':real->real) (x:real))
                   ((real_of_num:num->real)0) [5];
    (real_le:real->real->bool)
    ((f:real->real) ((real_of_num:num->real)(n:num)))
    ((real_of_num:num->real)0)
    ==> (F:bool) [6]
    proof
      assume (real_le:real->real->bool)
             ((f:real->real) ((real_of_num:num->real)(n:num)))
             ((real_of_num:num->real)0) [7];
      !(p:num) (m:num).
          (m:num) < (p:num)
          ==> (n:num) <= (m:num)
          ==> (real_lt:real->real->bool)
              ((f:real->real) ((real_of_num:num->real)(p:num)))
              ((f:real->real) ((real_of_num:num->real)(m:num))) [8]
      proof
        let p m be num;
        assume (m:num) < (p:num) [9];
        assume (n:num) <= (m:num) [10];
        (real_lt:real->real->bool) ((real_of_num:num->real)(m:num))
        ((real_of_num:num->real)(p:num)) /\
        (!(x:real).
             (real_le:real->real->bool)
             ((real_of_num:num->real)(m:num))
             (x:real) /\
             (real_le:real->real->bool) (x:real)
             ((real_of_num:num->real)(p:num))
             ==> ((f:real->real) diffl (f':real->real) (x:real))
                 (x:real)) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LT_NZ; LTE_TRANS; REAL_OF_NUM_LT; REAL_LTE_TRANS]),5,4,3,7,10,9;
        !(z:real).
            (f:real->real) ((real_of_num:num->real)(p:num)) =
            (real_add:real->real->real)
            ((real_mul:real->real->real)
             ((real_sub:real->real->real)
              ((real_of_num:num->real)(p:num))
             ((real_of_num:num->real)(m:num)))
            ((f':real->real) (z:real)))
            ((f:real->real) ((real_of_num:num->real)(m:num)))
            ==> (real_lt:real->real->bool) (z:real)
                ((real_of_num:num->real)(p:num))
            ==> (real_lt:real->real->bool)
                ((real_of_num:num->real)(m:num))
                (z:real)
            ==> (real_lt:real->real->bool)
                ((f:real->real) ((real_of_num:num->real)(p:num)))
                ((f:real->real) ((real_of_num:num->real)(m:num))) [12]
        proof
          let z be real;
          assume (f:real->real) ((real_of_num:num->real)(p:num)) =
                 (real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)(p:num))
                  ((real_of_num:num->real)(m:num)))
                 ((f':real->real) (z:real)))
                 ((f:real->real) ((real_of_num:num->real)(m:num))) [13];
          assume (real_lt:real->real->bool) (z:real)
                 ((real_of_num:num->real)(p:num)) [14];
          assume (real_lt:real->real->bool)
                 ((real_of_num:num->real)(m:num))
                 (z:real) [15];
          (real_lt:real->real->bool) ((f':real->real) (z:real))
          ((real_of_num:num->real)0) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LT_NZ; LTE_TRANS; REAL_OF_NUM_LT; REAL_LT_TRANS]),5,4,3,7,10,9,15,14,13;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_neg:real->real) ((f':real->real) (z:real))) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "&0 < --x <=> x < &0")]),5,4,3,7,10,9,15,14,13,16;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_sub:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_of_num:num->real)(m:num))) /\
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_neg:real->real) ((f':real->real) (z:real))) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_SUB_LT; REAL_OF_NUM_LT]),5,4,3,7,10,9,15,14,13,17;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real)
            ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)(m:num)))
          ((real_neg:real->real) ((f':real->real) (z:real)))) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL),5,4,3,7,10,9,15,14,13,18;
          (real_lt:real->real->bool)
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_sub:real->real->real)
             ((real_of_num:num->real)(p:num))
            ((real_of_num:num->real)(m:num)))
           ((f':real->real) (z:real)))
          ((f:real->real) ((real_of_num:num->real)(m:num))))
          ((f:real->real) ((real_of_num:num->real)(m:num))) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 < z * --y ==> z * y + a < a"))),5,4,3,7,10,9,15,14,13,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7,10,9,15,14,13,20;
        (?(z:real).
             (real_lt:real->real->bool)
             ((real_of_num:num->real)(m:num))
             (z:real) /\
             (real_lt:real->real->bool) (z:real)
             ((real_of_num:num->real)(p:num)) /\
             (f:real->real) ((real_of_num:num->real)(p:num)) =
             (real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_sub:real->real->real)
               ((real_of_num:num->real)(p:num))
              ((real_of_num:num->real)(m:num)))
             ((f':real->real) (z:real)))
             ((f:real->real) ((real_of_num:num->real)(m:num))))
        ==> (real_lt:real->real->bool)
            ((f:real->real) ((real_of_num:num->real)(p:num)))
            ((f:real->real) ((real_of_num:num->real)(m:num))) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,7,10,9,12;
        (?(z:real).
             (real_lt:real->real->bool)
             ((real_of_num:num->real)(m:num))
             (z:real) /\
             (real_lt:real->real->bool) (z:real)
             ((real_of_num:num->real)(p:num)) /\
             (real_sub:real->real->real)
             ((f:real->real) ((real_of_num:num->real)(p:num)))
             ((f:real->real) ((real_of_num:num->real)(m:num))) =
             (real_mul:real->real->real)
             ((real_sub:real->real->real)
              ((real_of_num:num->real)(p:num))
             ((real_of_num:num->real)(m:num)))
             ((f':real->real) (z:real)))
        ==> (real_lt:real->real->bool)
            ((f:real->real) ((real_of_num:num->real)(p:num)))
            ((f:real->real) ((real_of_num:num->real)(m:num))) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_EQ_SUB_RADD]),5,4,3,7,10,9,21;
        ((real_lt:real->real->bool) ((real_of_num:num->real)(m:num))
         ((real_of_num:num->real)(p:num)) /\
         (!(x:real).
              (real_le:real->real->bool)
              ((real_of_num:num->real)(m:num))
              (x:real) /\
              (real_le:real->real->bool) (x:real)
              ((real_of_num:num->real)(p:num))
              ==> ((f:real->real) diffl (f':real->real) (x:real))
                  (x:real))
         ==> (?(z:real).
                  (real_lt:real->real->bool)
                  ((real_of_num:num->real)(m:num))
                  (z:real) /\
                  (real_lt:real->real->bool) (z:real)
                  ((real_of_num:num->real)(p:num)) /\
                  (real_sub:real->real->real)
                  ((f:real->real) ((real_of_num:num->real)(p:num)))
                  ((f:real->real) ((real_of_num:num->real)(m:num))) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)(p:num))
                  ((real_of_num:num->real)(m:num)))
                  ((f':real->real) (z:real))))
        ==> (real_lt:real->real->bool)
            ((f:real->real) ((real_of_num:num->real)(p:num)))
            ((f:real->real) ((real_of_num:num->real)(m:num))) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,3,7,10,9,11,22;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "f:real->real";
     parse_term "f':real->real";
     parse_term "&m";
     parse_term "&p"] MVT_ALT)),5,4,3,7,10,9,23;
      !(m:num) (p:num).
          (n:num) <= (m:num) /\ (m:num) < (p:num)
          ==> (real_lt:real->real->bool)
              ((f:real->real) ((real_of_num:num->real)(p:num)))
              ((f:real->real) ((real_of_num:num->real)(m:num))) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,7,8;
      (!(m:num) (p:num).
           (n:num) <= (m:num) /\ (m:num) < (p:num)
           ==> (real_lt:real->real->bool)
               ((f:real->real) ((real_of_num:num->real)(p:num)))
               ((f:real->real) ((real_of_num:num->real)(m:num))))
      ==> (F:bool) [25]
      proof
        assume !(m:num) (p:num).
                   (n:num) <= (m:num) /\ (m:num) < (p:num)
                   ==> (real_lt:real->real->bool)
                       ((f:real->real)
                       ((real_of_num:num->real)(p:num)))
                       ((f:real->real)
                       ((real_of_num:num->real)(m:num))) [26];
        (n:num) <= (n:num) /\ (n:num) < (n:num) + 1 [27]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),5,4,3,7,26;
        (real_le:real->real->bool)
        ((f:real->real) ((real_of_num:num->real)(n:num)))
        ((real_of_num:num->real)0)
        ==> (real_lt:real->real->bool)
            ((f:real->real) ((real_of_num:num->real)((n:num) + 1)))
            ((f:real->real) ((real_of_num:num->real)(n:num)))
        ==> (real_lt:real->real->bool)
            ((f:real->real) ((real_of_num:num->real)((n:num) + 1)))
            ((real_of_num:num->real)0) [28]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),5,4,3,26;
        (real_lt:real->real->bool)
        ((f:real->real) ((real_of_num:num->real)((n:num) + 1)))
        ((f:real->real) ((real_of_num:num->real)(n:num)))
        ==> (real_lt:real->real->bool)
            ((f:real->real) ((real_of_num:num->real)((n:num) + 1)))
            ((real_of_num:num->real)0) [29]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "f(&n) <= &0")),5,4,3,7,26,28;
        ((n:num) <= (n:num) /\ (n:num) < (n:num) + 1
         ==> (real_lt:real->real->bool)
             ((f:real->real) ((real_of_num:num->real)((n:num) + 1)))
             ((f:real->real) ((real_of_num:num->real)(n:num))))
        ==> (real_lt:real->real->bool)
            ((f:real->real) ((real_of_num:num->real)((n:num) + 1)))
            ((real_of_num:num->real)0) [30]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,3,7,26,27,29;
        (real_lt:real->real->bool)
        ((f:real->real) ((real_of_num:num->real)((n:num) + 1)))
        ((real_of_num:num->real)0) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPECL [parse_term "n:num"; parse_term "n + 1"]))),5,4,3,7,26,30;
        (real_lt:real->real->bool)
        ((f:real->real) ((real_of_num:num->real)((n:num) + 1)))
        ((real_of_num:num->real)0)
        ==> (F:bool) [32]
        proof
          assume (real_lt:real->real->bool)
                 ((f:real->real)
                 ((real_of_num:num->real)((n:num) + 1)))
                 ((real_of_num:num->real)0) [33];
          !(p:num).
              ((n:num) + (p:num) + 2 >= (p:num)
               ==> (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((f:real->real)
                   ((real_of_num:num->real)((n:num) + (p:num) + 2))))
                   ((real_neg:real->real)
                   ((f:real->real)
                   ((real_of_num:num->real)((n:num) + 1)))))
              ==> (F:bool) [34]
          proof
            let p be num;
            (n:num) + (p:num) + 2 >= (p:num) [35]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),5,3,7,26,33;
            (n:num) <= (n:num) + 1 /\
            (n:num) + 1 < (n:num) + (p:num) + 2 [36]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),5,3,7,33;
            (real_lt:real->real->bool)
            ((f:real->real)
            ((real_of_num:num->real)((n:num) + (p:num) + 2)))
            ((f:real->real) ((real_of_num:num->real)((n:num) + 1))) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,3,7,26,33,36;
            (real_lt:real->real->bool)
            ((f:real->real) ((real_of_num:num->real)((n:num) + 1)))
            ((real_of_num:num->real)0) /\
            (real_lt:real->real->bool)
            ((f:real->real)
            ((real_of_num:num->real)((n:num) + (p:num) + 2)))
            ((f:real->real) ((real_of_num:num->real)((n:num) + 1))) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,3,7,26,33,37;
            (real_lt:real->real->bool)
            ((real_abs:real->real)
            ((f:real->real)
            ((real_of_num:num->real)((n:num) + (p:num) + 2))))
            ((real_neg:real->real)
            ((f:real->real) ((real_of_num:num->real)((n:num) + 1))))
            ==> (F:bool) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "y < &0 /\\ z < y ==> abs(z) < --y ==> F"))),5,3,7,26,33,38;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),5,3,7,26,33,35,39;
          ~(?(N:num).
                !(n':num).
                    (n':num) >= (N:num)
                    ==> (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((f:real->real)
                        ((real_of_num:num->real)(n':num))))
                        ((real_neg:real->real)
                        ((f:real->real)
                        ((real_of_num:num->real)((n:num) + 1))))) [40] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "p:num")
     ((o) MP_TAC (SPEC (parse_term "n + p + 2"))))),5,3,7,26,33,34;
          ((real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_neg:real->real)
           ((f:real->real) ((real_of_num:num->real)((n:num) + 1))))
           ==> (?(N:num).
                    !(n':num).
                        (n':num) >= (N:num)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((\(n:num).
                                   (f:real->real)
                                   ((real_of_num:num->real)(n:num)))
                             (n':num))
                            ((real_of_num:num->real)0)))
                            ((real_neg:real->real)
                            ((f:real->real)
                            ((real_of_num:num->real)((n:num) + 1))))))
          ==> (F:bool) [41]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [REAL_SUB_RZERO; REAL_ARITH (parse_term "&0 < --x <=> x < &0")])),5,3,7,26,33,40;
          (!(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real)
               ==> (?(N:num).
                        !(n:num).
                            (n:num) >= (N:num)
                            ==> (real_lt:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real)
                                 ((\(n:num).
                                       (f:real->real)
                                       ((real_of_num:num->real)(n:num)))
                                 (n:num))
                                ((real_of_num:num->real)0)))
                                (e:real)))
          ==> (F:bool) [42]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "--f(&(n + 1))"))))),5,3,7,26,33,41;
          (F:bool) [43]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [SEQ]))),5,4,3,7,26,33,42;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,7,26,33,43;
        (F:bool) [44]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "f(&(n + 1)) < &0") ASSUME_TAC),5,4,3,7,26,31,32;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,7,26,44;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!m p. n <= m /\\ m < p ==> (f:real->real)(&p) < f(&m)")
  ASSUME_TAC),5,4,3,7,24,25;
    ~(real_le:real->real->bool)
     ((f:real->real) ((real_of_num:num->real)(n:num)))
     ((real_of_num:num->real)0) [45]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_NOT_LE]),5,4,3,45;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Auxiliary definition.                                                     *)
(* ------------------------------------------------------------------------- *)

let stirling = new_definition
 `stirling n = ln(&(FACT n)) - ((&n + &1 / &2) * ln(&n) - &n)`;;

(* ------------------------------------------------------------------------- *)
(* This difference is a decreasing sequence.                                 *)
(* ------------------------------------------------------------------------- *)

let STIRLING_DIFF = Miz3_inline.prove
 (`!n. ~(n = 0)
       ==> stirling(n) - stirling(n + 1) =
           (&n + &1 / &2) * ln((&n + &1) / &n) - &1`,
  ("@binding:100/stirling.ml:113:4:STIRLING_DIFF:0", {miz|!(n:num).
    ~((n:num) = 0)
    ==> (real_sub:real->real->real) ((stirling:num->real) (n:num))
        ((stirling:num->real) ((n:num) + 1)) =
        (real_sub:real->real->real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)2)))
        ((ln:real->real)
        ((real_div:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_of_num:num->real)1))
        ((real_of_num:num->real)(n:num)))))
        ((real_of_num:num->real)1) [1]
proof
  let n be num;
  assume ~((n:num) = 0) [2];
  (real_add:real->real->real)
  ((real_sub:real->real->real)
   ((real_add:real->real->real)
    ((ln:real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)1)))
   ((ln:real->real) ((real_of_num:num->real)((FACT:num->num) (n:num)))))
  ((ln:real->real) ((real_of_num:num->real)((FACT:num->num) (n:num)))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))
  ((real_sub:real->real->real)
   ((ln:real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_of_num:num->real)1)))
  ((ln:real->real) ((real_of_num:num->real)(n:num))))) =
  (real_sub:real->real->real)
  ((real_mul:real->real->real)
   ((real_add:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)1))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))
  ((ln:real->real)
  ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
  ((real_of_num:num->real)1))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))
  ((ln:real->real) ((real_of_num:num->real)(n:num)))) [3]
    by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),2;
  (real_add:real->real->real)
  ((real_sub:real->real->real)
   ((real_add:real->real->real)
    ((ln:real->real) ((real_of_num:num->real)((n:num) + 1)))
   ((ln:real->real) ((real_of_num:num->real)((FACT:num->num) (n:num)))))
  ((ln:real->real) ((real_of_num:num->real)((FACT:num->num) (n:num)))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))
  ((real_sub:real->real->real)
   ((ln:real->real) ((real_of_num:num->real)((n:num) + 1)))
  ((ln:real->real) ((real_of_num:num->real)(n:num))))) =
  (real_sub:real->real->real)
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)((n:num) + 1))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))
  ((ln:real->real) ((real_of_num:num->real)((n:num) + 1))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))
  ((ln:real->real) ((real_of_num:num->real)(n:num)))) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD]),2,3;
  (real_add:real->real->real)
  ((real_sub:real->real->real)
   ((real_add:real->real->real)
    ((ln:real->real) ((real_of_num:num->real)((n:num) + 1)))
   ((ln:real->real) ((real_of_num:num->real)((FACT:num->num) (n:num)))))
  ((ln:real->real) ((real_of_num:num->real)((FACT:num->num) (n:num)))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))
  ((ln:real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)((n:num) + 1))
  ((real_of_num:num->real)(n:num))))) =
  (real_sub:real->real->real)
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)((n:num) + 1))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))
  ((ln:real->real) ((real_of_num:num->real)((n:num) + 1))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))
  ((ln:real->real) ((real_of_num:num->real)(n:num)))) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [LN_DIV; REAL_OF_NUM_LT; ADD_EQ_0; ARITH; LT_NZ]),2,4;
  (real_add:real->real->real)
  ((real_sub:real->real->real)
   ((ln:real->real)
   ((real_mul:real->real->real) ((real_of_num:num->real)((n:num) + 1))
   ((real_of_num:num->real)((FACT:num->num) (n:num)))))
  ((ln:real->real) ((real_of_num:num->real)((FACT:num->num) (n:num)))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))
  ((ln:real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)((n:num) + 1))
  ((real_of_num:num->real)(n:num))))) =
  (real_sub:real->real->real)
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)((n:num) + 1))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))
  ((ln:real->real) ((real_of_num:num->real)((n:num) + 1))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))
  ((ln:real->real) ((real_of_num:num->real)(n:num)))) [6]
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [LN_MUL; FACT_LT; ADD_EQ_0; ARITH; LT_NZ; REAL_OF_NUM_LT]),2,5;
  (real_add:real->real->real)
  ((real_sub:real->real->real)
   ((ln:real->real)
   ((real_of_num:num->real)((FACT:num->num) ((n:num) + 1))))
  ((ln:real->real) ((real_of_num:num->real)((FACT:num->num) (n:num)))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))
  ((ln:real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)((n:num) + 1))
  ((real_of_num:num->real)(n:num))))) =
  (real_sub:real->real->real)
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)((n:num) + 1))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))
  ((ln:real->real) ((real_of_num:num->real)((n:num) + 1))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))
  ((ln:real->real) ((real_of_num:num->real)(n:num)))) [7]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REWRITE_RULE [ADD1] FACT; GSYM REAL_OF_NUM_MUL]),2,6;
  (real_add:real->real->real)
  ((real_sub:real->real->real)
   ((ln:real->real)
   ((real_of_num:num->real)((FACT:num->num) ((n:num) + 1))))
  ((ln:real->real) ((real_of_num:num->real)((FACT:num->num) (n:num)))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))
  ((ln:real->real)
  ((real_div:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_of_num:num->real)1))
  ((real_of_num:num->real)(n:num))))) =
  (real_sub:real->real->real)
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)((n:num) + 1))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))
  ((ln:real->real) ((real_of_num:num->real)((n:num) + 1))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))
  ((ln:real->real) ((real_of_num:num->real)(n:num)))) /\
  (real_of_num:num->real)((n:num) + 1) =
  (real_add:real->real->real) ((real_of_num:num->real)(n:num))
  ((real_of_num:num->real)1) [8]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_OF_NUM_ADD]),2,7;
  (real_sub:real->real->real)
  ((real_sub:real->real->real)
   ((ln:real->real) ((real_of_num:num->real)((FACT:num->num) (n:num))))
  ((real_sub:real->real->real)
   ((real_mul:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)))
   ((ln:real->real) ((real_of_num:num->real)(n:num))))
  ((real_of_num:num->real)(n:num))))
  ((real_sub:real->real->real)
   ((ln:real->real)
   ((real_of_num:num->real)((FACT:num->num) ((n:num) + 1))))
  ((real_sub:real->real->real)
   ((real_mul:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)((n:num) + 1))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)))
   ((ln:real->real) ((real_of_num:num->real)((n:num) + 1))))
  ((real_of_num:num->real)((n:num) + 1)))) =
  (real_sub:real->real->real)
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))
  ((ln:real->real)
  ((real_div:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_of_num:num->real)1))
  ((real_of_num:num->real)(n:num)))))
  ((real_of_num:num->real)1) [9]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "(f' - f) + x = (nl' - nl) /\\ n' = n + &1\n    ==> (f - (nl - n)) - (f' - (nl' - n')) = x - &1"))),2,8;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [stirling]),2,9;
|miz}));;

let STIRLING_DELTA_DERIV = Miz3_inline.prove
 (`!x. &0 < x
       ==> ((\x. ln ((x + &1) / x) - &1 / (x + &1 / &2)) diffl
            (-- &1 / (x * (x + &1) * (&2 * x + &1) pow 2))) x`,
  ("@binding:100/stirling.ml:127:4:STIRLING_DELTA_DERIV:0", {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> ((\(x:real).
              (real_sub:real->real->real)
              ((ln:real->real)
              ((real_div:real->real->real)
               ((real_add:real->real->real) (x:real)
               ((real_of_num:num->real)1))
              (x:real)))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_add:real->real->real) (x:real)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2))))) diffl
         (real_div:real->real->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
         ((real_mul:real->real->real) (x:real)
         ((real_mul:real->real->real)
          ((real_add:real->real->real) (x:real)
          ((real_of_num:num->real)1))
         ((real_pow:real->num->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           (x:real))
          ((real_of_num:num->real)1))
         2))))
        (x:real) [1]
proof
  let x be real;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> ((\(x:real).
            (real_sub:real->real->real)
            ((ln:real->real)
            ((real_div:real->real->real)
             ((real_add:real->real->real) (x:real)
             ((real_of_num:num->real)1))
            (x:real)))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_add:real->real->real) (x:real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2))))) diffl
       (real_div:real->real->real)
       ((real_neg:real->real) ((real_of_num:num->real)1))
       ((real_mul:real->real->real) (x:real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1))
       ((real_pow:real->num->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         (x:real))
        ((real_of_num:num->real)1))
       2))))
      (x:real) [2]
  proof
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [3];
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1)) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) [4]
      from CONV_TAC REAL_FIELD;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1)) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,4;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_div:real->real->real)
     ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
    (x:real)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (TRY (MATCH_MP_TAC REAL_LT_DIV)),3,5;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> ~((real_add:real->real->real) (x:real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2)) =
          (real_of_num:num->real)0) [7] from CONV_TAC REAL_FIELD;
    ~((real_add:real->real->real) (x:real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)) =
      (real_of_num:num->real)0) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,7;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> ~((x:real) = (real_of_num:num->real)0) [9]
      from CONV_TAC REAL_FIELD;
    ~((x:real) = (real_of_num:num->real)0) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,9;
    ((real_lt:real->real->bool) ((real_of_num:num->real)0)
     ((real_div:real->real->real)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
     (x:real)) /\
     ~((real_add:real->real->real) (x:real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)) =
       (real_of_num:num->real)0)) /\
    ~((x:real) = (real_of_num:num->real)0) [11]
      by MIZ3_HOL_BRANCHES [""] 3 (REPEAT CONJ_TAC),3,6,8,10;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_sub:real->real->real)
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_div:real->real->real)
          ((real_add:real->real->real) (x:real)
          ((real_of_num:num->real)1))
         (x:real)))
        ((real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)0))
          (x:real))
         ((real_mul:real->real->real) ((real_of_num:num->real)1)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))))
        ((real_mul:real->real->real) (x:real) (x:real))))
        ((real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)0)
          ((real_add:real->real->real) (x:real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2))))
         ((real_mul:real->real->real)
          ((real_add:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)0))
         ((real_of_num:num->real)1)))
        ((real_mul:real->real->real)
         ((real_add:real->real->real) (x:real)
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)2)))
        ((real_add:real->real->real) (x:real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2))))) =
        (real_div:real->real->real)
        ((real_neg:real->real) ((real_of_num:num->real)1))
        ((real_mul:real->real->real) (x:real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
        ((real_mul:real->real->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (x:real))
         ((real_of_num:num->real)1))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         (x:real))
        ((real_of_num:num->real)1))))) [12] from CONV_TAC REAL_FIELD;
    (real_sub:real->real->real)
    ((real_mul:real->real->real)
     ((real_inv:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
     (x:real)))
    ((real_div:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)0))
      (x:real))
     ((real_mul:real->real->real) ((real_of_num:num->real)1)
     ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))))
    ((real_mul:real->real->real) (x:real) (x:real))))
    ((real_div:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)0)
      ((real_add:real->real->real) (x:real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))))
     ((real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)0))
     ((real_of_num:num->real)1)))
    ((real_mul:real->real->real)
     ((real_add:real->real->real) (x:real)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2)))
    ((real_add:real->real->real) (x:real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))))) =
    (real_div:real->real->real)
    ((real_neg:real->real) ((real_of_num:num->real)1))
    ((real_mul:real->real->real) (x:real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (x:real))
     ((real_of_num:num->real)1))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2) (x:real))
    ((real_of_num:num->real)1))))) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,12;
    (real_sub:real->real->real)
    ((real_mul:real->real->real)
     ((real_inv:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
     (x:real)))
    ((real_div:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)0))
      (x:real))
     ((real_mul:real->real->real) ((real_of_num:num->real)1)
     ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))))
    ((real_pow:real->num->real) (x:real) 2)))
    ((real_div:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)0)
      ((real_add:real->real->real) (x:real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))))
     ((real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)0))
     ((real_of_num:num->real)1)))
    ((real_pow:real->num->real)
     ((real_add:real->real->real) (x:real)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2)))
    2)) =
    (real_div:real->real->real)
    ((real_neg:real->real) ((real_of_num:num->real)1))
    ((real_mul:real->real->real) (x:real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
    ((real_pow:real->num->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (x:real))
     ((real_of_num:num->real)1))
    2))) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_POW_2]),3,13;
    ((\(x:real).
          (real_sub:real->real->real)
          ((ln:real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real) (x:real)
           ((real_of_num:num->real)1))
          (x:real)))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_add:real->real->real) (x:real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2))))) diffl
     (real_sub:real->real->real)
     ((real_mul:real->real->real)
      ((real_inv:real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real) (x:real)
       ((real_of_num:num->real)1))
      (x:real)))
     ((real_div:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)0))
       (x:real))
      ((real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))))
     ((real_pow:real->num->real) (x:real) 2)))
     ((real_div:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)0)
       ((real_add:real->real->real) (x:real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))))
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)0))
      ((real_of_num:num->real)1)))
     ((real_pow:real->num->real)
      ((real_add:real->real->real) (x:real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)))
     2))) =
    ((\(x:real).
          (real_sub:real->real->real)
          ((ln:real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real) (x:real)
           ((real_of_num:num->real)1))
          (x:real)))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_add:real->real->real) (x:real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2))))) diffl
     (real_div:real->real->real)
     ((real_neg:real->real) ((real_of_num:num->real)1))
     ((real_mul:real->real->real) (x:real)
     ((real_mul:real->real->real)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
     ((real_pow:real->num->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       (x:real))
      ((real_of_num:num->real)1))
     2)))) [15] by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),3,14;
    ((\(x:real).
          (real_sub:real->real->real)
          ((ln:real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real) (x:real)
           ((real_of_num:num->real)1))
          (x:real)))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_add:real->real->real) (x:real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2))))) diffl
     (real_sub:real->real->real)
     ((real_mul:real->real->real)
      ((real_inv:real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real) (x:real)
       ((real_of_num:num->real)1))
      (x:real)))
     ((real_div:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)0))
       (x:real))
      ((real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))))
     ((real_pow:real->num->real) (x:real) 2)))
     ((real_div:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)0)
       ((real_add:real->real->real) (x:real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))))
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)0))
      ((real_of_num:num->real)1)))
     ((real_pow:real->num->real)
      ((real_add:real->real->real) (x:real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)))
     2)))
    (x:real) =
    ((\(x:real).
          (real_sub:real->real->real)
          ((ln:real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real) (x:real)
           ((real_of_num:num->real)1))
          (x:real)))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_add:real->real->real) (x:real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2))))) diffl
     (real_div:real->real->real)
     ((real_neg:real->real) ((real_of_num:num->real)1))
     ((real_mul:real->real->real) (x:real)
     ((real_mul:real->real->real)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
     ((real_pow:real->num->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       (x:real))
      ((real_of_num:num->real)1))
     2))))
    (x:real) [16] by MIZ3_HOL_BRANCHES [""] 1 (AP_THM_TAC),3,15;
    ((\(x:real).
          (real_sub:real->real->real)
          ((ln:real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real) (x:real)
           ((real_of_num:num->real)1))
          (x:real)))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_add:real->real->real) (x:real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2))))) diffl
     (real_sub:real->real->real)
     ((real_mul:real->real->real)
      ((real_inv:real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real) (x:real)
       ((real_of_num:num->real)1))
      (x:real)))
     ((real_div:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)0))
       (x:real))
      ((real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))))
     ((real_pow:real->num->real) (x:real) 2)))
     ((real_div:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)0)
       ((real_add:real->real->real) (x:real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))))
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)0))
      ((real_of_num:num->real)1)))
     ((real_pow:real->num->real)
      ((real_add:real->real->real) (x:real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)))
     2)))
    (x:real)
    ==> ((\(x:real).
              (real_sub:real->real->real)
              ((ln:real->real)
              ((real_div:real->real->real)
               ((real_add:real->real->real) (x:real)
               ((real_of_num:num->real)1))
              (x:real)))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_add:real->real->real) (x:real)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2))))) diffl
         (real_div:real->real->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
         ((real_mul:real->real->real) (x:real)
         ((real_mul:real->real->real)
          ((real_add:real->real->real) (x:real)
          ((real_of_num:num->real)1))
         ((real_pow:real->num->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           (x:real))
          ((real_of_num:num->real)1))
         2))))
        (x:real) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_IMP),3,16;
    (((real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_div:real->real->real)
       ((real_add:real->real->real) (x:real)
       ((real_of_num:num->real)1))
      (x:real)) /\
      ~((real_add:real->real->real) (x:real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)) =
        (real_of_num:num->real)0)) /\
     ~((x:real) = (real_of_num:num->real)0)
     ==> ((\(x:real).
               (real_sub:real->real->real)
               ((ln:real->real)
               ((real_div:real->real->real)
                ((real_add:real->real->real) (x:real)
                ((real_of_num:num->real)1))
               (x:real)))
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_add:real->real->real) (x:real)
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)2))))) diffl
          (real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((real_inv:real->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real) (x:real)
            ((real_of_num:num->real)1))
           (x:real)))
          ((real_div:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)0))
            (x:real))
           ((real_mul:real->real->real) ((real_of_num:num->real)1)
           ((real_add:real->real->real) (x:real)
           ((real_of_num:num->real)1))))
          ((real_pow:real->num->real) (x:real) 2)))
          ((real_div:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)0)
            ((real_add:real->real->real) (x:real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2))))
           ((real_mul:real->real->real)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)0))
           ((real_of_num:num->real)1)))
          ((real_pow:real->num->real)
           ((real_add:real->real->real) (x:real)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2)))
          2)))
         (x:real))
    ==> ((\(x:real).
              (real_sub:real->real->real)
              ((ln:real->real)
              ((real_div:real->real->real)
               ((real_add:real->real->real) (x:real)
               ((real_of_num:num->real)1))
              (x:real)))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_add:real->real->real) (x:real)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2))))) diffl
         (real_div:real->real->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
         ((real_mul:real->real->real) (x:real)
         ((real_mul:real->real->real)
          ((real_add:real->real->real) (x:real)
          ((real_of_num:num->real)1))
         ((real_pow:real->num->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           (x:real))
          ((real_of_num:num->real)1))
         2))))
        (x:real) [18] by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),3,11,17;
    ((real_lt:real->real->bool) ((real_of_num:num->real)0)
     ((real_div:real->real->real)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
     (x:real))
     ==> ~((real_add:real->real->real) (x:real)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2)) =
           (real_of_num:num->real)0)
     ==> ~((x:real) = (real_of_num:num->real)0)
     ==> ((\(x:real).
               (real_sub:real->real->real)
               ((ln:real->real)
               ((real_div:real->real->real)
                ((real_add:real->real->real) (x:real)
                ((real_of_num:num->real)1))
               (x:real)))
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_add:real->real->real) (x:real)
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)2))))) diffl
          (real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((real_inv:real->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real) (x:real)
            ((real_of_num:num->real)1))
           (x:real)))
          ((real_div:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)0))
            (x:real))
           ((real_mul:real->real->real) ((real_of_num:num->real)1)
           ((real_add:real->real->real) (x:real)
           ((real_of_num:num->real)1))))
          ((real_pow:real->num->real) (x:real) 2)))
          ((real_div:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)0)
            ((real_add:real->real->real) (x:real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2))))
           ((real_mul:real->real->real)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)0))
           ((real_of_num:num->real)1)))
          ((real_pow:real->num->real)
           ((real_add:real->real->real) (x:real)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2)))
          2)))
         (x:real))
    ==> ((\(x:real).
              (real_sub:real->real->real)
              ((ln:real->real)
              ((real_div:real->real->real)
               ((real_add:real->real->real) (x:real)
               ((real_of_num:num->real)1))
              (x:real)))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_add:real->real->real) (x:real)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2))))) diffl
         (real_div:real->real->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
         ((real_mul:real->real->real) (x:real)
         ((real_mul:real->real->real)
          ((real_add:real->real->real) (x:real)
          ((real_of_num:num->real)1))
         ((real_pow:real->num->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           (x:real))
          ((real_of_num:num->real)1))
         2))))
        (x:real) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IMP_IMP]),3,18;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (W (fun (asl, w) -> MP_TAC (SPEC (rand w) (DIFF_CONV (lhand (rator w)))))),3,19;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

let STIRLING_DELTA_LIMIT = Miz3_inline.prove
 (`(\n. ln ((&n + &1) / &n) - &1 / (&n + &1 / &2)) --> &0`,
  ("@binding:100/stirling.ml:141:4:STIRLING_DELTA_LIMIT:0", {miz|(\(n:num).
     (real_sub:real->real->real)
     ((ln:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))
     ((real_of_num:num->real)(n:num))))
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2))))) tends_num_real
(real_of_num:num->real)0 [1]
proof
  !(n:num).
      (n:num) >= 1
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((ln:real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1))
          ((real_of_num:num->real)(n:num)))))
          ((real_abs:real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(n:num)))) [2]
  proof
    let n be num;
    (real_le:real->real->bool) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(n:num))
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((ln:real->real)
        ((real_div:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_of_num:num->real)1))
        ((real_of_num:num->real)(n:num)))))
        ((real_abs:real->real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)(n:num)))) [3]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num)) [4];
      (real_le:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(n:num)))
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1)) [5]
        by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),4;
      (real_le:real->real->bool) ((real_of_num:num->real)1)
      ((real_div:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)1))
      ((real_of_num:num->real)(n:num))) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [REAL_LE_RDIV_EQ; REAL_ARITH (parse_term "&1 <= x ==> &0 < x")]),4,5;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((ln:real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)1))
      ((real_of_num:num->real)(n:num)))) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC LN_POS),4,6;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(n:num))) [8]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [REAL_LE_DIV; REAL_POS]),4;
      (real_le:real->real->bool)
      ((ln:real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(n:num)))))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(n:num))) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC LN_LE),4,8;
      (real_le:real->real->bool)
      ((ln:real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)1))
      ((real_of_num:num->real)(n:num))))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(n:num))) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [REAL_FIELD (parse_term "&1 <= x ==> (x + &1) / x = &1 + &1 / x")]),4,9;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((ln:real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)1))
      ((real_of_num:num->real)(n:num)))) /\
      (real_le:real->real->bool)
      ((ln:real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)1))
      ((real_of_num:num->real)(n:num))))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(n:num))) [11]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,7,10;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "&0 <= x /\\ x <= y ==> abs x <= abs y"))),4,11;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GE; GSYM REAL_OF_NUM_LE]),3;
  ?(N:num).
      !(n:num).
          (n:num) >= (N:num)
          ==> (real_le:real->real->bool)
              ((real_abs:real->real)
              ((ln:real->real)
              ((real_div:real->real->real)
               ((real_add:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((real_of_num:num->real)1))
              ((real_of_num:num->real)(n:num)))))
              ((real_abs:real->real)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(n:num)))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "1")),2;
  (\(n:num).
       (real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)(n:num))) tends_num_real
  (real_of_num:num->real)0 /\
  (?(N:num).
       !(n:num).
           (n:num) >= (N:num)
           ==> (real_le:real->real->bool)
               ((real_abs:real->real)
               ((\(n:num).
                     (ln:real->real)
                     ((real_div:real->real->real)
                      ((real_add:real->real->real)
                       ((real_of_num:num->real)(n:num))
                      ((real_of_num:num->real)1))
                     ((real_of_num:num->real)(n:num))))
               (n:num)))
               ((real_abs:real->real)
               ((\(n:num).
                     (real_div:real->real->real)
                     ((real_of_num:num->real)1)
                     ((real_of_num:num->real)(n:num)))
               (n:num)))) [13]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SEQ_HARMONIC])),12;
  ?(f:num->real).
      (f:num->real) tends_num_real (real_of_num:num->real)0 /\
      (?(N:num).
           !(n:num).
               (n:num) >= (N:num)
               ==> (real_le:real->real->bool)
                   ((real_abs:real->real)
                   ((\(n:num).
                         (ln:real->real)
                         ((real_div:real->real->real)
                          ((real_add:real->real->real)
                           ((real_of_num:num->real)(n:num))
                          ((real_of_num:num->real)1))
                         ((real_of_num:num->real)(n:num))))
                   (n:num)))
                   ((real_abs:real->real) ((f:num->real) (n:num)))) [14]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\n. &1 / &n"))),13;
  (\(n:num).
       (ln:real->real)
       ((real_div:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_of_num:num->real)(n:num)))) tends_num_real
  (real_of_num:num->real)0 [15]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SEQ_LE_0),14;
  !(n:num).
      (n:num) >= 1
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2)))))
          ((real_abs:real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(n:num)))) [16]
  proof
    let n be num;
    (real_le:real->real->bool) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(n:num))
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)))))
        ((real_abs:real->real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)(n:num)))) [17]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num)) [18];
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_of_num:num->real)1) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))) [19]
        by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),18;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)))) [20]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LE_DIV),18,19;
      (real_le:real->real->bool) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(n:num))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)(n:num)) /\
          (real_le:real->real->bool) ((real_of_num:num->real)(n:num))
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_inv:real->real) ((real_of_num:num->real)2))) [21]
        from REAL_ARITH_TAC;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_of_num:num->real)(n:num)) /\
      (real_le:real->real->bool) ((real_of_num:num->real)(n:num))
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_inv:real->real) ((real_of_num:num->real)2))) [22]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),18,21;
      (real_le:real->real->bool)
      ((real_inv:real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_inv:real->real) ((real_of_num:num->real)2))))
      ((real_inv:real->real) ((real_of_num:num->real)(n:num))) [23]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LE_INV2),18,22;
      (real_le:real->real->bool)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(n:num))) [24]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_div; REAL_MUL_LID]),18,23;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)))) /\
      (real_le:real->real->bool)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(n:num))) [25]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),18,20,24;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "&0 <= x /\\ x <= y ==> abs x <= abs y"))),18,25;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GE; GSYM REAL_OF_NUM_LE]),17;
  ?(N:num).
      !(n:num).
          (n:num) >= (N:num)
          ==> (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_add:real->real->real)
               ((real_of_num:num->real)(n:num))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2)))))
              ((real_abs:real->real)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(n:num)))) [26]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "1")),16;
  (\(n:num).
       (real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)(n:num))) tends_num_real
  (real_of_num:num->real)0 /\
  (?(N:num).
       !(n:num).
           (n:num) >= (N:num)
           ==> (real_le:real->real->bool)
               ((real_abs:real->real)
               ((\(n:num).
                     (real_div:real->real->real)
                     ((real_of_num:num->real)1)
                     ((real_add:real->real->real)
                      ((real_of_num:num->real)(n:num))
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_of_num:num->real)2))))
               (n:num)))
               ((real_abs:real->real)
               ((\(n:num).
                     (real_div:real->real->real)
                     ((real_of_num:num->real)1)
                     ((real_of_num:num->real)(n:num)))
               (n:num)))) [27]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SEQ_HARMONIC])),26;
  ?(f:num->real).
      (f:num->real) tends_num_real (real_of_num:num->real)0 /\
      (?(N:num).
           !(n:num).
               (n:num) >= (N:num)
               ==> (real_le:real->real->bool)
                   ((real_abs:real->real)
                   ((\(n:num).
                         (real_div:real->real->real)
                         ((real_of_num:num->real)1)
                         ((real_add:real->real->real)
                          ((real_of_num:num->real)(n:num))
                         ((real_div:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_of_num:num->real)2))))
                   (n:num)))
                   ((real_abs:real->real) ((f:num->real) (n:num)))) [28]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\n. &1 / &n"))),27;
  (\(n:num).
       (real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))) tends_num_real
  (real_of_num:num->real)0 [29]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SEQ_LE_0),28;
  (\(n:num).
       (ln:real->real)
       ((real_div:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_of_num:num->real)(n:num)))) tends_num_real
  (real_of_num:num->real)0 /\
  (\(n:num).
       (real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))) tends_num_real
  (real_of_num:num->real)0 [30]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),15,29;
  (\(n:num).
       (real_sub:real->real->real)
       ((ln:real->real)
       ((real_div:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_of_num:num->real)(n:num))))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))))) tends_num_real
  (real_sub:real->real->real) ((real_of_num:num->real)0)
  ((real_of_num:num->real)0) [31]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SEQ_SUB),30;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_SUB_RZERO]),31;
|miz}));;

let STIRLING_DECREASES = Miz3_inline.prove
 (`!n. ~(n = 0) ==> stirling(n + 1) < stirling(n)`,
  ("@binding:100/stirling.ml:160:4:STIRLING_DECREASES:0", {miz|!(n:num).
    ~((n:num) = 0)
    ==> (real_lt:real->real->bool) ((stirling:num->real) ((n:num) + 1))
        ((stirling:num->real) (n:num)) [1]
proof
  !(x:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_lt:real->real->bool)
          ((real_div:real->real->real)
           ((real_neg:real->real) ((real_of_num:num->real)1))
          ((real_mul:real->real->real) (x:real)
          ((real_mul:real->real->real)
           ((real_add:real->real->real) (x:real)
           ((real_of_num:num->real)1))
          ((real_pow:real->num->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (x:real))
           ((real_of_num:num->real)1))
          2))))
          ((real_of_num:num->real)0) [2]
  proof
    let x be real;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool)
        ((real_div:real->real->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
        ((real_mul:real->real->real) (x:real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
        ((real_pow:real->num->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (x:real))
         ((real_of_num:num->real)1))
        2))))
        ((real_of_num:num->real)0) [3]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (x:real) [4];
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_add:real->real->real) (x:real)
          ((real_of_num:num->real)1)) [5] from REAL_ARITH_TAC;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1)) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,5;
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           (x:real))
          ((real_of_num:num->real)1)) [7] from REAL_ARITH_TAC;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       (x:real))
      ((real_of_num:num->real)1)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,7;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real)
      ((real_mul:real->real->real)
       ((real_add:real->real->real) (x:real)
       ((real_of_num:num->real)1))
      ((real_mul:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (x:real))
       ((real_of_num:num->real)1))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       (x:real))
      ((real_of_num:num->real)1))))) [9]
        by MIZ3_HOL_BRANCHES [""] 4 (REPEAT (then_ (MATCH_MP_TAC REAL_LT_MUL) CONJ_TAC)),4,4,6,8,8;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real)
      ((real_mul:real->real->real)
       ((real_add:real->real->real) (x:real)
       ((real_of_num:num->real)1))
      ((real_pow:real->num->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (x:real))
       ((real_of_num:num->real)1))
      2))) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_POW_2]),4,9;
      (real_lt:real->real->bool)
      ((real_neg:real->real)
      ((real_inv:real->real)
      ((real_mul:real->real->real) (x:real)
      ((real_mul:real->real->real)
       ((real_add:real->real->real) (x:real)
       ((real_of_num:num->real)1))
      ((real_pow:real->num->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (x:real))
       ((real_of_num:num->real)1))
      2)))))
      ((real_of_num:num->real)0) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "--x < &0 <=> &0 < x"); REAL_LT_INV_EQ]),4,10;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_div; REAL_MUL_LNEG; REAL_MUL_LID]),4,11;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  (!(x:real).
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
       ==> ((\(_130000:real).
                 (real_sub:real->real->real)
                 ((ln:real->real)
                 ((real_div:real->real->real)
                  ((real_add:real->real->real) (_130000:real)
                  ((real_of_num:num->real)1))
                 (_130000:real)))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_add:real->real->real) (_130000:real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)2))))) diffl
            (\(x:real).
                 (real_div:real->real->real)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                 ((real_mul:real->real->real) (x:real)
                 ((real_mul:real->real->real)
                  ((real_add:real->real->real) (x:real)
                  ((real_of_num:num->real)1))
                 ((real_pow:real->num->real)
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   (x:real))
                  ((real_of_num:num->real)1))
                 2))))
            (x:real))
           (x:real) /\
           (real_lt:real->real->bool)
           ((\(x:real).
                 (real_div:real->real->real)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                 ((real_mul:real->real->real) (x:real)
                 ((real_mul:real->real->real)
                  ((real_add:real->real->real) (x:real)
                  ((real_of_num:num->real)1))
                 ((real_pow:real->num->real)
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   (x:real))
                  ((real_of_num:num->real)1))
                 2))))
           (x:real))
           ((real_of_num:num->real)0)) /\
  (\(n:num).
       (real_sub:real->real->real)
       ((ln:real->real)
       ((real_div:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_of_num:num->real)(n:num))))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))))) tends_num_real
  (real_of_num:num->real)0 [12]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [STIRLING_DELTA_DERIV; STIRLING_DELTA_LIMIT])),2;
  ?(f':real->real).
      (!(x:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real)
           ==> ((\(_130000:real).
                     (real_sub:real->real->real)
                     ((ln:real->real)
                     ((real_div:real->real->real)
                      ((real_add:real->real->real) (_130000:real)
                      ((real_of_num:num->real)1))
                     (_130000:real)))
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_add:real->real->real) (_130000:real)
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_of_num:num->real)2))))) diffl
                (f':real->real) (x:real))
               (x:real) /\
               (real_lt:real->real->bool) ((f':real->real) (x:real))
               ((real_of_num:num->real)0)) /\
      (\(n:num).
           (real_sub:real->real->real)
           ((ln:real->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)1))
           ((real_of_num:num->real)(n:num))))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2))))) tends_num_real
      (real_of_num:num->real)0 [13]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\x. -- &1 / (x * (x + &1) * (&2 * x + &1) pow 2)")),12;
  !(n:num).
      ~((n:num) = 0)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_sub:real->real->real)
           ((ln:real->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)1))
           ((real_of_num:num->real)(n:num))))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2))))) [14]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC POSITIVE_DIFF_LEMMA),13;
  !(n:num).
      ~((n:num) = 0)
      ==> (real_lt:real->real->bool)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2))))
          ((ln:real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1))
          ((real_of_num:num->real)(n:num)))) [15]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM REAL_SUB_LT]),14;
  !(n:num).
      ~((n:num) = 0)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)1)
          ((real_mul:real->real->real)
           ((ln:real->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)1))
           ((real_of_num:num->real)(n:num))))
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2)))) [16]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM REAL_LT_LDIV_EQ; REAL_ARITH (parse_term "&0 < &n + &1 / &2")]),15;
  !(n:num).
      ~((n:num) = 0)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)1)
          ((real_mul:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2)))
          ((ln:real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1))
          ((real_of_num:num->real)(n:num))))) [17]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),16;
  !(n:num).
      ~((n:num) = 0)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2)))
           ((ln:real->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)1))
           ((real_of_num:num->real)(n:num)))))
          ((real_of_num:num->real)1)) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_SUB_LT]),17;
  !(n:num).
      ~((n:num) = 0)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_sub:real->real->real) ((stirling:num->real) (n:num))
          ((stirling:num->real) ((n:num) + 1))) [19]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [STIRLING_DIFF]),18;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM REAL_SUB_LT]),19;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* However a slight tweak gives an *increasing* sequence.                    *)
(* ------------------------------------------------------------------------- *)

let OTHER_DERIV_LEMMA = Miz3_inline.prove
 (`!x. &0 < x
       ==> ((\x. &1 / (&12 * x * (x + &1) * (x + &1 / &2))) diffl
            --(&3 * x pow 2 + &3 * x + &1 / &2) /
              (&12 * (x * (x + &1) * (x + &1 / &2)) pow 2)) x`,
  ("@binding:100/stirling.ml:181:4:OTHER_DERIV_LEMMA:0", {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> ((\(x:real).
              (real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_mul:real->real->real) ((real_of_num:num->real)12)
              ((real_mul:real->real->real) (x:real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real) (x:real)
               ((real_of_num:num->real)1))
              ((real_add:real->real->real) (x:real)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2))))))) diffl
         (real_div:real->real->real)
         ((real_neg:real->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)3)
          ((real_pow:real->num->real) (x:real) 2))
         ((real_add:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)3)
          (x:real))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)2)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)12)
         ((real_pow:real->num->real)
          ((real_mul:real->real->real) (x:real)
          ((real_mul:real->real->real)
           ((real_add:real->real->real) (x:real)
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) (x:real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2)))))
         2)))
        (x:real) [1]
proof
  let x be real;
  assume (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) [2];
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> ~((real_of_num:num->real)12 = (real_of_num:num->real)0 \/
        (x:real) = (real_of_num:num->real)0 \/
        (real_add:real->real->real) (x:real) ((real_of_num:num->real)1) =
        (real_of_num:num->real)0 \/
        (real_add:real->real->real) (x:real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)) =
        (real_of_num:num->real)0) [3] from ARITH_TAC;
  ~((real_of_num:num->real)12 = (real_of_num:num->real)0 \/
    (x:real) = (real_of_num:num->real)0 \/
    (real_add:real->real->real) (x:real) ((real_of_num:num->real)1) =
    (real_of_num:num->real)0 \/
    (real_add:real->real->real) (x:real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)) =
    (real_of_num:num->real)0) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),2,3;
  ~((real_mul:real->real->real) ((real_of_num:num->real)12)
    ((real_mul:real->real->real) (x:real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
    ((real_add:real->real->real) (x:real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))))) =
    (real_of_num:num->real)0) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ENTIRE]),2,4;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_div:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) ((real_of_num:num->real)12)
       ((real_mul:real->real->real) (x:real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1))
       ((real_add:real->real->real) (x:real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))))
      ((real_mul:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
        ((real_add:real->real->real) (x:real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2))))))
       ((real_mul:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)1)
         ((real_mul:real->real->real)
          ((real_add:real->real->real) (x:real)
          ((real_of_num:num->real)1))
         ((real_add:real->real->real) (x:real)
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)2)))))
        ((real_mul:real->real->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)0))
          ((real_add:real->real->real) (x:real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2))))
         ((real_mul:real->real->real)
          ((real_add:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)0))
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))))
        (x:real)))
       ((real_of_num:num->real)12)))
      ((real_of_num:num->real)1)))
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)12)
       ((real_mul:real->real->real) (x:real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1))
       ((real_add:real->real->real) (x:real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))))))
      ((real_mul:real->real->real) ((real_of_num:num->real)12)
      ((real_mul:real->real->real) (x:real)
      ((real_mul:real->real->real)
       ((real_add:real->real->real) (x:real)
       ((real_of_num:num->real)1))
      ((real_add:real->real->real) (x:real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))))))) =
      (real_div:real->real->real)
      ((real_neg:real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)3)
       ((real_mul:real->real->real) (x:real) (x:real)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)3)
       (x:real))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)))))
      ((real_mul:real->real->real) ((real_of_num:num->real)12)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) (x:real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1))
       ((real_add:real->real->real) (x:real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))
      ((real_mul:real->real->real) (x:real)
      ((real_mul:real->real->real)
       ((real_add:real->real->real) (x:real)
       ((real_of_num:num->real)1))
      ((real_add:real->real->real) (x:real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))))))) [6] from CONV_TAC REAL_FIELD;
  (real_div:real->real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) ((real_of_num:num->real)0)
   ((real_mul:real->real->real) ((real_of_num:num->real)12)
   ((real_mul:real->real->real) (x:real)
   ((real_mul:real->real->real)
    ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
   ((real_add:real->real->real) (x:real)
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
    ((real_add:real->real->real) (x:real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))))))
   ((real_mul:real->real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)1)
     ((real_mul:real->real->real)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
     ((real_add:real->real->real) (x:real)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2)))))
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)0))
      ((real_add:real->real->real) (x:real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))))
     ((real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)0))
     ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))))
    (x:real)))
   ((real_of_num:num->real)12)))
  ((real_of_num:num->real)1)))
  ((real_mul:real->real->real)
   ((real_mul:real->real->real) ((real_of_num:num->real)12)
   ((real_mul:real->real->real) (x:real)
   ((real_mul:real->real->real)
    ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
   ((real_add:real->real->real) (x:real)
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2))))))
  ((real_mul:real->real->real) ((real_of_num:num->real)12)
  ((real_mul:real->real->real) (x:real)
  ((real_mul:real->real->real)
   ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
  ((real_add:real->real->real) (x:real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))))))) =
  (real_div:real->real->real)
  ((real_neg:real->real)
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((real_of_num:num->real)3)
   ((real_mul:real->real->real) (x:real) (x:real)))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((real_of_num:num->real)3) (x:real))
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2)))))
  ((real_mul:real->real->real) ((real_of_num:num->real)12)
  ((real_mul:real->real->real)
   ((real_mul:real->real->real) (x:real)
   ((real_mul:real->real->real)
    ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
   ((real_add:real->real->real) (x:real)
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))))
  ((real_mul:real->real->real) (x:real)
  ((real_mul:real->real->real)
   ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
  ((real_add:real->real->real) (x:real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))))))) [7]
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),2,6;
  (real_div:real->real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) ((real_of_num:num->real)0)
   ((real_mul:real->real->real) ((real_of_num:num->real)12)
   ((real_mul:real->real->real) (x:real)
   ((real_mul:real->real->real)
    ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
   ((real_add:real->real->real) (x:real)
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
    ((real_add:real->real->real) (x:real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))))))
   ((real_mul:real->real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)1)
     ((real_mul:real->real->real)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
     ((real_add:real->real->real) (x:real)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2)))))
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)0))
      ((real_add:real->real->real) (x:real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))))
     ((real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)0))
     ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))))
    (x:real)))
   ((real_of_num:num->real)12)))
  ((real_of_num:num->real)1)))
  ((real_pow:real->num->real)
   ((real_mul:real->real->real) ((real_of_num:num->real)12)
   ((real_mul:real->real->real) (x:real)
   ((real_mul:real->real->real)
    ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
   ((real_add:real->real->real) (x:real)
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2))))))
  2) =
  (real_div:real->real->real)
  ((real_neg:real->real)
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((real_of_num:num->real)3)
   ((real_pow:real->num->real) (x:real) 2))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((real_of_num:num->real)3) (x:real))
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2)))))
  ((real_mul:real->real->real) ((real_of_num:num->real)12)
  ((real_pow:real->num->real)
   ((real_mul:real->real->real) (x:real)
   ((real_mul:real->real->real)
    ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
   ((real_add:real->real->real) (x:real)
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))))
  2)) [8] by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_POW_2]),2,7;
  ((\(x:real).
        (real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_mul:real->real->real) ((real_of_num:num->real)12)
        ((real_mul:real->real->real) (x:real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
        ((real_add:real->real->real) (x:real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2))))))) diffl
   (real_div:real->real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) ((real_of_num:num->real)12)
    ((real_mul:real->real->real) (x:real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
    ((real_add:real->real->real) (x:real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)))))))
   ((real_mul:real->real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)0)
     ((real_mul:real->real->real) (x:real)
     ((real_mul:real->real->real)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
     ((real_add:real->real->real) (x:real)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2))))))
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real)
       ((real_add:real->real->real) (x:real)
       ((real_of_num:num->real)1))
      ((real_add:real->real->real) (x:real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)))))
     ((real_mul:real->real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)0))
       ((real_add:real->real->real) (x:real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))))
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)0))
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))))
     (x:real)))
    ((real_of_num:num->real)12)))
   ((real_of_num:num->real)1)))
   ((real_pow:real->num->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)12)
    ((real_mul:real->real->real) (x:real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
    ((real_add:real->real->real) (x:real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))))))
   2)) =
  ((\(x:real).
        (real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_mul:real->real->real) ((real_of_num:num->real)12)
        ((real_mul:real->real->real) (x:real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
        ((real_add:real->real->real) (x:real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2))))))) diffl
   (real_div:real->real->real)
   ((real_neg:real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)3)
    ((real_pow:real->num->real) (x:real) 2))
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)3) (x:real))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))))
   ((real_mul:real->real->real) ((real_of_num:num->real)12)
   ((real_pow:real->num->real)
    ((real_mul:real->real->real) (x:real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
    ((real_add:real->real->real) (x:real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)))))
   2))) [9] by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),2,8;
  ((\(x:real).
        (real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_mul:real->real->real) ((real_of_num:num->real)12)
        ((real_mul:real->real->real) (x:real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
        ((real_add:real->real->real) (x:real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2))))))) diffl
   (real_div:real->real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) ((real_of_num:num->real)12)
    ((real_mul:real->real->real) (x:real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
    ((real_add:real->real->real) (x:real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)))))))
   ((real_mul:real->real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)0)
     ((real_mul:real->real->real) (x:real)
     ((real_mul:real->real->real)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
     ((real_add:real->real->real) (x:real)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2))))))
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real)
       ((real_add:real->real->real) (x:real)
       ((real_of_num:num->real)1))
      ((real_add:real->real->real) (x:real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)))))
     ((real_mul:real->real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)0))
       ((real_add:real->real->real) (x:real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))))
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)0))
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))))
     (x:real)))
    ((real_of_num:num->real)12)))
   ((real_of_num:num->real)1)))
   ((real_pow:real->num->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)12)
    ((real_mul:real->real->real) (x:real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
    ((real_add:real->real->real) (x:real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))))))
   2))
  (x:real) =
  ((\(x:real).
        (real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_mul:real->real->real) ((real_of_num:num->real)12)
        ((real_mul:real->real->real) (x:real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
        ((real_add:real->real->real) (x:real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2))))))) diffl
   (real_div:real->real->real)
   ((real_neg:real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)3)
    ((real_pow:real->num->real) (x:real) 2))
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)3) (x:real))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)))))
   ((real_mul:real->real->real) ((real_of_num:num->real)12)
   ((real_pow:real->num->real)
    ((real_mul:real->real->real) (x:real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
    ((real_add:real->real->real) (x:real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)))))
   2)))
  (x:real) [10] by MIZ3_HOL_BRANCHES [""] 1 (AP_THM_TAC),2,9;
  ((\(x:real).
        (real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_mul:real->real->real) ((real_of_num:num->real)12)
        ((real_mul:real->real->real) (x:real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
        ((real_add:real->real->real) (x:real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2))))))) diffl
   (real_div:real->real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) ((real_of_num:num->real)12)
    ((real_mul:real->real->real) (x:real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
    ((real_add:real->real->real) (x:real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)))))))
   ((real_mul:real->real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)0)
     ((real_mul:real->real->real) (x:real)
     ((real_mul:real->real->real)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
     ((real_add:real->real->real) (x:real)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2))))))
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real)
       ((real_add:real->real->real) (x:real)
       ((real_of_num:num->real)1))
      ((real_add:real->real->real) (x:real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)))))
     ((real_mul:real->real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)0))
       ((real_add:real->real->real) (x:real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))))
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)0))
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))))
     (x:real)))
    ((real_of_num:num->real)12)))
   ((real_of_num:num->real)1)))
   ((real_pow:real->num->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)12)
    ((real_mul:real->real->real) (x:real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
    ((real_add:real->real->real) (x:real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))))))
   2))
  (x:real)
  ==> ((\(x:real).
            (real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_mul:real->real->real) ((real_of_num:num->real)12)
            ((real_mul:real->real->real) (x:real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real) (x:real)
             ((real_of_num:num->real)1))
            ((real_add:real->real->real) (x:real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2))))))) diffl
       (real_div:real->real->real)
       ((real_neg:real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        ((real_pow:real->num->real) (x:real) 2))
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        (x:real))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))
       ((real_mul:real->real->real) ((real_of_num:num->real)12)
       ((real_pow:real->num->real)
        ((real_mul:real->real->real) (x:real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
        ((real_add:real->real->real) (x:real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)))))
       2)))
      (x:real) [11]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_IMP),2,10;
  (~((real_mul:real->real->real) ((real_of_num:num->real)12)
     ((real_mul:real->real->real) (x:real)
     ((real_mul:real->real->real)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
     ((real_add:real->real->real) (x:real)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2))))) =
     (real_of_num:num->real)0)
   ==> ((\(x:real).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_mul:real->real->real) ((real_of_num:num->real)12)
             ((real_mul:real->real->real) (x:real)
             ((real_mul:real->real->real)
              ((real_add:real->real->real) (x:real)
              ((real_of_num:num->real)1))
             ((real_add:real->real->real) (x:real)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)2))))))) diffl
        (real_div:real->real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)0)
         ((real_mul:real->real->real) ((real_of_num:num->real)12)
         ((real_mul:real->real->real) (x:real)
         ((real_mul:real->real->real)
          ((real_add:real->real->real) (x:real)
          ((real_of_num:num->real)1))
         ((real_add:real->real->real) (x:real)
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)2)))))))
        ((real_mul:real->real->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (x:real)
          ((real_mul:real->real->real)
           ((real_add:real->real->real) (x:real)
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) (x:real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2))))))
         ((real_mul:real->real->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)1)
           ((real_mul:real->real->real)
            ((real_add:real->real->real) (x:real)
            ((real_of_num:num->real)1))
           ((real_add:real->real->real) (x:real)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2)))))
          ((real_mul:real->real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)0))
            ((real_add:real->real->real) (x:real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2))))
           ((real_mul:real->real->real)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)0))
           ((real_add:real->real->real) (x:real)
           ((real_of_num:num->real)1))))
          (x:real)))
         ((real_of_num:num->real)12)))
        ((real_of_num:num->real)1)))
        ((real_pow:real->num->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)12)
         ((real_mul:real->real->real) (x:real)
         ((real_mul:real->real->real)
          ((real_add:real->real->real) (x:real)
          ((real_of_num:num->real)1))
         ((real_add:real->real->real) (x:real)
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)2))))))
        2))
       (x:real))
  ==> ((\(x:real).
            (real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_mul:real->real->real) ((real_of_num:num->real)12)
            ((real_mul:real->real->real) (x:real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real) (x:real)
             ((real_of_num:num->real)1))
            ((real_add:real->real->real) (x:real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2))))))) diffl
       (real_div:real->real->real)
       ((real_neg:real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        ((real_pow:real->num->real) (x:real) 2))
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        (x:real))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))
       ((real_mul:real->real->real) ((real_of_num:num->real)12)
       ((real_pow:real->num->real)
        ((real_mul:real->real->real) (x:real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
        ((real_add:real->real->real) (x:real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)))))
       2)))
      (x:real) [12] by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),2,5,11;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (W (fun (asl, w) -> MP_TAC (SPEC (rand w) (DIFF_CONV (lhand (rator w)))))),2,12;
|miz}));;

let STIRLING_INCREASES = Miz3_inline.prove
 (`!n. ~(n = 0)
       ==> stirling(n + 1) - &1 / (&12 * (&(n + 1)))
           > stirling(n) - &1 / (&12 * &n)`,
  ("@binding:100/stirling.ml:195:4:STIRLING_INCREASES:0", {miz|!(n:num).
    ~((n:num) = 0)
    ==> (real_gt:real->real->bool)
        ((real_sub:real->real->real)
         ((stirling:num->real) ((n:num) + 1))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_mul:real->real->real) ((real_of_num:num->real)12)
        ((real_of_num:num->real)((n:num) + 1)))))
        ((real_sub:real->real->real) ((stirling:num->real) (n:num))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_mul:real->real->real) ((real_of_num:num->real)12)
        ((real_of_num:num->real)(n:num))))) [1]
proof
  !(x:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> ((\(_130000:real).
                (real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)12)
                ((real_mul:real->real->real) (_130000:real)
                ((real_mul:real->real->real)
                 ((real_add:real->real->real) (_130000:real)
                 ((real_of_num:num->real)1))
                ((real_add:real->real->real) (_130000:real)
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)2)))))))
                ((real_sub:real->real->real)
                 ((ln:real->real)
                 ((real_div:real->real->real)
                  ((real_add:real->real->real) (_130000:real)
                  ((real_of_num:num->real)1))
                 (_130000:real)))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_add:real->real->real) (_130000:real)
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)2)))))) diffl
           (real_sub:real->real->real)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_mul:real->real->real) (x:real)
           ((real_mul:real->real->real)
            ((real_add:real->real->real) (x:real)
            ((real_of_num:num->real)1))
           ((real_pow:real->num->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             (x:real))
            ((real_of_num:num->real)1))
           2))))
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)3)
             ((real_pow:real->num->real) (x:real) 2))
            ((real_add:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)3)
             (x:real))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2))))
           ((real_mul:real->real->real) ((real_of_num:num->real)12)
           ((real_pow:real->num->real)
            ((real_mul:real->real->real) (x:real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real) (x:real)
             ((real_of_num:num->real)1))
            ((real_add:real->real->real) (x:real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2)))))
           2))))
          (x:real) /\
          (real_lt:real->real->bool)
          ((real_sub:real->real->real)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_mul:real->real->real) (x:real)
           ((real_mul:real->real->real)
            ((real_add:real->real->real) (x:real)
            ((real_of_num:num->real)1))
           ((real_pow:real->num->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             (x:real))
            ((real_of_num:num->real)1))
           2))))
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)3)
            ((real_pow:real->num->real) (x:real) 2))
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)3)
            (x:real))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2))))
          ((real_mul:real->real->real) ((real_of_num:num->real)12)
          ((real_pow:real->num->real)
           ((real_mul:real->real->real) (x:real)
           ((real_mul:real->real->real)
            ((real_add:real->real->real) (x:real)
            ((real_of_num:num->real)1))
           ((real_add:real->real->real) (x:real)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2)))))
          2))))
          ((real_of_num:num->real)0) [2]
  proof
    let x be real;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> ((\(_130000:real).
              (real_sub:real->real->real)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_mul:real->real->real) ((real_of_num:num->real)12)
              ((real_mul:real->real->real) (_130000:real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real) (_130000:real)
               ((real_of_num:num->real)1))
              ((real_add:real->real->real) (_130000:real)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2)))))))
              ((real_sub:real->real->real)
               ((ln:real->real)
               ((real_div:real->real->real)
                ((real_add:real->real->real) (_130000:real)
                ((real_of_num:num->real)1))
               (_130000:real)))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_add:real->real->real) (_130000:real)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2)))))) diffl
         (real_sub:real->real->real)
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_mul:real->real->real) (x:real)
         ((real_mul:real->real->real)
          ((real_add:real->real->real) (x:real)
          ((real_of_num:num->real)1))
         ((real_pow:real->num->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           (x:real))
          ((real_of_num:num->real)1))
         2))))
         ((real_div:real->real->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)3)
           ((real_pow:real->num->real) (x:real) 2))
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)3)
           (x:real))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2))))
         ((real_mul:real->real->real) ((real_of_num:num->real)12)
         ((real_pow:real->num->real)
          ((real_mul:real->real->real) (x:real)
          ((real_mul:real->real->real)
           ((real_add:real->real->real) (x:real)
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) (x:real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2)))))
         2))))
        (x:real) /\
        (real_lt:real->real->bool)
        ((real_sub:real->real->real)
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_mul:real->real->real) (x:real)
         ((real_mul:real->real->real)
          ((real_add:real->real->real) (x:real)
          ((real_of_num:num->real)1))
         ((real_pow:real->num->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           (x:real))
          ((real_of_num:num->real)1))
         2))))
        ((real_div:real->real->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)3)
          ((real_pow:real->num->real) (x:real) 2))
         ((real_add:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)3)
          (x:real))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)2))))
        ((real_mul:real->real->real) ((real_of_num:num->real)12)
        ((real_pow:real->num->real)
         ((real_mul:real->real->real) (x:real)
         ((real_mul:real->real->real)
          ((real_add:real->real->real) (x:real)
          ((real_of_num:num->real)1))
         ((real_add:real->real->real) (x:real)
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)2)))))
        2))))
        ((real_of_num:num->real)0) [3]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (x:real) [4];
      ((\(_130000:real).
            (real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_mul:real->real->real) ((real_of_num:num->real)12)
            ((real_mul:real->real->real) (_130000:real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real) (_130000:real)
             ((real_of_num:num->real)1))
            ((real_add:real->real->real) (_130000:real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2))))))) diffl
       (real_div:real->real->real)
       ((real_neg:real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        ((real_pow:real->num->real) (x:real) 2))
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        (x:real))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))
       ((real_mul:real->real->real) ((real_of_num:num->real)12)
       ((real_pow:real->num->real)
        ((real_mul:real->real->real) (x:real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
        ((real_add:real->real->real) (x:real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)))))
       2)))
      (x:real) /\
      ((\(_130000:real).
            (real_sub:real->real->real)
            ((ln:real->real)
            ((real_div:real->real->real)
             ((real_add:real->real->real) (_130000:real)
             ((real_of_num:num->real)1))
            (_130000:real)))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_add:real->real->real) (_130000:real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2))))) diffl
       (real_div:real->real->real)
       ((real_neg:real->real) ((real_of_num:num->real)1))
       ((real_mul:real->real->real) (x:real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1))
       ((real_pow:real->num->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         (x:real))
        ((real_of_num:num->real)1))
       2))))
      (x:real) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [STIRLING_DELTA_DERIV; OTHER_DERIV_LEMMA]),4;
      ((\(_130000:real).
            (real_sub:real->real->real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_mul:real->real->real) ((real_of_num:num->real)12)
            ((real_mul:real->real->real) (_130000:real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real) (_130000:real)
             ((real_of_num:num->real)1))
            ((real_add:real->real->real) (_130000:real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2)))))))
            ((real_sub:real->real->real)
             ((ln:real->real)
             ((real_div:real->real->real)
              ((real_add:real->real->real) (_130000:real)
              ((real_of_num:num->real)1))
             (_130000:real)))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_add:real->real->real) (_130000:real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2)))))) diffl
       (real_sub:real->real->real)
       ((real_div:real->real->real)
        ((real_neg:real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)3)
         ((real_pow:real->num->real) (x:real) 2))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)3)
         (x:real))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)))))
       ((real_mul:real->real->real) ((real_of_num:num->real)12)
       ((real_pow:real->num->real)
        ((real_mul:real->real->real) (x:real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
        ((real_add:real->real->real) (x:real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)))))
       2)))
       ((real_div:real->real->real)
        ((real_neg:real->real) ((real_of_num:num->real)1))
       ((real_mul:real->real->real) (x:real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1))
       ((real_pow:real->num->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         (x:real))
        ((real_of_num:num->real)1))
       2)))))
      (x:real) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIFF_SUB),4,5;
      ((\(_130000:real).
            (real_sub:real->real->real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_mul:real->real->real) ((real_of_num:num->real)12)
            ((real_mul:real->real->real) (_130000:real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real) (_130000:real)
             ((real_of_num:num->real)1))
            ((real_add:real->real->real) (_130000:real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2)))))))
            ((real_sub:real->real->real)
             ((ln:real->real)
             ((real_div:real->real->real)
              ((real_add:real->real->real) (_130000:real)
              ((real_of_num:num->real)1))
             (_130000:real)))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_add:real->real->real) (_130000:real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2)))))) diffl
       (real_sub:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_mul:real->real->real) (x:real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1))
       ((real_pow:real->num->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         (x:real))
        ((real_of_num:num->real)1))
       2))))
       ((real_div:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)3)
         ((real_pow:real->num->real) (x:real) 2))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)3)
         (x:real))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2))))
       ((real_mul:real->real->real) ((real_of_num:num->real)12)
       ((real_pow:real->num->real)
        ((real_mul:real->real->real) (x:real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
        ((real_add:real->real->real) (x:real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)))))
       2))))
      (x:real) [7] by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV
  [REAL_ARITH (parse_term "&1 / x - y / z = --y / z - -- &1 / x")]),4,6;
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)3)
      ((real_mul:real->real->real) (x:real)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)3)
       ((real_pow:real->num->real) (x:real) 2))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)3)
       (x:real))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)))) [8]
        by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),4;
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)12) [9] from REAL_ARITH_TAC;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_of_num:num->real)12) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,9;
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_add:real->real->real) (x:real)
          ((real_of_num:num->real)1)) [11] from REAL_ARITH_TAC;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1)) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,11;
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_add:real->real->real) (x:real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2))) [13] from REAL_ARITH_TAC;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_add:real->real->real) (x:real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))) [14]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,13;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) ((real_of_num:num->real)12)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) (x:real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1))
       ((real_add:real->real->real) (x:real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))
      ((real_mul:real->real->real) (x:real)
      ((real_mul:real->real->real)
       ((real_add:real->real->real) (x:real)
       ((real_of_num:num->real)1))
      ((real_add:real->real->real) (x:real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))))))) [15]
        by MIZ3_HOL_BRANCHES [""] 7 (REPEAT (then_ (MATCH_MP_TAC REAL_LT_MUL) CONJ_TAC)),4,10,4,12,14,4,12,14;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_inv:real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)12)
      ((real_pow:real->num->real)
       ((real_mul:real->real->real) (x:real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1))
       ((real_add:real->real->real) (x:real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))
      2))) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_LT_INV_EQ; REAL_POW_2]),4,15;
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)3)
      ((real_mul:real->real->real) (x:real)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)3)
       ((real_pow:real->num->real) (x:real) 2))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)3)
       (x:real))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)))) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_inv:real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)12)
      ((real_pow:real->num->real)
       ((real_mul:real->real->real) (x:real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1))
       ((real_add:real->real->real) (x:real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))
      2))) [17] by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,8,16;
      (real_lt:real->real->bool)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)3)
       ((real_mul:real->real->real) (x:real)
       ((real_add:real->real->real) (x:real)
       ((real_of_num:num->real)1))))
      ((real_inv:real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)12)
      ((real_pow:real->num->real)
       ((real_mul:real->real->real) (x:real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1))
       ((real_add:real->real->real) (x:real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))
      2))))
      ((real_mul:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        ((real_pow:real->num->real) (x:real) 2))
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        (x:real))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))))
      ((real_inv:real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)12)
      ((real_pow:real->num->real)
       ((real_mul:real->real->real) (x:real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1))
       ((real_add:real->real->real) (x:real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))
      2)))) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LT_RMUL),4,17;
      (real_lt:real->real->bool)
      ((real_div:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)3)
       ((real_mul:real->real->real) (x:real)
       ((real_add:real->real->real) (x:real)
       ((real_of_num:num->real)1))))
      ((real_mul:real->real->real) ((real_of_num:num->real)12)
      ((real_pow:real->num->real)
       ((real_mul:real->real->real) (x:real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1))
       ((real_add:real->real->real) (x:real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))
      2)))
      ((real_div:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        ((real_pow:real->num->real) (x:real) 2))
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        (x:real))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))))
      ((real_mul:real->real->real) ((real_of_num:num->real)12)
      ((real_pow:real->num->real)
       ((real_mul:real->real->real) (x:real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1))
       ((real_add:real->real->real) (x:real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))
      2))) [19]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [real_div]),4,18;
      (real_lt:real->real->bool)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) (x:real)
      ((real_mul:real->real->real)
       ((real_add:real->real->real) (x:real)
       ((real_of_num:num->real)1))
      ((real_pow:real->num->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (x:real))
       ((real_of_num:num->real)1))
      2))))
      ((real_div:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        ((real_pow:real->num->real) (x:real) 2))
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        (x:real))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))))
      ((real_mul:real->real->real) ((real_of_num:num->real)12)
      ((real_pow:real->num->real)
       ((real_mul:real->real->real) (x:real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1))
       ((real_add:real->real->real) (x:real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))
      2))) [20]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [GSYM REAL_POW_2;
  REAL_FIELD
    (parse_term
       "&0 < x\n    ==> &1 / (x * (x + &1) * (&2 * x + &1) pow 2) =\n        (&3 * x * (x + &1)) /\n        (&12 * (x * (x + &1) * (x + &1 / &2)) *\n               (x * (x + &1) * (x + &1 / &2)))")]),4,19;
      (real_lt:real->real->bool)
      ((real_sub:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_mul:real->real->real) (x:real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1))
       ((real_pow:real->num->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         (x:real))
        ((real_of_num:num->real)1))
       2))))
      ((real_div:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        ((real_pow:real->num->real) (x:real) 2))
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        (x:real))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))))
      ((real_mul:real->real->real) ((real_of_num:num->real)12)
      ((real_pow:real->num->real)
       ((real_mul:real->real->real) (x:real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1))
       ((real_add:real->real->real) (x:real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))
      2))))
      ((real_of_num:num->real)0) [21]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "a - b < &0 <=> a < b")]),4,20;
    qed by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,7,21;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  (\(n:num).
       (real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)(n:num))) tends_num_real
  (real_of_num:num->real)0
  ==> (\(n:num).
           (real_inv:real->real) ((real_of_num:num->real)(n:num))) tends_num_real
      (real_of_num:num->real)0 [22]
    from REWRITE_TAC [real_div; REAL_MUL_LID];
  (\(n:num). (real_inv:real->real) ((real_of_num:num->real)(n:num))) tends_num_real
  (real_of_num:num->real)0 [23]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "&1") SEQ_HARMONIC)),22;
  (~(1 = 0)
   ==> (\(n:num).
            (\(n:num).
                 (real_inv:real->real) ((real_of_num:num->real)(n:num)))
            (1 * (n:num) + 1)) tends_num_real
       (real_of_num:num->real)0)
  ==> (\(n:num).
           (real_inv:real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1))) tends_num_real
      (real_of_num:num->real)0 [24]
    from MIZ3_HOL_RAW (fun () -> (fun _ -> (REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_MUL; ARITH; MULT_CLAUSES])));
  (!(a:num) (b:num).
       ~((a:num) = 0)
       ==> (\(n:num).
                (\(n:num).
                     (real_inv:real->real)
                     ((real_of_num:num->real)(n:num)))
                ((a:num) * (n:num) + (b:num))) tends_num_real
           (real_of_num:num->real)0)
  ==> (\(n:num).
           (real_inv:real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1))) tends_num_real
      (real_of_num:num->real)0 [25]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "1"; parse_term "1"])))),24;
  (\(n:num). (real_inv:real->real) ((real_of_num:num->real)(n:num))) tends_num_real
  (real_of_num:num->real)0
  ==> (\(n:num).
           (real_inv:real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1))) tends_num_real
      (real_of_num:num->real)0 [26]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SEQ_SUBSEQ))),25;
  (\(n:num).
       (real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)(n:num))) tends_num_real
  (real_of_num:num->real)0
  ==> (\(n:num).
           (real_inv:real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1))) tends_num_real
      (real_of_num:num->real)0 [27]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_div; REAL_MUL_LID]),26;
  (\(n:num).
       (real_inv:real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)1))) tends_num_real
  (real_of_num:num->real)0 [28]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "&1") SEQ_HARMONIC)),27;
  (~(12 = 0)
   ==> (\(n:num).
            (\(n:num).
                 (real_inv:real->real) ((real_of_num:num->real)(n:num)))
            (12 * (n:num) + 6)) tends_num_real
       (real_of_num:num->real)0)
  ==> (\(n:num).
           (real_inv:real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)12)
            ((real_of_num:num->real)(n:num)))
           ((real_of_num:num->real)6))) tends_num_real
      (real_of_num:num->real)0 [29]
    from MIZ3_HOL_RAW (fun () -> (fun _ -> (REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_MUL; ARITH; MULT_CLAUSES])));
  (!(a:num) (b:num).
       ~((a:num) = 0)
       ==> (\(n:num).
                (\(n:num).
                     (real_inv:real->real)
                     ((real_of_num:num->real)(n:num)))
                ((a:num) * (n:num) + (b:num))) tends_num_real
           (real_of_num:num->real)0)
  ==> (\(n:num).
           (real_inv:real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)12)
            ((real_of_num:num->real)(n:num)))
           ((real_of_num:num->real)6))) tends_num_real
      (real_of_num:num->real)0 [30]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "12"; parse_term "6"])))),29;
  (\(n:num). (real_inv:real->real) ((real_of_num:num->real)(n:num))) tends_num_real
  (real_of_num:num->real)0
  ==> (\(n:num).
           (real_inv:real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)12)
            ((real_of_num:num->real)(n:num)))
           ((real_of_num:num->real)6))) tends_num_real
      (real_of_num:num->real)0 [31]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SEQ_SUBSEQ))),30;
  (\(n:num).
       (real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)(n:num))) tends_num_real
  (real_of_num:num->real)0
  ==> (\(n:num).
           (real_inv:real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)12)
            ((real_of_num:num->real)(n:num)))
           ((real_of_num:num->real)6))) tends_num_real
      (real_of_num:num->real)0 [32]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_div; REAL_MUL_LID]),31;
  (\(n:num).
       (real_inv:real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)12)
        ((real_of_num:num->real)(n:num)))
       ((real_of_num:num->real)6))) tends_num_real
  (real_of_num:num->real)0 [33]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "&1") SEQ_HARMONIC)),32;
  (\(n:num).
       (real_mul:real->real->real)
       ((real_inv:real->real) ((real_of_num:num->real)(n:num)))
       ((real_mul:real->real->real)
        ((real_inv:real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1)))
       ((real_inv:real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)12)
        ((real_of_num:num->real)(n:num)))
       ((real_of_num:num->real)6))))) tends_num_real
  (real_mul:real->real->real) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) ((real_of_num:num->real)0)
  ((real_of_num:num->real)0)) [34]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT (then_ (MATCH_MP_TAC SEQ_MUL) CONJ_TAC)),23,28,33;
  (\(n:num).
       (real_mul:real->real->real)
       ((real_inv:real->real) ((real_of_num:num->real)(n:num)))
       ((real_mul:real->real->real)
        ((real_inv:real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1)))
       ((real_inv:real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)12)
        ((real_of_num:num->real)(n:num)))
       ((real_of_num:num->real)6))))) tends_num_real
  (real_of_num:num->real)0 [35] by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV
  [SYM (REAL_RAT_REDUCE_CONV (parse_term "&0 * &0 * &0"))]),34;
  (\(n:num).
       (real_mul:real->real->real)
       ((real_inv:real->real) ((real_of_num:num->real)12))
       ((real_mul:real->real->real)
        ((real_inv:real->real) ((real_of_num:num->real)(n:num)))
       ((real_mul:real->real->real)
        ((real_inv:real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1)))
       ((real_inv:real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_inv:real->real) ((real_of_num:num->real)2))))))) tends_num_real
  (real_of_num:num->real)0 [36]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_FIELD
     (parse_term
        "inv(&12) * x * y * inv(&n + inv(&2)) = x * y * inv(&12 * &n + &6)")]),35;
  (\(n:num).
       (real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_mul:real->real->real) ((real_of_num:num->real)12)
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))))))) tends_num_real
  (real_of_num:num->real)0 [37]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_div; REAL_INV_MUL; REAL_MUL_LID]),36;
  (\(n:num).
       (real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_mul:real->real->real) ((real_of_num:num->real)12)
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))))))) tends_num_real
  (real_of_num:num->real)0 /\
  (\(n:num).
       (real_sub:real->real->real)
       ((ln:real->real)
       ((real_div:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_of_num:num->real)(n:num))))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))))) tends_num_real
  (real_of_num:num->real)0 [38]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STIRLING_DELTA_LIMIT]),37;
  (\(n:num).
       (real_sub:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_mul:real->real->real) ((real_of_num:num->real)12)
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))))
       ((real_sub:real->real->real)
        ((ln:real->real)
        ((real_div:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_of_num:num->real)1))
        ((real_of_num:num->real)(n:num))))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))) tends_num_real
  (real_sub:real->real->real) ((real_of_num:num->real)0)
  ((real_of_num:num->real)0) [39]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SEQ_SUB),38;
  (\(n:num).
       (real_sub:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_mul:real->real->real) ((real_of_num:num->real)12)
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))))
       ((real_sub:real->real->real)
        ((ln:real->real)
        ((real_div:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_of_num:num->real)1))
        ((real_of_num:num->real)(n:num))))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))) tends_num_real
  (real_of_num:num->real)0 [40]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_SUB_RZERO]),39;
  (!(x:real).
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
       ==> ((\(_130000:real).
                 (real_sub:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)12)
                 ((real_mul:real->real->real) (_130000:real)
                 ((real_mul:real->real->real)
                  ((real_add:real->real->real) (_130000:real)
                  ((real_of_num:num->real)1))
                 ((real_add:real->real->real) (_130000:real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)2)))))))
                 ((real_sub:real->real->real)
                  ((ln:real->real)
                  ((real_div:real->real->real)
                   ((real_add:real->real->real) (_130000:real)
                   ((real_of_num:num->real)1))
                  (_130000:real)))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_add:real->real->real) (_130000:real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)2)))))) diffl
            (real_sub:real->real->real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_mul:real->real->real) (x:real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real) (x:real)
             ((real_of_num:num->real)1))
            ((real_pow:real->num->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              (x:real))
             ((real_of_num:num->real)1))
            2))))
            ((real_div:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)3)
              ((real_pow:real->num->real) (x:real) 2))
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)3)
              (x:real))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)2))))
            ((real_mul:real->real->real) ((real_of_num:num->real)12)
            ((real_pow:real->num->real)
             ((real_mul:real->real->real) (x:real)
             ((real_mul:real->real->real)
              ((real_add:real->real->real) (x:real)
              ((real_of_num:num->real)1))
             ((real_add:real->real->real) (x:real)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)2)))))
            2))))
           (x:real) /\
           (real_lt:real->real->bool)
           ((real_sub:real->real->real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_mul:real->real->real) (x:real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real) (x:real)
             ((real_of_num:num->real)1))
            ((real_pow:real->num->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              (x:real))
             ((real_of_num:num->real)1))
            2))))
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)3)
             ((real_pow:real->num->real) (x:real) 2))
            ((real_add:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)3)
             (x:real))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2))))
           ((real_mul:real->real->real) ((real_of_num:num->real)12)
           ((real_pow:real->num->real)
            ((real_mul:real->real->real) (x:real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real) (x:real)
             ((real_of_num:num->real)1))
            ((real_add:real->real->real) (x:real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2)))))
           2))))
           ((real_of_num:num->real)0)) /\
  (\(n:num).
       (real_sub:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_mul:real->real->real) ((real_of_num:num->real)12)
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))))
       ((real_sub:real->real->real)
        ((ln:real->real)
        ((real_div:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_of_num:num->real)1))
        ((real_of_num:num->real)(n:num))))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))) tends_num_real
  (real_of_num:num->real)0 [41]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,40;
  (!(x:real).
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
       ==> ((\(_130000:real).
                 (real_sub:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)12)
                 ((real_mul:real->real->real) (_130000:real)
                 ((real_mul:real->real->real)
                  ((real_add:real->real->real) (_130000:real)
                  ((real_of_num:num->real)1))
                 ((real_add:real->real->real) (_130000:real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)2)))))))
                 ((real_sub:real->real->real)
                  ((ln:real->real)
                  ((real_div:real->real->real)
                   ((real_add:real->real->real) (_130000:real)
                   ((real_of_num:num->real)1))
                  (_130000:real)))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_add:real->real->real) (_130000:real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)2)))))) diffl
            (\(x:real).
                 (real_sub:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_mul:real->real->real) (x:real)
                 ((real_mul:real->real->real)
                  ((real_add:real->real->real) (x:real)
                  ((real_of_num:num->real)1))
                 ((real_pow:real->num->real)
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   (x:real))
                  ((real_of_num:num->real)1))
                 2))))
                 ((real_div:real->real->real)
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)3)
                   ((real_pow:real->num->real) (x:real) 2))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)3)
                   (x:real))
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)1)
                  ((real_of_num:num->real)2))))
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)12)
                 ((real_pow:real->num->real)
                  ((real_mul:real->real->real) (x:real)
                  ((real_mul:real->real->real)
                   ((real_add:real->real->real) (x:real)
                   ((real_of_num:num->real)1))
                  ((real_add:real->real->real) (x:real)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)1)
                  ((real_of_num:num->real)2)))))
                 2))))
            (x:real))
           (x:real) /\
           (real_lt:real->real->bool)
           ((\(x:real).
                 (real_sub:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_mul:real->real->real) (x:real)
                 ((real_mul:real->real->real)
                  ((real_add:real->real->real) (x:real)
                  ((real_of_num:num->real)1))
                 ((real_pow:real->num->real)
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   (x:real))
                  ((real_of_num:num->real)1))
                 2))))
                 ((real_div:real->real->real)
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)3)
                   ((real_pow:real->num->real) (x:real) 2))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)3)
                   (x:real))
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)1)
                  ((real_of_num:num->real)2))))
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)12)
                 ((real_pow:real->num->real)
                  ((real_mul:real->real->real) (x:real)
                  ((real_mul:real->real->real)
                   ((real_add:real->real->real) (x:real)
                   ((real_of_num:num->real)1))
                  ((real_add:real->real->real) (x:real)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)1)
                  ((real_of_num:num->real)2)))))
                 2))))
           (x:real))
           ((real_of_num:num->real)0)) /\
  (\(n:num).
       (real_sub:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_mul:real->real->real) ((real_of_num:num->real)12)
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))))
       ((real_sub:real->real->real)
        ((ln:real->real)
        ((real_div:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_of_num:num->real)1))
        ((real_of_num:num->real)(n:num))))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))))) tends_num_real
  (real_of_num:num->real)0 [42]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [])),41;
  ?(f':real->real).
      (!(x:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real)
           ==> ((\(_130000:real).
                     (real_sub:real->real->real)
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)12)
                     ((real_mul:real->real->real) (_130000:real)
                     ((real_mul:real->real->real)
                      ((real_add:real->real->real) (_130000:real)
                      ((real_of_num:num->real)1))
                     ((real_add:real->real->real) (_130000:real)
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_of_num:num->real)2)))))))
                     ((real_sub:real->real->real)
                      ((ln:real->real)
                      ((real_div:real->real->real)
                       ((real_add:real->real->real) (_130000:real)
                       ((real_of_num:num->real)1))
                      (_130000:real)))
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_add:real->real->real) (_130000:real)
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_of_num:num->real)2)))))) diffl
                (f':real->real) (x:real))
               (x:real) /\
               (real_lt:real->real->bool) ((f':real->real) (x:real))
               ((real_of_num:num->real)0)) /\
      (\(n:num).
           (real_sub:real->real->real)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_mul:real->real->real) ((real_of_num:num->real)12)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)1))
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2)))))))
           ((real_sub:real->real->real)
            ((ln:real->real)
            ((real_div:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((real_of_num:num->real)1))
            ((real_of_num:num->real)(n:num))))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2)))))) tends_num_real
      (real_of_num:num->real)0 [43]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC
  (parse_term
     "\\x. &1 / (x * (x + &1) * (&2 * x + &1) pow 2) -\n                  (&3 * x pow 2 + &3 * x + &1 / &2) /\n                  (&12 * (x * (x + &1) * (x + &1 / &2)) pow 2)")),42;
  !(n:num).
      ~((n:num) = 0)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_sub:real->real->real)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_mul:real->real->real) ((real_of_num:num->real)12)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)1))
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2)))))))
          ((real_sub:real->real->real)
           ((ln:real->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)1))
           ((real_of_num:num->real)(n:num))))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2)))))) [44]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC POSITIVE_DIFF_LEMMA),43;
  !(n:num).
      ~((n:num) = 0)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)1)
           ((real_inv:real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)12)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)1))
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_mul:real->real->real) ((real_of_num:num->real)1)
           ((real_inv:real->real) ((real_of_num:num->real)2)))))))))
          ((real_sub:real->real->real)
           ((ln:real->real)
           ((real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)1))
           ((real_inv:real->real) ((real_of_num:num->real)(n:num)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)1)
          ((real_inv:real->real)
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_mul:real->real->real) ((real_of_num:num->real)1)
          ((real_inv:real->real) ((real_of_num:num->real)2)))))))) [45]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM real_div]),44;
  !(n:num).
      ~((n:num) = 0)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_sub:real->real->real)
           ((real_div:real->real->real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_mul:real->real->real) ((real_of_num:num->real)12)
            ((real_mul:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)1)))))
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2))))
          ((real_sub:real->real->real)
           ((ln:real->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)1))
           ((real_of_num:num->real)(n:num))))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2)))))) [46]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC; GSYM REAL_INV_MUL]),45;
  !(n:num).
      ~((n:num) = 0)
      ==> (real_lt:real->real->bool)
          ((ln:real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1))
          ((real_of_num:num->real)(n:num))))
          ((real_add:real->real->real)
           ((real_div:real->real->real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_mul:real->real->real) ((real_of_num:num->real)12)
            ((real_mul:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)1)))))
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2))))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2))))) [47]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ARITH (parse_term "a < b + c <=> &0 < b - (a - c)")]),46;
  !(n:num).
      ~((n:num) = 0)
      ==> (real_lt:real->real->bool)
          ((ln:real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1))
          ((real_of_num:num->real)(n:num))))
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_mul:real->real->real) ((real_of_num:num->real)12)
            ((real_mul:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)1)))))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2)))) [48]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "(&1 / x + &1) / y = &1 / x / y + &1 / y")]),47;
  !(n:num).
      ~((n:num) = 0)
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real)
           ((ln:real->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)1))
           ((real_of_num:num->real)(n:num))))
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2))))
          ((real_add:real->real->real)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_mul:real->real->real) ((real_of_num:num->real)12)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1)))))
          ((real_of_num:num->real)1)) [49]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM REAL_LT_RDIV_EQ; REAL_ARITH (parse_term "&0 < &n + &1 / &2")]),48;
  !(n:num).
      ~((n:num) = 0)
      ==> (real_lt:real->real->bool)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2)))
           ((ln:real->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)1))
           ((real_of_num:num->real)(n:num)))))
          ((real_of_num:num->real)1))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_mul:real->real->real) ((real_of_num:num->real)12)
          ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_of_num:num->real)1))))) [50]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ARITH (parse_term "a * b - &1 < c <=> b * a < c + &1")]),49;
  !(n:num).
      ~((real_of_num:num->real)(n:num) = (real_of_num:num->real)0)
      ==> (real_lt:real->real->bool)
          ((real_sub:real->real->real) ((stirling:num->real) (n:num))
          ((stirling:num->real) ((n:num) + 1)))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_mul:real->real->real) ((real_of_num:num->real)12)
          ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_of_num:num->real)1))))) [51]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_OF_NUM_EQ; STIRLING_DIFF]),50;
  !(n:num).
      ~((real_of_num:num->real)(n:num) = (real_of_num:num->real)0)
      ==> (real_lt:real->real->bool)
          ((real_sub:real->real->real) ((stirling:num->real) (n:num))
          ((stirling:num->real) ((n:num) + 1)))
          ((real_sub:real->real->real)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_mul:real->real->real) ((real_of_num:num->real)12)
           ((real_of_num:num->real)(n:num))))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_mul:real->real->real) ((real_of_num:num->real)12)
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_of_num:num->real)1))))) [52]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [REAL_FIELD
     (parse_term
        "~(&n = &0) ==> &1 / (&12 * &n) - &1 / (&12 * (&n + &1)) =\n                    &1 / (&12 * &n * (&n + &1))")]),51;
  !(n:num).
      ~((real_of_num:num->real)(n:num) = (real_of_num:num->real)0)
      ==> (real_gt:real->real->bool)
          ((real_sub:real->real->real)
           ((stirling:num->real) ((n:num) + 1))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_mul:real->real->real) ((real_of_num:num->real)12)
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_of_num:num->real)1)))))
          ((real_sub:real->real->real) ((stirling:num->real) (n:num))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_mul:real->real->real) ((real_of_num:num->real)12)
          ((real_of_num:num->real)(n:num))))) [53]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ARITH (parse_term "a - b > c - d <=> c - a < d - b")]),52;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD]),53;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence it converges to *something*.                                        *)
(* ------------------------------------------------------------------------- *)

let STIRLING_UPPERBOUND = Miz3_inline.prove
 (`!n. stirling(SUC n) <= &1`,
  ("@binding:100/stirling.ml:252:4:STIRLING_UPPERBOUND:0", {miz|!(n:num).
    (real_le:real->real->bool)
    ((stirling:num->real) ((SUC:num->num) (n:num)))
    ((real_of_num:num->real)1) [1]
proof
  (real_le:real->real->bool)
  ((real_sub:real->real->real) ((real_of_num:num->real)0)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)))
   ((real_of_num:num->real)0))
  ((real_of_num:num->real)1)))
  ((real_of_num:num->real)1) [2] by CONV_TAC REAL_RAT_REDUCE_CONV;
  (real_le:real->real->bool)
  ((real_sub:real->real->real)
   ((ln:real->real) ((real_of_num:num->real)1))
  ((real_sub:real->real->real)
   ((real_mul:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)))
   ((ln:real->real) ((real_of_num:num->real)1)))
  ((real_of_num:num->real)1)))
  ((real_of_num:num->real)1) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LN_1]),2;
  (real_le:real->real->bool)
  ((real_sub:real->real->real)
   ((ln:real->real)
   ((real_of_num:num->real)((FACT:num->num) ((SUC:num->num) 0))))
  ((real_sub:real->real->real)
   ((real_mul:real->real->real)
    ((real_add:real->real->real)
     ((real_of_num:num->real)((SUC:num->num) 0))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)))
   ((ln:real->real) ((real_of_num:num->real)((SUC:num->num) 0))))
  ((real_of_num:num->real)((SUC:num->num) 0))))
  ((real_of_num:num->real)1) [4]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC NUM_REDUCE_CONV),3;
  (real_le:real->real->bool) ((stirling:num->real) ((SUC:num->num) 0))
  ((real_of_num:num->real)1) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [stirling]),4;
  !(n:num).
      (real_le:real->real->bool)
      ((stirling:num->real) ((SUC:num->num) (n:num)))
      ((real_of_num:num->real)1)
      ==> (real_le:real->real->bool)
          ((stirling:num->real)
          ((SUC:num->num) ((SUC:num->num) (n:num))))
          ((real_of_num:num->real)1) [6]
  proof
    let n be num;
    assume (real_le:real->real->bool)
           ((stirling:num->real) ((SUC:num->num) (n:num)))
           ((real_of_num:num->real)1) [7];
    ~((SUC:num->num) (n:num) = 0) [8]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),7;
    (real_lt:real->real->bool)
    ((stirling:num->real) ((SUC:num->num) (n:num) + 1))
    ((stirling:num->real) ((SUC:num->num) (n:num))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC STIRLING_DECREASES),7,8;
    (real_le:real->real->bool)
    ((stirling:num->real) ((SUC:num->num) (n:num) + 1))
    ((stirling:num->real) ((SUC:num->num) (n:num))) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LT_IMP_LE),7,9;
    (real_le:real->real->bool)
    ((stirling:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))
    ((stirling:num->real) ((SUC:num->num) (n:num))) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "SUC(SUC n) = SUC n + 1")]),7,10;
    (real_le:real->real->bool)
    ((stirling:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))
    ((stirling:num->real) ((SUC:num->num) (n:num))) /\
    (real_le:real->real->bool)
    ((stirling:num->real) ((SUC:num->num) (n:num)))
    ((real_of_num:num->real)1) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),7,11;
    ?(y:real).
        (real_le:real->real->bool)
        ((stirling:num->real)
        ((SUC:num->num) ((SUC:num->num) (n:num))))
        (y:real) /\
        (real_le:real->real->bool) (y:real) ((real_of_num:num->real)1) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "stirling(SUC n)")),7,12;
    (real_le:real->real->bool)
    ((stirling:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))
    ((real_of_num:num->real)1) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LE_TRANS),7,13;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),7,14;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),5,6;
|miz}));;

let STIRLING_LOWERBOUND = Miz3_inline.prove
 (`!n. -- &1 <= stirling(SUC n)`,
  ("@binding:100/stirling.ml:264:4:STIRLING_LOWERBOUND:0", {miz|!(n:num).
    (real_le:real->real->bool)
    ((real_neg:real->real) ((real_of_num:num->real)1))
    ((stirling:num->real) ((SUC:num->num) (n:num))) [1]
proof
  let n be num;
  (real_le:real->real->bool)
  ((real_neg:real->real) ((real_of_num:num->real)1))
  ((real_sub:real->real->real)
   ((real_sub:real->real->real) ((real_of_num:num->real)0)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2)))
    ((real_of_num:num->real)0))
   ((real_of_num:num->real)1)))
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_mul:real->real->real) ((real_of_num:num->real)12)
  ((real_of_num:num->real)1)))) [2] by CONV_TAC REAL_RAT_REDUCE_CONV;
  (real_le:real->real->bool)
  ((real_neg:real->real) ((real_of_num:num->real)1))
  ((real_sub:real->real->real)
   ((real_sub:real->real->real)
    ((ln:real->real) ((real_of_num:num->real)1))
   ((real_sub:real->real->real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2)))
    ((ln:real->real) ((real_of_num:num->real)1)))
   ((real_of_num:num->real)1)))
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_mul:real->real->real) ((real_of_num:num->real)12)
  ((real_of_num:num->real)1)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LN_1]),2;
  (real_le:real->real->bool)
  ((real_neg:real->real) ((real_of_num:num->real)1))
  ((real_sub:real->real->real)
   ((real_sub:real->real->real)
    ((ln:real->real)
    ((real_of_num:num->real)((FACT:num->num) ((SUC:num->num) 0))))
   ((real_sub:real->real->real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_of_num:num->real)((SUC:num->num) 0))
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2)))
    ((ln:real->real) ((real_of_num:num->real)((SUC:num->num) 0))))
   ((real_of_num:num->real)((SUC:num->num) 0))))
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_mul:real->real->real) ((real_of_num:num->real)12)
  ((real_of_num:num->real)((SUC:num->num) 0))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC NUM_REDUCE_CONV),3;
  (real_le:real->real->bool)
  ((real_neg:real->real) ((real_of_num:num->real)1))
  ((real_sub:real->real->real)
   ((stirling:num->real) ((SUC:num->num) 0))
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_mul:real->real->real) ((real_of_num:num->real)12)
  ((real_of_num:num->real)((SUC:num->num) 0))))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [stirling]),4;
  !(n:num).
      (real_le:real->real->bool)
      ((real_neg:real->real) ((real_of_num:num->real)1))
      ((real_sub:real->real->real)
       ((stirling:num->real) ((SUC:num->num) (n:num)))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) ((real_of_num:num->real)12)
      ((real_of_num:num->real)((SUC:num->num) (n:num))))))
      ==> (real_le:real->real->bool)
          ((real_neg:real->real) ((real_of_num:num->real)1))
          ((real_sub:real->real->real)
           ((stirling:num->real)
           ((SUC:num->num) ((SUC:num->num) (n:num))))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_mul:real->real->real) ((real_of_num:num->real)12)
          ((real_of_num:num->real)((SUC:num->num)
                                  ((SUC:num->num) (n:num))))))) [6]
  proof
    let n be num;
    assume (real_le:real->real->bool)
           ((real_neg:real->real) ((real_of_num:num->real)1))
           ((real_sub:real->real->real)
            ((stirling:num->real) ((SUC:num->num) (n:num)))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_mul:real->real->real) ((real_of_num:num->real)12)
           ((real_of_num:num->real)((SUC:num->num) (n:num)))))) [7];
    ~((SUC:num->num) (n:num) = 0) [8]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),7;
    (real_gt:real->real->bool)
    ((real_sub:real->real->real)
     ((stirling:num->real) ((SUC:num->num) (n:num) + 1))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_mul:real->real->real) ((real_of_num:num->real)12)
    ((real_of_num:num->real)((SUC:num->num) (n:num) + 1)))))
    ((real_sub:real->real->real)
     ((stirling:num->real) ((SUC:num->num) (n:num)))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_mul:real->real->real) ((real_of_num:num->real)12)
    ((real_of_num:num->real)((SUC:num->num) (n:num)))))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC STIRLING_INCREASES),7,8;
    (real_le:real->real->bool)
    ((real_sub:real->real->real)
     ((stirling:num->real) ((SUC:num->num) (n:num)))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_mul:real->real->real) ((real_of_num:num->real)12)
    ((real_of_num:num->real)((SUC:num->num) (n:num))))))
    ((real_sub:real->real->real)
     ((stirling:num->real) ((SUC:num->num) (n:num) + 1))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_mul:real->real->real) ((real_of_num:num->real)12)
    ((real_of_num:num->real)((SUC:num->num) (n:num) + 1))))) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "b > a ==> a <= b"))),7,9;
    (real_le:real->real->bool)
    ((real_sub:real->real->real)
     ((stirling:num->real) ((SUC:num->num) (n:num)))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_mul:real->real->real) ((real_of_num:num->real)12)
    ((real_of_num:num->real)((SUC:num->num) (n:num))))))
    ((real_sub:real->real->real)
     ((stirling:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_mul:real->real->real) ((real_of_num:num->real)12)
    ((real_of_num:num->real)((SUC:num->num) ((SUC:num->num) (n:num))))))) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "SUC(SUC n) = SUC n + 1")]),7,10;
    (real_le:real->real->bool)
    ((real_neg:real->real) ((real_of_num:num->real)1))
    ((real_sub:real->real->real)
     ((stirling:num->real) ((SUC:num->num) (n:num)))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_mul:real->real->real) ((real_of_num:num->real)12)
    ((real_of_num:num->real)((SUC:num->num) (n:num)))))) /\
    (real_le:real->real->bool)
    ((real_sub:real->real->real)
     ((stirling:num->real) ((SUC:num->num) (n:num)))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_mul:real->real->real) ((real_of_num:num->real)12)
    ((real_of_num:num->real)((SUC:num->num) (n:num))))))
    ((real_sub:real->real->real)
     ((stirling:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_mul:real->real->real) ((real_of_num:num->real)12)
    ((real_of_num:num->real)((SUC:num->num) ((SUC:num->num) (n:num))))))) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),7,11;
    ?(y:real).
        (real_le:real->real->bool)
        ((real_neg:real->real) ((real_of_num:num->real)1))
        (y:real) /\
        (real_le:real->real->bool) (y:real)
        ((real_sub:real->real->real)
         ((stirling:num->real)
         ((SUC:num->num) ((SUC:num->num) (n:num))))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_mul:real->real->real) ((real_of_num:num->real)12)
        ((real_of_num:num->real)((SUC:num->num)
                                ((SUC:num->num) (n:num))))))) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "stirling(SUC n) - &1 / (&12 * &(SUC n))")),7,12;
    (real_le:real->real->bool)
    ((real_neg:real->real) ((real_of_num:num->real)1))
    ((real_sub:real->real->real)
     ((stirling:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_mul:real->real->real) ((real_of_num:num->real)12)
    ((real_of_num:num->real)((SUC:num->num) ((SUC:num->num) (n:num))))))) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LE_TRANS),7,13;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),7,14;
  !(n:num).
      (real_le:real->real->bool)
      ((real_neg:real->real) ((real_of_num:num->real)1))
      ((real_sub:real->real->real)
       ((stirling:num->real) ((SUC:num->num) (n:num)))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) ((real_of_num:num->real)12)
      ((real_of_num:num->real)((SUC:num->num) (n:num)))))) [15]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),5,6;
  (real_le:real->real->bool)
  ((real_neg:real->real) ((real_of_num:num->real)1))
  ((real_sub:real->real->real)
   ((stirling:num->real) ((SUC:num->num) (n:num)))
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_mul:real->real->real) ((real_of_num:num->real)12)
  ((real_of_num:num->real)((SUC:num->num) (n:num)))))) [16]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),15;
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) ((real_of_num:num->real)12)
  ((real_of_num:num->real)((SUC:num->num) (n:num)))) [17]
    from REWRITE_TAC [REAL_OF_NUM_MUL; REAL_POS];
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_mul:real->real->real) ((real_of_num:num->real)12)
  ((real_of_num:num->real)((SUC:num->num) (n:num))))) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_div; REAL_MUL_LID; REAL_LE_INV_EQ]),17;
  (real_le:real->real->bool)
  ((real_sub:real->real->real)
   ((stirling:num->real) ((SUC:num->num) (n:num)))
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_mul:real->real->real) ((real_of_num:num->real)12)
  ((real_of_num:num->real)((SUC:num->num) (n:num))))))
  ((stirling:num->real) ((SUC:num->num) (n:num))) [19]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_ARITH (parse_term "a - b <= a <=> &0 <= b")]),18;
  (real_le:real->real->bool)
  ((real_neg:real->real) ((real_of_num:num->real)1))
  ((real_sub:real->real->real)
   ((stirling:num->real) ((SUC:num->num) (n:num)))
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_mul:real->real->real) ((real_of_num:num->real)12)
  ((real_of_num:num->real)((SUC:num->num) (n:num)))))) /\
  (real_le:real->real->bool)
  ((real_sub:real->real->real)
   ((stirling:num->real) ((SUC:num->num) (n:num)))
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_mul:real->real->real) ((real_of_num:num->real)12)
  ((real_of_num:num->real)((SUC:num->num) (n:num))))))
  ((stirling:num->real) ((SUC:num->num) (n:num))) [20]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),16,19;
  ?(y:real).
      (real_le:real->real->bool)
      ((real_neg:real->real) ((real_of_num:num->real)1))
      (y:real) /\
      (real_le:real->real->bool) (y:real)
      ((stirling:num->real) ((SUC:num->num) (n:num))) [21]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "stirling(SUC n) - &1 / (&12 * &(SUC n))")),20;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_LE_TRANS),21;
|miz}));;

let STIRLING_MONO = Miz3_inline.prove
 (`!m n. ~(m = 0) /\ m <= n ==> stirling n <= stirling m`,
  ("@binding:100/stirling.ml:283:4:STIRLING_MONO:0", {miz|!(m:num) (n:num).
    ~((m:num) = 0) /\ (m:num) <= (n:num)
    ==> (real_le:real->real->bool) ((stirling:num->real) (n:num))
        ((stirling:num->real) (m:num)) [1]
proof
  !(n:num) (m:num).
      (m:num) <= (n:num)
      ==> ~((m:num) = 0)
      ==> (real_le:real->real->bool) ((stirling:num->real) (n:num))
          ((stirling:num->real) (m:num)) [2]
  proof
    let n m be num;
    assume (m:num) <= (n:num) [3];
    assume ~((m:num) = 0) [4];
    !(d:num).
        (real_le:real->real->bool)
        ((stirling:num->real) ((m:num) + (d:num)))
        ((stirling:num->real) (m:num)) [5]
    proof
      let d be num;
      (real_le:real->real->bool) ((stirling:num->real) ((m:num) + 0))
      ((stirling:num->real) (m:num)) [6]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ADD_CLAUSES; REAL_LE_REFL]),4;
      !(d:num).
          (real_le:real->real->bool)
          ((stirling:num->real) ((m:num) + (d:num)))
          ((stirling:num->real) (m:num))
          ==> (real_le:real->real->bool)
              ((stirling:num->real) ((m:num) + (SUC:num->num) (d:num)))
              ((stirling:num->real) (m:num)) [7]
      proof
        let d be num;
        assume (real_le:real->real->bool)
               ((stirling:num->real) ((m:num) + (d:num)))
               ((stirling:num->real) (m:num)) [8];
        (real_le:real->real->bool)
        ((stirling:num->real) ((SUC:num->num) ((m:num) + (d:num))))
        ((stirling:num->real) ((m:num) + (d:num))) /\
        (real_le:real->real->bool)
        ((stirling:num->real) ((m:num) + (d:num)))
        ((stirling:num->real) (m:num)) [9]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [ADD1; REAL_LT_IMP_LE; STIRLING_DECREASES; ADD_EQ_0]),4,8;
        ?(y:real).
            (real_le:real->real->bool)
            ((stirling:num->real) ((SUC:num->num) ((m:num) + (d:num))))
            (y:real) /\
            (real_le:real->real->bool) (y:real)
            ((stirling:num->real) (m:num)) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "stirling(m + d)")),4,8,9;
        (real_le:real->real->bool)
        ((stirling:num->real) ((SUC:num->num) ((m:num) + (d:num))))
        ((stirling:num->real) (m:num)) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),4,8,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; REAL_LE_REFL]),4,8,11;
      !(d:num).
          (real_le:real->real->bool)
          ((stirling:num->real) ((m:num) + (d:num)))
          ((stirling:num->real) (m:num)) [12]
        by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "d:num"), (parse_term "d:num"))),4,12;
    (?(d:num). (n:num) = (m:num) + (d:num))
    ==> (real_le:real->real->bool) ((stirling:num->real) (n:num))
        ((stirling:num->real) (m:num)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),4,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [LE_EXISTS]))),4,3,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let STIRLING_CONVERGES = Miz3_inline.prove
 (`?c. stirling --> c`,
  ("@binding:100/stirling.ml:293:4:STIRLING_CONVERGES:0", {miz|?(c:real). (stirling:num->real) tends_num_real (c:real) [1]
proof
  !(n:num).
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((stirling:num->real) ((SUC:num->num) (n:num))))
      ((real_of_num:num->real)2) [2] by SIMP_TAC
  [REAL_ARITH (parse_term "-- &1 <= x /\\ x <= &1 ==> abs(x) < &2");
  STIRLING_UPPERBOUND;
  STIRLING_LOWERBOUND];
  !(n:num).
      0 <= (n:num)
      ==> (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((stirling:num->real) ((SUC:num->num) (n:num))))
          ((real_of_num:num->real)2) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_0]),2;
  ?(k:real) (N:num).
      !(n:num).
          (N:num) <= (n:num)
          ==> (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((stirling:num->real) ((SUC:num->num) (n:num))))
              (k:real) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY EXISTS_TAC [parse_term "&2"; parse_term "0"]),3;
  (bounded:(real)metric#(num->num->bool)->(num->real)->bool)
  ((mr1:(real)metric),((>=):num->num->bool))
  (\(n:num). (stirling:num->real) ((SUC:num->num) (n:num))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MR1_BOUNDED; GE; LE_REFL]),4;
  !(n:num) (m:num).
      (m:num) <= (n:num)
      ==> (real_le:real->real->bool)
          ((stirling:num->real) ((SUC:num->num) (n:num)))
          ((stirling:num->real) ((SUC:num->num) (m:num))) [6]
  proof
    let n m be num;
    (m:num) <= (n:num)
    ==> (real_le:real->real->bool)
        ((stirling:num->real) ((SUC:num->num) (n:num)))
        ((stirling:num->real) ((SUC:num->num) (m:num))) [7]
    proof
      assume (m:num) <= (n:num) [8];
      (m:num) <= (n:num)
      ==> ~((SUC:num->num) (m:num) = 0) /\
          (SUC:num->num) (m:num) <= (SUC:num->num) (n:num) [9]
        from ARITH_TAC;
      ~((SUC:num->num) (m:num) = 0) /\
      (SUC:num->num) (m:num) <= (SUC:num->num) (n:num) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),8,9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC STIRLING_MONO),8,10;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),7;
  !(m:num) (n:num).
      (m:num) <= (n:num)
      ==> (real_le:real->real->bool)
          ((stirling:num->real) ((SUC:num->num) (n:num)))
          ((stirling:num->real) ((SUC:num->num) (m:num))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),6;
  (!(m:num) (n:num).
       (m:num) <= (n:num)
       ==> (real_le:real->real->bool)
           ((stirling:num->real) ((SUC:num->num) (m:num)))
           ((stirling:num->real) ((SUC:num->num) (n:num)))) \/
  (!(m:num) (n:num).
       (m:num) <= (n:num)
       ==> (real_le:real->real->bool)
           ((stirling:num->real) ((SUC:num->num) (n:num)))
           ((stirling:num->real) ((SUC:num->num) (m:num)))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (DISJ2_TAC),11;
  (mono:(num->real)->bool)
  (\(n:num). (stirling:num->real) ((SUC:num->num) (n:num))) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mono; real_ge]),12;
  (bounded:(real)metric#(num->num->bool)->(num->real)->bool)
  ((mr1:(real)metric),((>=):num->num->bool))
  (\(n:num). (stirling:num->real) ((SUC:num->num) (n:num))) /\
  (mono:(num->real)->bool)
  (\(n:num). (stirling:num->real) ((SUC:num->num) (n:num))) [14]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),5,13;
  (convergent:(num->real)->bool)
  (\(n:num). (stirling:num->real) ((SUC:num->num) (n:num))) [15]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SEQ_BCONV),14;
  ?(c:real).
      (\(n:num). (stirling:num->real) ((SUC:num->num) (n:num))) tends_num_real
      (c:real) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM convergent]),15;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SEQ_SUC]),16;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now derive Wallis's infinite product.                                     *)
(* ------------------------------------------------------------------------- *)

let [PI2_LT; PI2_LE; PI2_NZ] = [(Miz3_inline.theorem "@binding:100/stirling.ml:310:5:PI2_LT:0" {miz|(real_lt:real->real->bool) ((real_of_num:num->real)0)
((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) [1]
proof
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (pi:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2)) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2)) /\
      ~((real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2) =
        (real_of_num:num->real)0) [2] by REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) /\
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) /\
  ~((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2) =
    (real_of_num:num->real)0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC PI_POS),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "&0 < pi / &2 /\\ &0 <= pi / &2 /\\ ~(pi / &2 = &0)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 0))),3;
|miz});(Miz3_inline.theorem "@binding:100/stirling.ml:310:13:PI2_LE:0" {miz|(real_le:real->real->bool) ((real_of_num:num->real)0)
((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) [1]
proof
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (pi:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2)) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2)) /\
      ~((real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2) =
        (real_of_num:num->real)0) [2] by REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) /\
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) /\
  ~((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2) =
    (real_of_num:num->real)0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC PI_POS),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "&0 < pi / &2 /\\ &0 <= pi / &2 /\\ ~(pi / &2 = &0)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 1))),3;
|miz});(Miz3_inline.theorem "@binding:100/stirling.ml:310:21:PI2_NZ:0" {miz|~((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2) =
  (real_of_num:num->real)0) [1]
proof
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (pi:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2)) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2)) /\
      ~((real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2) =
        (real_of_num:num->real)0) [2] by REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) /\
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) /\
  ~((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2) =
    (real_of_num:num->real)0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC PI_POS),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "&0 < pi / &2 /\\ &0 <= pi / &2 /\\ ~(pi / &2 = &0)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 2))),3;
|miz})];;

let WALLIS_PARTS = Miz3_inline.prove
 (`!n. (&n + &2) * integral(&0,pi / &2) (\x. sin(x) pow (n + 2)) =
       (&n + &1) * integral(&0,pi / &2) (\x. sin(x) pow n)`,
  ("@binding:100/stirling.ml:314:4:WALLIS_PARTS:0", {miz|!(n:num).
    (real_mul:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)2))
    ((integral:real#real->(real->real)->real)
     ((real_of_num:num->real)0,
      (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real))
         ((n:num) + 2))) =
    (real_mul:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)1))
    ((integral:real#real->(real->real)->real)
     ((real_of_num:num->real)0,
      (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num))) [1]
proof
  let n be num;
  !(x:real).
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_le:real->real->bool) (x:real)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2))
      ==> ((\(x:real).
                (real_pow:real->num->real) ((sin:real->real) (x:real))
                ((n:num) + 1)) diffl
           (real_mul:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((sin:real->real) (x:real))
            (n:num))
           ((cos:real->real) (x:real))))
          (x:real) [2]
  proof
    let x be real;
    (real_le:real->real->bool) (x:real)
    ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> ((\(x:real).
              (real_pow:real->num->real) ((sin:real->real) (x:real))
              ((n:num) + 1)) diffl
         (real_mul:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_of_num:num->real)1))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((sin:real->real) (x:real))
          (n:num))
         ((cos:real->real) (x:real))))
        (x:real) [3]
    proof
      assume (real_le:real->real->bool) (x:real)
             ((real_div:real->real->real) (pi:real)
             ((real_of_num:num->real)2)) [4];
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (x:real) [5];
      (real_mul:real->real->real)
      ((real_mul:real->real->real)
       ((real_of_num:num->real)((n:num) + 1))
      ((real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))
      ((real_mul:real->real->real) ((cos:real->real) (x:real))
      ((real_of_num:num->real)1)) =
      (real_mul:real->real->real)
      ((real_of_num:num->real)((n:num) + 1))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num))
      ((cos:real->real) (x:real))) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),5,4;
      (real_mul:real->real->real)
      ((real_mul:real->real->real)
       ((real_of_num:num->real)((n:num) + 1))
      ((real_pow:real->num->real) ((sin:real->real) (x:real))
      (((n:num) + 1) - 1)))
      ((real_mul:real->real->real) ((cos:real->real) (x:real))
      ((real_of_num:num->real)1)) =
      (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num))
      ((cos:real->real) (x:real))) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_ADD; ADD_SUB]),5,4,6;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DIFF_TAC),5,4,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !(x:real).
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_le:real->real->bool) (x:real)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2))
      ==> ((\(x:real).
                (real_neg:real->real) ((cos:real->real) (x:real))) diffl
           (sin:real->real) (x:real))
          (x:real) [8]
  proof
    let x be real;
    (real_le:real->real->bool) (x:real)
    ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> ((\(x:real). (real_neg:real->real) ((cos:real->real) (x:real))) diffl
         (sin:real->real) (x:real))
        (x:real) [9]
    proof
      assume (real_le:real->real->bool) (x:real)
             ((real_div:real->real->real) (pi:real)
             ((real_of_num:num->real)2)) [10];
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (x:real) [11];
      (real_neg:real->real)
      ((real_mul:real->real->real)
       ((real_neg:real->real) ((sin:real->real) (x:real)))
      ((real_of_num:num->real)1)) =
      (sin:real->real) (x:real) [12]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),11,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DIFF_TAC),11,10,12;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),9;
  (!(x:real).
       (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_le:real->real->bool) (x:real)
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)2))
       ==> ((\(x:real).
                 (real_pow:real->num->real) ((sin:real->real) (x:real))
                 ((n:num) + 1)) diffl
            (real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)1))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((sin:real->real) (x:real))
             (n:num))
            ((cos:real->real) (x:real))))
           (x:real)) /\
  (!(x:real).
       (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_le:real->real->bool) (x:real)
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)2))
       ==> ((\(x:real).
                 (real_neg:real->real) ((cos:real->real) (x:real))) diffl
            (sin:real->real) (x:real))
           (x:real)) [13] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,8;
  (!(x:real).
       (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_le:real->real->bool) (x:real)
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)2))
       ==> ((\(x:real).
                 (real_pow:real->num->real) ((sin:real->real) (x:real))
                 ((n:num) + 1)) diffl
            (real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)1))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((sin:real->real) (x:real))
             (n:num))
            ((cos:real->real) (x:real))))
           (x:real)) /\
  (!(x:real).
       (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_le:real->real->bool) (x:real)
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)2))
       ==> ((\(x:real).
                 (real_neg:real->real) ((cos:real->real) (x:real))) diffl
            (sin:real->real) (x:real))
           (x:real)) /\
  (T:bool) /\
  (T:bool) [14] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),13;
  (!(x:real).
       (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_le:real->real->bool) (x:real)
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)2))
       ==> ((\(x:real).
                 (real_pow:real->num->real) ((sin:real->real) (x:real))
                 ((n:num) + 1)) diffl
            (real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)1))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((sin:real->real) (x:real))
             (n:num))
            ((cos:real->real) (x:real))))
           (x:real)) /\
  (!(x:real).
       (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_le:real->real->bool) (x:real)
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)2))
       ==> ((\(x:real).
                 (real_neg:real->real) ((cos:real->real) (x:real))) diffl
            (sin:real->real) (x:real))
           (x:real)) /\
  (integrable:real#real->(real->real)->bool)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_mul:real->real->real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) ((sin:real->real) (x:real))
        (n:num))
       ((cos:real->real) (x:real))))
       ((real_neg:real->real) ((cos:real->real) (x:real)))) /\
  (integrable:real#real->(real->real)->bool)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_mul:real->real->real)
       ((real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 1))
       ((sin:real->real) (x:real))) [15]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV INTEGRABLE_CONV)),14;
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) /\
  (!(x:real).
       (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_le:real->real->bool) (x:real)
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)2))
       ==> ((\(x:real).
                 (real_pow:real->num->real) ((sin:real->real) (x:real))
                 ((n:num) + 1)) diffl
            (real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)1))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((sin:real->real) (x:real))
             (n:num))
            ((cos:real->real) (x:real))))
           (x:real)) /\
  (!(x:real).
       (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_le:real->real->bool) (x:real)
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)2))
       ==> ((\(x:real).
                 (real_neg:real->real) ((cos:real->real) (x:real))) diffl
            (sin:real->real) (x:real))
           (x:real)) /\
  (integrable:real#real->(real->real)->bool)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_mul:real->real->real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) ((sin:real->real) (x:real))
        (n:num))
       ((cos:real->real) (x:real))))
       ((real_neg:real->real) ((cos:real->real) (x:real)))) /\
  (integrable:real#real->(real->real)->bool)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_mul:real->real->real)
       ((real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 1))
       ((sin:real->real) (x:real))) [16]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_LT_IMP_LE; PI_POS; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH]),15;
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) /\
  (T:bool) [17] from SIMP_TAC [PI2_LE];
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) /\
  (integrable:real#real->(real->real)->bool)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_sub:real->real->real)
       ((real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2))
       ((real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num))) [18]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV INTEGRABLE_CONV)),17;
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)1))
       ((real_sub:real->real->real)
        ((real_pow:real->num->real) ((sin:real->real) (x:real))
        ((n:num) + 2))
       ((real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))) =
  (real_mul:real->real->real)
  ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
  ((real_of_num:num->real)1))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_sub:real->real->real)
       ((real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2))
       ((real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))) [19]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC INTEGRAL_CMUL),18;
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) /\
  (T:bool) /\
  (T:bool) [20] from SIMP_TAC [PI2_LE];
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) /\
  (integrable:real#real->(real->real)->bool)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2)) /\
  (integrable:real#real->(real->real)->bool)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)) [21]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV INTEGRABLE_CONV)),20;
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_sub:real->real->real)
       ((real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2))
       ((real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num))) =
  (real_sub:real->real->real)
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2)))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num))) [22]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC INTEGRAL_SUB),21;
  (real_mul:real->real->real)
  ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
  ((real_of_num:num->real)1))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_sub:real->real->real)
       ((real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2))
       ((real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))) =
  (real_mul:real->real->real)
  ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
  ((real_of_num:num->real)1))
  ((real_sub:real->real->real)
   ((integral:real#real->(real->real)->real)
    ((real_of_num:num->real)0,
     (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
   (\(x:real).
        (real_pow:real->num->real) ((sin:real->real) (x:real))
        ((n:num) + 2)))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))) [23]
    by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),22;
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)1))
       ((real_sub:real->real->real)
        ((real_pow:real->num->real) ((sin:real->real) (x:real))
        ((n:num) + 2))
       ((real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))) =
  (real_mul:real->real->real)
  ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
  ((real_of_num:num->real)1))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_sub:real->real->real)
       ((real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2))
       ((real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))) /\
  (real_mul:real->real->real)
  ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
  ((real_of_num:num->real)1))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_sub:real->real->real)
       ((real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2))
       ((real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))) =
  (real_mul:real->real->real)
  ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
  ((real_of_num:num->real)1))
  ((real_sub:real->real->real)
   ((integral:real#real->(real->real)->real)
    ((real_of_num:num->real)0,
     (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
   (\(x:real).
        (real_pow:real->num->real) ((sin:real->real) (x:real))
        ((n:num) + 2)))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))) [24]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),19,23;
  ?(y:real).
      (integral:real#real->(real->real)->real)
      ((real_of_num:num->real)0,
       (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
      (\(x:real).
           (real_mul:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1))
           ((real_sub:real->real->real)
            ((real_pow:real->num->real) ((sin:real->real) (x:real))
            ((n:num) + 2))
           ((real_pow:real->num->real) ((sin:real->real) (x:real))
           (n:num)))) =
      (y:real) /\
      (y:real) =
      (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))
      ((real_sub:real->real->real)
       ((integral:real#real->(real->real)->real)
        ((real_of_num:num->real)0,
         (real_div:real->real->real) (pi:real)
         ((real_of_num:num->real)2))
       (\(x:real).
            (real_pow:real->num->real) ((sin:real->real) (x:real))
            ((n:num) + 2)))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           (n:num)))) [25]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC
  (parse_term
     "(&n + &1) *\n    integral(&0,pi / &2) (\\x. sin x pow (n + 2) - sin x pow n)")),24;
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)1))
       ((real_sub:real->real->real)
        ((real_pow:real->num->real) ((sin:real->real) (x:real))
        ((n:num) + 2))
       ((real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))) =
  (real_mul:real->real->real)
  ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
  ((real_of_num:num->real)1))
  ((real_sub:real->real->real)
   ((integral:real#real->(real->real)->real)
    ((real_of_num:num->real)0,
     (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
   (\(x:real).
        (real_pow:real->num->real) ((sin:real->real) (x:real))
        ((n:num) + 2)))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))) [26]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC EQ_TRANS),25;
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_sub:real->real->real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2)))
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))) =
  (real_mul:real->real->real)
  ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
  ((real_of_num:num->real)1))
  ((real_sub:real->real->real)
   ((integral:real#real->(real->real)->real)
    ((real_of_num:num->real)0,
     (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
   (\(x:real).
        (real_pow:real->num->real) ((sin:real->real) (x:real))
        ((n:num) + 2)))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))) [27]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_SUB_LDISTRIB]),26;
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2)) =
  (real_neg:real->real)
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_sub:real->real->real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2)))
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))))
  ==> (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)2))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           ((n:num) + 2))) =
      (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           (n:num))) [28] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "integral(&0,pi / &2)\n        (\\x. (&n + &1) * sin x pow (n + 2) - (&n + &1) * sin x pow n) =\n    (&n + &1) * (integral(&0,pi / &2) (\\x. sin(x) pow (n + 2)) -\n                 integral(&0,pi / &2) (\\x. sin(x) pow n))")
  (fun th -> then_ (SUBST1_TAC th) REAL_ARITH_TAC)),27;
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2)) =
  (real_neg:real->real)
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_sub:real->real->real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2)))
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) ((sin:real->real) (x:real))
        (n:num))
       ((real_of_num:num->real)1)))))
  ==> (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)2))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           ((n:num) + 2))) =
      (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           (n:num))) [29]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MUL_RID]),28;
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2)) =
  (real_neg:real->real)
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_mul:real->real->real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))
       ((real_sub:real->real->real)
        ((real_pow:real->num->real) ((sin:real->real) (x:real)) 2)
       ((real_of_num:num->real)1))))
  ==> (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)2))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           ((n:num) + 2))) =
      (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           (n:num))) [30]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_SUB_LDISTRIB; GSYM REAL_MUL_ASSOC; GSYM REAL_POW_ADD]),29;
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2)) =
  (real_neg:real->real)
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_mul:real->real->real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) ((sin:real->real) (x:real))
        (n:num))
       ((cos:real->real) (x:real))))
       ((real_neg:real->real) ((cos:real->real) (x:real)))))
  ==> (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)2))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           ((n:num) + 2))) =
      (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           (n:num))) [31]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [C MATCH_MP (SPEC_ALL SIN_CIRCLE)
     (REAL_RING
        (parse_term
           "sin(x) pow 2 + cos(x) pow 2 = &1\n     ==> (n * sn * cos(x)) * --cos(x) = (n * sn) * (sin(x) pow 2 - &1)"))]),30;
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2)) =
  (real_sub:real->real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)1)
    ((n:num) + 1))
   ((real_neg:real->real) ((real_of_num:num->real)0)))
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)0)
   ((n:num) + 1))
  ((real_neg:real->real) ((real_of_num:num->real)1))))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_mul:real->real->real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) ((sin:real->real) (x:real))
        (n:num))
       ((cos:real->real) (x:real))))
       ((real_neg:real->real) ((cos:real->real) (x:real)))))
  ==> (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)2))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           ((n:num) + 2))) =
      (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           (n:num))) [32] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [GSYM ADD1;
  real_pow;
  REAL_MUL_LZERO;
  REAL_MUL_RZERO;
  REAL_NEG_0;
  REAL_SUB_LZERO]),31;
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_mul:real->real->real) ((sin:real->real) (x:real))
       ((real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 1))) =
  (real_sub:real->real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)1)
    ((n:num) + 1))
   ((real_neg:real->real) ((real_of_num:num->real)0)))
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)0)
   ((n:num) + 1))
  ((real_neg:real->real) ((real_of_num:num->real)1))))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_mul:real->real->real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) ((sin:real->real) (x:real))
        (n:num))
       ((cos:real->real) (x:real))))
       ((real_neg:real->real) ((cos:real->real) (x:real)))))
  ==> (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)2))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           ((n:num) + 2))) =
      (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           (n:num))) [33]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [GSYM (CONJUNCT2 real_pow); ARITH_RULE (parse_term "SUC(n + 1) = n + 2")]),32;
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_mul:real->real->real)
       ((real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 1))
       ((sin:real->real) (x:real))) =
  (real_sub:real->real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)1)
    ((n:num) + 1))
   ((real_neg:real->real) ((real_of_num:num->real)0)))
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)0)
   ((n:num) + 1))
  ((real_neg:real->real) ((real_of_num:num->real)1))))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_mul:real->real->real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) ((sin:real->real) (x:real))
        (n:num))
       ((cos:real->real) (x:real))))
       ((real_neg:real->real) ((cos:real->real) (x:real)))))
  ==> (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)2))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           ((n:num) + 2))) =
      (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           (n:num))) [34]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ARITH (parse_term "s pow k * s = s * s pow k")]),33;
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_mul:real->real->real)
       ((real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 1))
       ((sin:real->real) (x:real))) =
  (real_sub:real->real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real)
     ((sin:real->real)
     ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)))
    ((n:num) + 1))
   ((real_neg:real->real)
   ((cos:real->real)
   ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)))))
  ((real_mul:real->real->real)
   ((real_pow:real->num->real)
    ((sin:real->real) ((real_of_num:num->real)0))
   ((n:num) + 1))
  ((real_neg:real->real) ((cos:real->real) ((real_of_num:num->real)0)))))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_mul:real->real->real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) ((sin:real->real) (x:real))
        (n:num))
       ((cos:real->real) (x:real))))
       ((real_neg:real->real) ((cos:real->real) (x:real)))))
  ==> (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)2))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           ((n:num) + 2))) =
      (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           (n:num))) [35]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SIN_PI2; COS_PI2; SIN_0; COS_0]),34;
  ((real_le:real->real->bool) ((real_of_num:num->real)0)
   ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) /\
   (!(x:real).
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_le:real->real->bool) (x:real)
        ((real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
        ==> ((\(x:real).
                  (real_pow:real->num->real)
                  ((sin:real->real) (x:real))
                  ((n:num) + 1)) diffl
             (real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((real_of_num:num->real)1))
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) ((sin:real->real) (x:real))
              (n:num))
             ((cos:real->real) (x:real))))
            (x:real)) /\
   (!(x:real).
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_le:real->real->bool) (x:real)
        ((real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
        ==> ((\(x:real).
                  (real_neg:real->real) ((cos:real->real) (x:real))) diffl
             (sin:real->real) (x:real))
            (x:real)) /\
   (integrable:real#real->(real->real)->bool)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
   (\(x:real).
        (real_mul:real->real->real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_of_num:num->real)1))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((sin:real->real) (x:real))
         (n:num))
        ((cos:real->real) (x:real))))
        ((real_neg:real->real) ((cos:real->real) (x:real)))) /\
   (integrable:real#real->(real->real)->bool)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
   (\(x:real).
        (real_mul:real->real->real)
        ((real_pow:real->num->real) ((sin:real->real) (x:real))
        ((n:num) + 1))
        ((sin:real->real) (x:real)))
   ==> (integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
       (\(x:real).
            (real_mul:real->real->real)
            ((real_pow:real->num->real) ((sin:real->real) (x:real))
            ((n:num) + 1))
            ((sin:real->real) (x:real))) =
       (real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((sin:real->real)
          ((real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2)))
         ((n:num) + 1))
        ((real_neg:real->real)
        ((cos:real->real)
        ((real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2)))))
       ((real_mul:real->real->real)
        ((real_pow:real->num->real)
         ((sin:real->real) ((real_of_num:num->real)0))
        ((n:num) + 1))
       ((real_neg:real->real)
       ((cos:real->real) ((real_of_num:num->real)0)))))
       ((integral:real#real->(real->real)->real)
        ((real_of_num:num->real)0,
         (real_div:real->real->real) (pi:real)
         ((real_of_num:num->real)2))
       (\(x:real).
            (real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((real_of_num:num->real)1))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((sin:real->real) (x:real))
             (n:num))
            ((cos:real->real) (x:real))))
            ((real_neg:real->real) ((cos:real->real) (x:real))))))
  ==> (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)2))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           ((n:num) + 2))) =
      (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           (n:num))) [36] by MIZ3_HOL_BRANCHES [] 2 (ANTS_TAC),16,35;
  ((real_le:real->real->bool) ((real_of_num:num->real)0)
   ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) /\
   (!(x:real).
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_le:real->real->bool) (x:real)
        ((real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
        ==> ((\(x:real).
                  (real_pow:real->num->real)
                  ((sin:real->real) (x:real))
                  ((n:num) + 1)) diffl
             (\(x:real).
                  (real_mul:real->real->real)
                  ((real_add:real->real->real)
                   ((real_of_num:num->real)(n:num))
                  ((real_of_num:num->real)1))
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real)
                    ((sin:real->real) (x:real))
                   (n:num))
                  ((cos:real->real) (x:real))))
             (x:real))
            (x:real)) /\
   (!(x:real).
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_le:real->real->bool) (x:real)
        ((real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
        ==> ((\(x:real).
                  (real_neg:real->real) ((cos:real->real) (x:real))) diffl
             (\(x:real). (sin:real->real) (x:real)) (x:real))
            (x:real)) /\
   (integrable:real#real->(real->real)->bool)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
   (\(x:real).
        (real_mul:real->real->real)
        ((\(x:real).
              (real_mul:real->real->real)
              ((real_add:real->real->real)
               ((real_of_num:num->real)(n:num))
              ((real_of_num:num->real)1))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((sin:real->real) (x:real))
               (n:num))
              ((cos:real->real) (x:real))))
        (x:real))
        ((\(x:real). (real_neg:real->real) ((cos:real->real) (x:real)))
        (x:real))) /\
   (integrable:real#real->(real->real)->bool)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
   (\(x:real).
        (real_mul:real->real->real)
        ((\(x:real).
              (real_pow:real->num->real) ((sin:real->real) (x:real))
              ((n:num) + 1))
        (x:real))
        ((\(x:real). (sin:real->real) (x:real)) (x:real)))
   ==> (integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
       (\(x:real).
            (real_mul:real->real->real)
            ((\(x:real).
                  (real_pow:real->num->real)
                  ((sin:real->real) (x:real))
                  ((n:num) + 1))
            (x:real))
            ((\(x:real). (sin:real->real) (x:real)) (x:real))) =
       (real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real)
         ((\(x:real).
               (real_pow:real->num->real) ((sin:real->real) (x:real))
               ((n:num) + 1))
         ((real_div:real->real->real) (pi:real)
         ((real_of_num:num->real)2)))
        ((\(x:real). (real_neg:real->real) ((cos:real->real) (x:real)))
        ((real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))))
       ((real_mul:real->real->real)
        ((\(x:real).
              (real_pow:real->num->real) ((sin:real->real) (x:real))
              ((n:num) + 1))
        ((real_of_num:num->real)0))
       ((\(x:real). (real_neg:real->real) ((cos:real->real) (x:real)))
       ((real_of_num:num->real)0))))
       ((integral:real#real->(real->real)->real)
        ((real_of_num:num->real)0,
         (real_div:real->real->real) (pi:real)
         ((real_of_num:num->real)2))
       (\(x:real).
            (real_mul:real->real->real)
            ((\(x:real).
                  (real_mul:real->real->real)
                  ((real_add:real->real->real)
                   ((real_of_num:num->real)(n:num))
                  ((real_of_num:num->real)1))
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real)
                    ((sin:real->real) (x:real))
                   (n:num))
                  ((cos:real->real) (x:real))))
            (x:real))
            ((\(x:real).
                  (real_neg:real->real) ((cos:real->real) (x:real)))
            (x:real)))))
  ==> (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)2))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           ((n:num) + 2))) =
      (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           (n:num))) [37]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [])),36;
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (SPECL
     [parse_term "\\x. sin(x) pow (n + 1)";
     parse_term "\\x. --cos(x)";
     parse_term "\\x. (&n + &1) * sin(x) pow n * cos(x)";
     parse_term "\\x. sin(x)";
     parse_term "&0";
     parse_term "pi / &2"] INTEGRAL_BY_PARTS)),37;
|miz}));;

let WALLIS_PARTS' = Miz3_inline.prove
 (`!n. integral(&0,pi / &2) (\x. sin(x) pow (n + 2)) =
       (&n + &1) / (&n + &2) * integral(&0,pi / &2) (\x. sin(x) pow n)`,
  ("@binding:100/stirling.ml:352:4:WALLIS_PARTS':0", {miz|!(n:num).
    (integral:real#real->(real->real)->real)
    ((real_of_num:num->real)0,
     (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real))
         ((n:num) + 2)) =
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
     ((real_of_num:num->real)1))
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)2)))
    ((integral:real#real->(real->real)->real)
     ((real_of_num:num->real)0,
      (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num))) [1]
proof
  !(n:num).
      (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)2))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           ((n:num) + 2))) =
      (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           (n:num)))
      ==> (integral:real#real->(real->real)->real)
          ((real_of_num:num->real)0,
           (real_div:real->real->real) (pi:real)
           ((real_of_num:num->real)2))
          (\(x:real).
               (real_pow:real->num->real) ((sin:real->real) (x:real))
               ((n:num) + 2)) =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_of_num:num->real)2)))
          ((integral:real#real->(real->real)->real)
           ((real_of_num:num->real)0,
            (real_div:real->real->real) (pi:real)
            ((real_of_num:num->real)2))
          (\(x:real).
               (real_pow:real->num->real) ((sin:real->real) (x:real))
               (n:num))) [2] by CONV_TAC REAL_FIELD;
  (!(n:num).
       (real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)2))
       ((integral:real#real->(real->real)->real)
        ((real_of_num:num->real)0,
         (real_div:real->real->real) (pi:real)
         ((real_of_num:num->real)2))
       (\(x:real).
            (real_pow:real->num->real) ((sin:real->real) (x:real))
            ((n:num) + 2))) =
       (real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)1))
       ((integral:real#real->(real->real)->real)
        ((real_of_num:num->real)0,
         (real_div:real->real->real) (pi:real)
         ((real_of_num:num->real)2))
       (\(x:real).
            (real_pow:real->num->real) ((sin:real->real) (x:real))
            (n:num))))
  ==> (!(n:num).
           (integral:real#real->(real->real)->real)
           ((real_of_num:num->real)0,
            (real_div:real->real->real) (pi:real)
            ((real_of_num:num->real)2))
           (\(x:real).
                (real_pow:real->num->real) ((sin:real->real) (x:real))
                ((n:num) + 2)) =
           (real_mul:real->real->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)1))
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)2)))
           ((integral:real#real->(real->real)->real)
            ((real_of_num:num->real)0,
             (real_div:real->real->real) (pi:real)
             ((real_of_num:num->real)2))
           (\(x:real).
                (real_pow:real->num->real) ((sin:real->real) (x:real))
                (n:num)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_FORALL),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC WALLIS_PARTS),3;
|miz}));;

let WALLIS_0 = Miz3_inline.prove
 (`integral(&0,pi / &2) (\x. sin(x) pow 0) = pi / &2`,
  ("@binding:100/stirling.ml:358:4:WALLIS_0:0", {miz|(integral:real#real->(real->real)->real)
((real_of_num:num->real)0,
 (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
(\(x:real). (real_pow:real->num->real) ((sin:real->real) (x:real)) 0) =
(real_div:real->real->real) (pi:real) ((real_of_num:num->real)2) [1]
proof
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real). (real_of_num:num->real)1) =
  (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2) [2] by SIMP_TAC
  [INTEGRAL_CONST;
  REAL_LT_IMP_LE;
  PI_POS;
  REAL_LT_DIV;
  REAL_OF_NUM_LT;
  ARITH;
  REAL_MUL_LID;
  REAL_SUB_RZERO];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_pow; REAL_DIV_1; REAL_MUL_LID]),2;
|miz}));;

let WALLIS_1 = Miz3_inline.prove
 (`integral(&0,pi / &2) (\x. sin(x) pow 1) = &1`,
  ("@binding:100/stirling.ml:364:4:WALLIS_1:0", {miz|(integral:real#real->(real->real)->real)
((real_of_num:num->real)0,
 (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
(\(x:real). (real_pow:real->num->real) ((sin:real->real) (x:real)) 1) =
(real_of_num:num->real)1 [1]
proof
  !(x:real).
      (real_le:real->real->bool) (x:real)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2))
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
      ==> ((\(x:real).
                (real_neg:real->real) ((cos:real->real) (x:real))) diffl
           (sin:real->real) (x:real))
          (x:real) [2]
  proof
    let x be real;
    assume (real_le:real->real->bool) (x:real)
           ((real_div:real->real->real) (pi:real)
           ((real_of_num:num->real)2)) [3];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [4];
    (real_neg:real->real)
    ((real_mul:real->real->real)
     ((real_neg:real->real) ((sin:real->real) (x:real)))
    ((real_of_num:num->real)1)) =
    (sin:real->real) (x:real) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DIFF_TAC),4,3,5;
  !(x:real).
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_le:real->real->bool) (x:real)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2))
      ==> ((\(x:real).
                (real_neg:real->real) ((cos:real->real) (x:real))) diffl
           (sin:real->real) (x:real))
          (x:real) [6] by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) /\
  (!(x:real).
       (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_le:real->real->bool) (x:real)
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)2))
       ==> ((\(x:real).
                 (real_neg:real->real) ((cos:real->real) (x:real))) diffl
            (sin:real->real) (x:real))
           (x:real)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PI2_LE]),6;
  ((real_le:real->real->bool) ((real_of_num:num->real)0)
   ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) /\
   (!(x:real).
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_le:real->real->bool) (x:real)
        ((real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
        ==> ((\(x:real).
                  (real_neg:real->real) ((cos:real->real) (x:real))) diffl
             (sin:real->real) (x:real))
            (x:real))
   ==> (defint:real#real->(real->real)->real->bool)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
       (\(x:real). (sin:real->real) (x:real))
       ((real_of_num:num->real)1))
  ==> (defint:real#real->(real->real)->real->bool)
      ((real_of_num:num->real)0,
       (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
      (\(x:real). (sin:real->real) (x:real))
      ((real_of_num:num->real)1) [8]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN MATCH_MP_TAC),7;
  ((real_le:real->real->bool) ((real_of_num:num->real)0)
   ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) /\
   (!(x:real).
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_le:real->real->bool) (x:real)
        ((real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
        ==> ((\(x:real).
                  (real_neg:real->real) ((cos:real->real) (x:real))) diffl
             (sin:real->real) (x:real))
            (x:real))
   ==> (defint:real#real->(real->real)->real->bool)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
       (\(x:real). (sin:real->real) (x:real))
       ((real_sub:real->real->real)
        ((real_neg:real->real) ((real_of_num:num->real)0))
       ((real_neg:real->real) ((real_of_num:num->real)1))))
  ==> (defint:real#real->(real->real)->real->bool)
      ((real_of_num:num->real)0,
       (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
      (\(x:real). (sin:real->real) (x:real))
      ((real_of_num:num->real)1) [9]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),8;
  ((real_le:real->real->bool) ((real_of_num:num->real)0)
   ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) /\
   (!(x:real).
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_le:real->real->bool) (x:real)
        ((real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
        ==> ((\(x:real).
                  (real_neg:real->real) ((cos:real->real) (x:real))) diffl
             (\(x:real). (sin:real->real) (x:real)) (x:real))
            (x:real))
   ==> (defint:real#real->(real->real)->real->bool)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
       (\(x:real). (sin:real->real) (x:real))
       ((real_sub:real->real->real)
        ((\(x:real). (real_neg:real->real) ((cos:real->real) (x:real)))
        ((real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2)))
       ((\(x:real). (real_neg:real->real) ((cos:real->real) (x:real)))
       ((real_of_num:num->real)0))))
  ==> (defint:real#real->(real->real)->real->bool)
      ((real_of_num:num->real)0,
       (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
      (\(x:real). (sin:real->real) (x:real))
      ((real_of_num:num->real)1) [10]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COS_0; COS_PI2])),9;
  (defint:real#real->(real->real)->real->bool)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real). (sin:real->real) (x:real))
  ((real_of_num:num->real)1) [11] by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (SPECL
     [parse_term "\\x. --cos(x)";
     parse_term "\\x. sin x";
     parse_term "&0";
     parse_term "pi / &2"] FTC1)),10;
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) /\
  (defint:real#real->(real->real)->real->bool)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real). (real_pow:real->num->real) ((sin:real->real) (x:real)) 1)
  ((real_of_num:num->real)1) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PI2_LE; REAL_POW_1]),11;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC DEFINT_INTEGRAL),12;
|miz}));;

let WALLIS_EVEN = Miz3_inline.prove
 (`!n. integral(&0,pi / &2) (\x. sin(x) pow (2 * n)) =
         (&(FACT(2 * n)) / (&2 pow n * &(FACT n)) pow 2) * pi / &2`,
  ("@binding:100/stirling.ml:372:4:WALLIS_EVEN:0", {miz|!(n:num).
    (integral:real#real->(real->real)->real)
    ((real_of_num:num->real)0,
     (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real))
         (2 * (n:num))) =
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)((FACT:num->num) (n:num))))
    2))
    ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) [1]
proof
  (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2) =
  (real_mul:real->real->real) ((real_of_num:num->real)1)
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) [2]
    by REAL_ARITH_TAC;
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real). (real_pow:real->num->real) ((sin:real->real) (x:real)) 0) =
  (real_mul:real->real->real) ((real_of_num:num->real)1)
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WALLIS_0]),2;
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real). (real_pow:real->num->real) ((sin:real->real) (x:real)) 0) =
  (real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_pow:real->num->real)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) 0)
   ((real_of_num:num->real)1))
  2))
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),3;
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real)) (2 * 0)) =
  (real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_of_num:num->real)((FACT:num->num) (2 * 0)))
  ((real_pow:real->num->real)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) 0)
   ((real_of_num:num->real)((FACT:num->num) 0)))
  2))
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC NUM_REDUCE_CONV),4;
  !(n:num).
      (integral:real#real->(real->real)->real)
      ((real_of_num:num->real)0,
       (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           (2 * (n:num))) =
      (real_mul:real->real->real)
      ((real_div:real->real->real)
       ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
      ((real_pow:real->num->real)
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
       ((real_of_num:num->real)((FACT:num->num) (n:num))))
      2))
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2))
      ==> (integral:real#real->(real->real)->real)
          ((real_of_num:num->real)0,
           (real_div:real->real->real) (pi:real)
           ((real_of_num:num->real)2))
          (\(x:real).
               (real_pow:real->num->real) ((sin:real->real) (x:real))
               (2 * (SUC:num->num) (n:num))) =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   (2 * (SUC:num->num) (n:num))))
          ((real_pow:real->num->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            ((SUC:num->num) (n:num)))
           ((real_of_num:num->real)((FACT:num->num)
                                   ((SUC:num->num) (n:num)))))
          2))
          ((real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2)) [6]
  proof
    let n be num;
    assume (integral:real#real->(real->real)->real)
           ((real_of_num:num->real)0,
            (real_div:real->real->real) (pi:real)
            ((real_of_num:num->real)2))
           (\(x:real).
                (real_pow:real->num->real) ((sin:real->real) (x:real))
                (2 * (n:num))) =
           (real_mul:real->real->real)
           ((real_div:real->real->real)
            ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
           ((real_pow:real->num->real)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))
            ((real_of_num:num->real)((FACT:num->num) (n:num))))
           2))
           ((real_div:real->real->real) (pi:real)
           ((real_of_num:num->real)2)) [7];
    (real_mul:real->real->real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)(n:num)))
     ((real_of_num:num->real)1))
    ((real_inv:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)(n:num)))
    ((real_of_num:num->real)2))))
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num)))) =
    (real_mul:real->real->real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_of_num:num->real)(n:num)))
      ((real_of_num:num->real)1))
     ((real_of_num:num->real)1))
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)(n:num)))
     ((real_of_num:num->real)1))
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))))
    ((real_inv:real->real)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
     ((real_of_num:num->real)1)))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)1))))) [8]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_FIELD),7;
    (real_mul:real->real->real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)(n:num)))
     ((real_of_num:num->real)1))
    ((real_inv:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)(n:num)))
    ((real_of_num:num->real)2))))
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num)))) =
    (real_mul:real->real->real)
    ((real_of_num:num->real)((FACT:num->num)
                            ((SUC:num->num)
                            ((SUC:num->num) (2 * (n:num))))))
    ((real_inv:real->real)
    ((real_pow:real->num->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)((SUC:num->num) (n:num))))
    2)) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_SUC; REAL_POW_2; FACT; GSYM REAL_OF_NUM_MUL]),7,8;
    (real_mul:real->real->real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)(n:num)))
     ((real_of_num:num->real)1))
    ((real_inv:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)(n:num)))
    ((real_of_num:num->real)2))))
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num)))) =
    (real_mul:real->real->real)
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 2)))
    ((real_inv:real->real)
    ((real_pow:real->num->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)((SUC:num->num) (n:num))))
    2)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "2 * n + 2 = SUC(SUC(2 * n))")]),7,9;
    (real_mul:real->real->real)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_of_num:num->real)(n:num)))
      ((real_of_num:num->real)1))
     ((real_inv:real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)(n:num)))
     ((real_of_num:num->real)2))))
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))) =
    (real_mul:real->real->real)
    ((real_mul:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 2)))
    ((real_inv:real->real)
    ((real_pow:real->num->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)((SUC:num->num) (n:num))))
    2))) [11] by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),7,10;
    (real_mul:real->real->real)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_of_num:num->real)(n:num)))
      ((real_of_num:num->real)1))
     ((real_inv:real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)(n:num)))
     ((real_of_num:num->real)2))))
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num)))))
    ((real_inv:real->real)
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)((FACT:num->num) (n:num))))
    2)) =
    (real_mul:real->real->real)
    ((real_mul:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 2)))
    ((real_inv:real->real)
    ((real_pow:real->num->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)((SUC:num->num) (n:num))))
    2)))
    ((real_inv:real->real)
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)((FACT:num->num) (n:num))))
    2)) [12] by MIZ3_HOL_BRANCHES [""] 1 (AP_THM_TAC),7,11;
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)(n:num)))
     ((real_of_num:num->real)1))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)(n:num)))
    ((real_of_num:num->real)2)))
    ((real_div:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)((FACT:num->num) (n:num))))
    2)) =
    (real_div:real->real->real)
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 2)))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)((SUC:num->num) (n:num))))
     2)
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)((FACT:num->num) (n:num))))
    2)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_div; REAL_INV_MUL; REAL_MUL_ASSOC]),7,12;
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)(n:num)))
     ((real_of_num:num->real)1))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)(n:num)))
    ((real_of_num:num->real)2)))
    ((real_div:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)((FACT:num->num) (n:num))))
    2)) =
    (real_div:real->real->real)
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 2)))
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)((SUC:num->num) (n:num))))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)((FACT:num->num) (n:num)))))
    2) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [REAL_POW_MUL]),7,13;
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)(n:num)))
     ((real_of_num:num->real)1))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)(n:num)))
    ((real_of_num:num->real)2)))
    ((real_div:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)((FACT:num->num) (n:num))))
    2)) =
    (real_div:real->real->real)
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 2)))
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))
     ((real_mul:real->real->real)
      ((real_of_num:num->real)((SUC:num->num) (n:num)))
     ((real_of_num:num->real)((FACT:num->num) (n:num)))))
    2) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [REAL_ARITH (parse_term "(&2 * x) * y * z = (&2 * y) * (x * z)")]),7,14;
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_add:real->real->real)
      ((real_of_num:num->real)(2 * (n:num)))
     ((real_of_num:num->real)1))
    ((real_add:real->real->real) ((real_of_num:num->real)(2 * (n:num)))
    ((real_of_num:num->real)2)))
    ((real_div:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)((FACT:num->num) (n:num))))
    2)) =
    (real_div:real->real->real)
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 2)))
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2)
      ((SUC:num->num) (n:num)))
     ((real_of_num:num->real)((FACT:num->num) ((SUC:num->num) (n:num)))))
    2) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FACT; real_pow; GSYM REAL_OF_NUM_MUL]),7,15;
    (real_mul:real->real->real)
    ((real_mul:real->real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((real_of_num:num->real)(2 * (n:num)))
      ((real_of_num:num->real)1))
     ((real_add:real->real->real)
      ((real_of_num:num->real)(2 * (n:num)))
     ((real_of_num:num->real)2)))
    ((real_div:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)((FACT:num->num) (n:num))))
    2))) =
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 2)))
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2)
      ((SUC:num->num) (n:num)))
     ((real_of_num:num->real)((FACT:num->num) ((SUC:num->num) (n:num)))))
    2)) [17] by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),7,16;
    (real_mul:real->real->real)
    ((real_mul:real->real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((real_of_num:num->real)(2 * (n:num)))
      ((real_of_num:num->real)1))
     ((real_add:real->real->real)
      ((real_of_num:num->real)(2 * (n:num)))
     ((real_of_num:num->real)2)))
    ((real_div:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)((FACT:num->num) (n:num))))
    2)))
    ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) =
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 2)))
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2)
      ((SUC:num->num) (n:num)))
     ((real_of_num:num->real)((FACT:num->num) ((SUC:num->num) (n:num)))))
    2))
    ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_THM_TAC),7,17;
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_add:real->real->real)
      ((real_of_num:num->real)(2 * (n:num)))
     ((real_of_num:num->real)1))
    ((real_add:real->real->real) ((real_of_num:num->real)(2 * (n:num)))
    ((real_of_num:num->real)2)))
    ((real_mul:real->real->real)
     ((real_div:real->real->real)
      ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
     ((real_pow:real->num->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_of_num:num->real)((FACT:num->num) (n:num))))
     2))
    ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))) =
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 2)))
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2)
      ((SUC:num->num) (n:num)))
     ((real_of_num:num->real)((FACT:num->num) ((SUC:num->num) (n:num)))))
    2))
    ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_MUL_ASSOC]),7,18;
    (integral:real#real->(real->real)->real)
    ((real_of_num:num->real)0,
     (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real))
         (2 * (SUC:num->num) (n:num))) =
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_of_num:num->real)((FACT:num->num)
                             (2 * (SUC:num->num) (n:num))))
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2)
      ((SUC:num->num) (n:num)))
     ((real_of_num:num->real)((FACT:num->num) ((SUC:num->num) (n:num)))))
    2))
    ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) [20] by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [ARITH_RULE (parse_term "2 * SUC n = 2 * n + 2"); WALLIS_PARTS']),7,19;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),7,20;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),5,6;
|miz}));;

let WALLIS_ODD = Miz3_inline.prove
 (`!n. integral(&0,pi / &2) (\x. sin(x) pow (2 * n + 1)) =
         (&2 pow n * &(FACT n)) pow 2 / &(FACT(2 * n + 1))`,
  ("@binding:100/stirling.ml:391:4:WALLIS_ODD:0", {miz|!(n:num).
    (integral:real#real->(real->real)->real)
    ((real_of_num:num->real)0,
     (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real))
         (2 * (n:num) + 1)) =
    (real_div:real->real->real)
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)((FACT:num->num) (n:num))))
    2)
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))) [1]
proof
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real). (real_pow:real->num->real) ((sin:real->real) (x:real)) 1) =
  (real_of_num:num->real)1 [2] by REWRITE_TAC [WALLIS_1];
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real). (real_pow:real->num->real) ((sin:real->real) (x:real)) 1) =
  (real_div:real->real->real)
  ((real_pow:real->num->real)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) 0)
   ((real_of_num:num->real)1))
  2)
  ((real_of_num:num->real)1) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),2;
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real))
       (2 * 0 + 1)) =
  (real_div:real->real->real)
  ((real_pow:real->num->real)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) 0)
   ((real_of_num:num->real)((FACT:num->num) 0)))
  2)
  ((real_of_num:num->real)((FACT:num->num) (2 * 0 + 1))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC NUM_REDUCE_CONV),3;
  !(n:num).
      (integral:real#real->(real->real)->real)
      ((real_of_num:num->real)0,
       (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           (2 * (n:num) + 1)) =
      (real_div:real->real->real)
      ((real_pow:real->num->real)
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
       ((real_of_num:num->real)((FACT:num->num) (n:num))))
      2)
      ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1)))
      ==> (integral:real#real->(real->real)->real)
          ((real_of_num:num->real)0,
           (real_div:real->real->real) (pi:real)
           ((real_of_num:num->real)2))
          (\(x:real).
               (real_pow:real->num->real) ((sin:real->real) (x:real))
               (2 * (SUC:num->num) (n:num) + 1)) =
          (real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            ((SUC:num->num) (n:num)))
           ((real_of_num:num->real)((FACT:num->num)
                                   ((SUC:num->num) (n:num)))))
          2)
          ((real_of_num:num->real)((FACT:num->num)
                                  (2 * (SUC:num->num) (n:num) + 1))) [5]
  proof
    let n be num;
    assume (integral:real#real->(real->real)->real)
           ((real_of_num:num->real)0,
            (real_div:real->real->real) (pi:real)
            ((real_of_num:num->real)2))
           (\(x:real).
                (real_pow:real->num->real) ((sin:real->real) (x:real))
                (2 * (n:num) + 1)) =
           (real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))
            ((real_of_num:num->real)((FACT:num->num) (n:num))))
           2)
           ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))) [6];
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1)))
    ==> (real_mul:real->real->real)
        ((real_inv:real->real)
        ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
        ((real_mul:real->real->real)
         ((real_add:real->real->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_of_num:num->real)(n:num)))
          ((real_of_num:num->real)1))
         ((real_of_num:num->real)1))
        ((real_inv:real->real)
        ((real_add:real->real->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_of_num:num->real)(n:num)))
         ((real_of_num:num->real)1))
        ((real_of_num:num->real)2)))) =
        (real_mul:real->real->real)
        ((real_inv:real->real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real)
          ((real_add:real->real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_of_num:num->real)(n:num)))
           ((real_of_num:num->real)1))
          ((real_of_num:num->real)1))
         ((real_of_num:num->real)1))
        ((real_mul:real->real->real)
         ((real_add:real->real->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_of_num:num->real)(n:num)))
          ((real_of_num:num->real)1))
         ((real_of_num:num->real)1))
        ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))))
        ((real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_of_num:num->real)1)))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1)))) [7]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_FIELD),6;
    0 < (FACT:num->num) (2 * (n:num) + 1)
    ==> (real_mul:real->real->real)
        ((real_inv:real->real)
        ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
        ((real_mul:real->real->real)
         ((real_add:real->real->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_of_num:num->real)(n:num)))
          ((real_of_num:num->real)1))
         ((real_of_num:num->real)1))
        ((real_inv:real->real)
        ((real_add:real->real->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_of_num:num->real)(n:num)))
         ((real_of_num:num->real)1))
        ((real_of_num:num->real)2)))) =
        (real_mul:real->real->real)
        ((real_inv:real->real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real)
          ((real_add:real->real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_of_num:num->real)(n:num)))
           ((real_of_num:num->real)1))
          ((real_of_num:num->real)1))
         ((real_of_num:num->real)1))
        ((real_mul:real->real->real)
         ((real_add:real->real->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_of_num:num->real)(n:num)))
          ((real_of_num:num->real)1))
         ((real_of_num:num->real)1))
        ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))))
        ((real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_of_num:num->real)1)))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1)))) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_LT]),6,7;
    (real_mul:real->real->real)
    ((real_inv:real->real)
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_of_num:num->real)(n:num)))
      ((real_of_num:num->real)1))
     ((real_of_num:num->real)1))
    ((real_inv:real->real)
    ((real_add:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)(n:num)))
     ((real_of_num:num->real)1))
    ((real_of_num:num->real)2)))) =
    (real_mul:real->real->real)
    ((real_inv:real->real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_add:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_of_num:num->real)(n:num)))
       ((real_of_num:num->real)1))
      ((real_of_num:num->real)1))
     ((real_of_num:num->real)1))
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_of_num:num->real)(n:num)))
      ((real_of_num:num->real)1))
     ((real_of_num:num->real)1))
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))))
    ((real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
     ((real_of_num:num->real)1)))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)1)))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "2 * n + 1") FACT_LT)),6,8;
    (real_mul:real->real->real)
    ((real_inv:real->real)
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_of_num:num->real)(2 * (n:num) + 1))
     ((real_of_num:num->real)1))
    ((real_inv:real->real)
    ((real_add:real->real->real)
     ((real_of_num:num->real)(2 * (n:num) + 1))
    ((real_of_num:num->real)2)))) =
    (real_mul:real->real->real)
    ((real_inv:real->real)
    ((real_of_num:num->real)((FACT:num->num)
                            ((SUC:num->num)
                            ((SUC:num->num) (2 * (n:num) + 1))))))
    ((real_pow:real->num->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)((SUC:num->num) (n:num))))
    2) [10] by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [GSYM REAL_OF_NUM_SUC;
  REAL_POW_2;
  FACT;
  GSYM REAL_OF_NUM_ADD;
  GSYM REAL_OF_NUM_MUL]),6,9;
    (real_mul:real->real->real)
    ((real_inv:real->real)
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_of_num:num->real)(2 * (n:num) + 1))
     ((real_of_num:num->real)1))
    ((real_inv:real->real)
    ((real_add:real->real->real)
     ((real_of_num:num->real)(2 * (n:num) + 1))
    ((real_of_num:num->real)2)))) =
    (real_mul:real->real->real)
    ((real_inv:real->real)
    ((real_of_num:num->real)((FACT:num->num) ((2 * (n:num) + 1) + 2))))
    ((real_pow:real->num->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)((SUC:num->num) (n:num))))
    2) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "n + 2 = SUC(SUC n)")]),6,10;
    (real_mul:real->real->real)
    ((real_inv:real->real)
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_of_num:num->real)(2 * (n:num) + 1))
     ((real_of_num:num->real)1))
    ((real_inv:real->real)
    ((real_add:real->real->real)
     ((real_of_num:num->real)(2 * (n:num) + 1))
    ((real_of_num:num->real)2)))) =
    (real_mul:real->real->real)
    ((real_pow:real->num->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)((SUC:num->num) (n:num))))
    2)
    ((real_inv:real->real)
    ((real_of_num:num->real)((FACT:num->num) ((2 * (n:num) + 1) + 2)))) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM]),6,11;
    (real_mul:real->real->real)
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)((FACT:num->num) (n:num))))
    2)
    ((real_mul:real->real->real)
     ((real_inv:real->real)
     ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_of_num:num->real)(2 * (n:num) + 1))
     ((real_of_num:num->real)1))
    ((real_inv:real->real)
    ((real_add:real->real->real)
     ((real_of_num:num->real)(2 * (n:num) + 1))
    ((real_of_num:num->real)2))))) =
    (real_mul:real->real->real)
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)((FACT:num->num) (n:num))))
    2)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)((SUC:num->num) (n:num))))
     2)
    ((real_inv:real->real)
    ((real_of_num:num->real)((FACT:num->num) ((2 * (n:num) + 1) + 2))))) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),6,12;
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_pow:real->num->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_of_num:num->real)((FACT:num->num) (n:num))))
     2)
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
    ((real_div:real->real->real)
     ((real_add:real->real->real)
      ((real_of_num:num->real)(2 * (n:num) + 1))
     ((real_of_num:num->real)1))
    ((real_add:real->real->real)
     ((real_of_num:num->real)(2 * (n:num) + 1))
    ((real_of_num:num->real)2))) =
    (real_div:real->real->real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_of_num:num->real)((FACT:num->num) (n:num))))
     2)
    ((real_pow:real->num->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)((SUC:num->num) (n:num))))
    2))
    ((real_of_num:num->real)((FACT:num->num) ((2 * (n:num) + 1) + 2))) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC]),6,13;
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_pow:real->num->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_of_num:num->real)((FACT:num->num) (n:num))))
     2)
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
    ((real_div:real->real->real)
     ((real_add:real->real->real)
      ((real_of_num:num->real)(2 * (n:num) + 1))
     ((real_of_num:num->real)1))
    ((real_add:real->real->real)
     ((real_of_num:num->real)(2 * (n:num) + 1))
    ((real_of_num:num->real)2))) =
    (real_div:real->real->real)
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_of_num:num->real)((FACT:num->num) (n:num))))
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)((SUC:num->num) (n:num)))))
    2)
    ((real_of_num:num->real)((FACT:num->num) ((2 * (n:num) + 1) + 2))) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [REAL_POW_MUL]),6,14;
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_pow:real->num->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_of_num:num->real)((FACT:num->num) (n:num))))
     2)
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
    ((real_div:real->real->real)
     ((real_add:real->real->real)
      ((real_of_num:num->real)(2 * (n:num) + 1))
     ((real_of_num:num->real)1))
    ((real_add:real->real->real)
     ((real_of_num:num->real)(2 * (n:num) + 1))
    ((real_of_num:num->real)2))) =
    (real_div:real->real->real)
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))
     ((real_mul:real->real->real)
      ((real_of_num:num->real)((SUC:num->num) (n:num)))
     ((real_of_num:num->real)((FACT:num->num) (n:num)))))
    2)
    ((real_of_num:num->real)((FACT:num->num) ((2 * (n:num) + 1) + 2))) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [REAL_ARITH (parse_term "(&2 * x) * y * z = (x * z) * (&2 * y)")]),6,15;
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_pow:real->num->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_of_num:num->real)((FACT:num->num) (n:num))))
     2)
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
    ((real_div:real->real->real)
     ((real_add:real->real->real)
      ((real_of_num:num->real)(2 * (n:num) + 1))
     ((real_of_num:num->real)1))
    ((real_add:real->real->real)
     ((real_of_num:num->real)(2 * (n:num) + 1))
    ((real_of_num:num->real)2))) =
    (real_div:real->real->real)
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2)
      ((SUC:num->num) (n:num)))
     ((real_of_num:num->real)((FACT:num->num) ((SUC:num->num) (n:num)))))
    2)
    ((real_of_num:num->real)((FACT:num->num) ((2 * (n:num) + 1) + 2))) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FACT; real_pow; GSYM REAL_OF_NUM_MUL]),6,16;
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_add:real->real->real)
      ((real_of_num:num->real)(2 * (n:num) + 1))
     ((real_of_num:num->real)1))
    ((real_add:real->real->real)
     ((real_of_num:num->real)(2 * (n:num) + 1))
    ((real_of_num:num->real)2)))
    ((real_div:real->real->real)
     ((real_pow:real->num->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_of_num:num->real)((FACT:num->num) (n:num))))
     2)
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1)))) =
    (real_div:real->real->real)
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2)
      ((SUC:num->num) (n:num)))
     ((real_of_num:num->real)((FACT:num->num) ((SUC:num->num) (n:num)))))
    2)
    ((real_of_num:num->real)((FACT:num->num) ((2 * (n:num) + 1) + 2))) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM]),6,17;
    (integral:real#real->(real->real)->real)
    ((real_of_num:num->real)0,
     (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real))
         (2 * (SUC:num->num) (n:num) + 1)) =
    (real_div:real->real->real)
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2)
      ((SUC:num->num) (n:num)))
     ((real_of_num:num->real)((FACT:num->num) ((SUC:num->num) (n:num)))))
    2)
    ((real_of_num:num->real)((FACT:num->num)
                            (2 * (SUC:num->num) (n:num) + 1))) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [ARITH_RULE (parse_term "2 * SUC n + 1 = (2 * n + 1) + 2"); WALLIS_PARTS']),6,18;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),6,19;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),4,5;
|miz}));;

let WALLIS_QUOTIENT = Miz3_inline.prove
 (`!n. integral(&0,pi / &2) (\x. sin(x) pow (2 * n)) /
       integral(&0,pi / &2) (\x. sin(x) pow (2 * n + 1)) =
        (&(FACT(2 * n)) * &(FACT(2 * n + 1))) / (&2 pow n * &(FACT n)) pow 4 *
        pi / &2`,
  ("@binding:100/stirling.ml:412:4:WALLIS_QUOTIENT:0", {miz|!(n:num).
    (real_div:real->real->real)
    ((integral:real#real->(real->real)->real)
     ((real_of_num:num->real)0,
      (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real))
         (2 * (n:num))))
    ((integral:real#real->(real->real)->real)
     ((real_of_num:num->real)0,
      (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real))
         (2 * (n:num) + 1))) =
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_mul:real->real->real)
      ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
     ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)((FACT:num->num) (n:num))))
    4))
    ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) [1]
proof
  let n be num;
  (real_mul:real->real->real)
  ((real_mul:real->real->real)
   ((real_mul:real->real->real)
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
   ((real_pow:real->num->real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real) ((real_of_num:num->real)2))
     (n:num))
    ((real_inv:real->real)
    ((real_of_num:num->real)((FACT:num->num) (n:num)))))
   2))
  ((real_mul:real->real->real) (pi:real)
  ((real_inv:real->real) ((real_of_num:num->real)2))))
  ((real_mul:real->real->real)
   ((real_pow:real->num->real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real) ((real_of_num:num->real)2))
     (n:num))
    ((real_inv:real->real)
    ((real_of_num:num->real)((FACT:num->num) (n:num)))))
   2)
  ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1)))) =
  (real_mul:real->real->real)
  ((real_mul:real->real->real)
   ((real_mul:real->real->real)
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
   ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
  ((real_pow:real->num->real)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real)
     ((real_inv:real->real) ((real_of_num:num->real)2))
    (n:num))
   ((real_inv:real->real)
   ((real_of_num:num->real)((FACT:num->num) (n:num)))))
  4))
  ((real_mul:real->real->real) (pi:real)
  ((real_inv:real->real) ((real_of_num:num->real)2))) [2]
    by REAL_ARITH_TAC;
  (real_div:real->real->real)
  ((real_mul:real->real->real)
   ((real_div:real->real->real)
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
   ((real_pow:real->num->real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_of_num:num->real)((FACT:num->num) (n:num))))
   2))
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)))
  ((real_div:real->real->real)
   ((real_pow:real->num->real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_of_num:num->real)((FACT:num->num) (n:num))))
   2)
  ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1)))) =
  (real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_mul:real->real->real)
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
   ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
  ((real_pow:real->num->real)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
   ((real_of_num:num->real)((FACT:num->num) (n:num))))
  4))
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_div; REAL_INV_MUL; GSYM REAL_POW_INV; REAL_INV_INV]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WALLIS_EVEN; WALLIS_ODD]),3;
|miz}));;

let WALLIS_QUOTIENT' = Miz3_inline.prove
 (`!n. integral(&0,pi / &2) (\x. sin(x) pow (2 * n)) /
       integral(&0,pi / &2) (\x. sin(x) pow (2 * n + 1)) * &2 / pi =
         (&(FACT(2 * n)) * &(FACT(2 * n + 1))) / (&2 pow n * &(FACT n)) pow 4`,
  ("@binding:100/stirling.ml:421:4:WALLIS_QUOTIENT':0", {miz|!(n:num).
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((integral:real#real->(real->real)->real)
      ((real_of_num:num->real)0,
       (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
     (\(x:real).
          (real_pow:real->num->real) ((sin:real->real) (x:real))
          (2 * (n:num))))
    ((integral:real#real->(real->real)->real)
     ((real_of_num:num->real)0,
      (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real))
         (2 * (n:num) + 1))))
    ((real_div:real->real->real) ((real_of_num:num->real)2) (pi:real)) =
    (real_div:real->real->real)
    ((real_mul:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
    ((real_pow:real->num->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)((FACT:num->num) (n:num))))
    4) [1]
proof
  let n be num;
  ~((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2) =
    (real_of_num:num->real)0)
  ==> ~((real_div:real->real->real) ((real_of_num:num->real)2)
        (pi:real) =
        (real_of_num:num->real)0) [2] by CONV_TAC REAL_FIELD;
  ~((real_div:real->real->real) ((real_of_num:num->real)2) (pi:real) =
    (real_of_num:num->real)0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC PI2_NZ),2;
  (real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_div:real->real->real)
    ((real_mul:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
   ((real_pow:real->num->real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_of_num:num->real)((FACT:num->num) (n:num))))
   4))
  ((real_div:real->real->real) ((real_of_num:num->real)2) (pi:real)))
  ((real_div:real->real->real) ((real_of_num:num->real)2) (pi:real)) =
  (real_div:real->real->real)
  ((real_mul:real->real->real)
   ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
  ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
  ((real_pow:real->num->real)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
   ((real_of_num:num->real)((FACT:num->num) (n:num))))
  4) [4] by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_DIV_RMUL),3;
  (real_mul:real->real->real)
  ((real_mul:real->real->real)
   ((real_div:real->real->real)
    ((real_mul:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
   ((real_pow:real->num->real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_of_num:num->real)((FACT:num->num) (n:num))))
   4))
  ((real_inv:real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)2) (pi:real))))
  ((real_div:real->real->real) ((real_of_num:num->real)2) (pi:real)) =
  (real_div:real->real->real)
  ((real_mul:real->real->real)
   ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
  ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
  ((real_pow:real->num->real)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
   ((real_of_num:num->real)((FACT:num->num) (n:num))))
  4) [5] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM real_div]),4;
  (real_mul:real->real->real)
  ((real_mul:real->real->real)
   ((real_div:real->real->real)
    ((real_mul:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
    ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
   ((real_pow:real->num->real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_of_num:num->real)((FACT:num->num) (n:num))))
   4))
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)))
  ((real_div:real->real->real) ((real_of_num:num->real)2) (pi:real)) =
  (real_div:real->real->real)
  ((real_mul:real->real->real)
   ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
  ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
  ((real_pow:real->num->real)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
   ((real_of_num:num->real)((FACT:num->num) (n:num))))
  4) [6]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) ((o) LAND_CONV LAND_CONV) RAND_CONV) [GSYM REAL_INV_DIV]),5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WALLIS_QUOTIENT]),6;
|miz}));;

let WALLIS_MONO = Miz3_inline.prove
 (`!m n. m <= n
         ==> integral(&0,pi / &2) (\x. sin(x) pow n)
                <= integral(&0,pi / &2) (\x. sin(x) pow m)`,
  ("@binding:100/stirling.ml:430:4:WALLIS_MONO:0", {miz|!(m:num) (n:num).
    (m:num) <= (n:num)
    ==> (real_le:real->real->bool)
        ((integral:real#real->(real->real)->real)
         ((real_of_num:num->real)0,
          (real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2))
        (\(x:real).
             (real_pow:real->num->real) ((sin:real->real) (x:real))
             (n:num)))
        ((integral:real#real->(real->real)->real)
         ((real_of_num:num->real)0,
          (real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2))
        (\(x:real).
             (real_pow:real->num->real) ((sin:real->real) (x:real))
             (m:num))) [1]
proof
  !(d:num) (n:num) (m:num).
      (n:num) = (m:num) + (d:num)
      ==> (real_le:real->real->bool)
          ((integral:real#real->(real->real)->real)
           ((real_of_num:num->real)0,
            (real_div:real->real->real) (pi:real)
            ((real_of_num:num->real)2))
          (\(x:real).
               (real_pow:real->num->real) ((sin:real->real) (x:real))
               (n:num)))
          ((integral:real#real->(real->real)->real)
           ((real_of_num:num->real)0,
            (real_div:real->real->real) (pi:real)
            ((real_of_num:num->real)2))
          (\(x:real).
               (real_pow:real->num->real) ((sin:real->real) (x:real))
               (m:num))) [2]
  proof
    let d n m be num;
    assume (n:num) = (m:num) + (d:num) [3];
    !(x:real).
        (real_le:real->real->bool) (x:real)
        ((real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (real_le:real->real->bool)
            ((real_pow:real->num->real) ((sin:real->real) (x:real))
            ((m:num) + (d:num)))
            ((real_pow:real->num->real) ((sin:real->real) (x:real))
            (m:num)) [4]
    proof
      let x be real;
      assume (real_le:real->real->bool) (x:real)
             ((real_div:real->real->real) (pi:real)
             ((real_of_num:num->real)2)) [5];
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (x:real) [6];
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((sin:real->real) (x:real)) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (then_
  (then_
     (then_
        (thenl_
           (then_ (MP_TAC (SPEC (parse_term "x:real") SIN_POS_PI_LE))
              ANTS_TAC) [ALL_TAC; REAL_ARITH_TAC])
        (REPEAT (POP_ASSUM MP_TAC))) (MP_TAC PI2_LT)) REAL_ARITH_TAC),3,6,5;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_pow:real->num->real) ((sin:real->real) (x:real)) (m:num)) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LE),3,6,5,7;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((sin:real->real) (x:real)) /\
      (real_le:real->real->bool) ((sin:real->real) (x:real))
      ((real_of_num:num->real)1) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SIN_BOUNDS]),3,6,5,7;
      (real_le:real->real->bool)
      ((real_pow:real->num->real) ((sin:real->real) (x:real)) (d:num))
      ((real_of_num:num->real)1) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_1_LE),3,6,5,9;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_pow:real->num->real) ((sin:real->real) (x:real)) (m:num)) /\
      (real_le:real->real->bool)
      ((real_pow:real->num->real) ((sin:real->real) (x:real)) (d:num))
      ((real_of_num:num->real)1) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,6,5,8,10;
      (real_le:real->real->bool)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((sin:real->real) (x:real)) (m:num))
      ((real_pow:real->num->real) ((sin:real->real) (x:real)) (d:num)))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((sin:real->real) (x:real)) (m:num))
      ((real_of_num:num->real)1)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),3,6,5,11;
      (real_le:real->real->bool)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((sin:real->real) (x:real)) (m:num))
      ((real_pow:real->num->real) ((sin:real->real) (x:real)) (d:num)))
      ((real_pow:real->num->real) ((sin:real->real) (x:real)) (m:num)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID]),3,6,5,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_POW_ADD]),3,6,5,13;
    !(x:real).
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_le:real->real->bool) (x:real)
        ((real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
        ==> (real_le:real->real->bool)
            ((real_pow:real->num->real) ((sin:real->real) (x:real))
            ((m:num) + (d:num)))
            ((real_pow:real->num->real) ((sin:real->real) (x:real))
            (m:num)) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),3,4;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) /\
    (T:bool) /\
    (T:bool) /\
    (!(x:real).
         (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_le:real->real->bool) (x:real)
         ((real_div:real->real->real) (pi:real)
         ((real_of_num:num->real)2))
         ==> (real_le:real->real->bool)
             ((\(x:real).
                   (real_pow:real->num->real)
                   ((sin:real->real) (x:real))
                   ((m:num) + (d:num)))
             (x:real))
             ((\(x:real).
                   (real_pow:real->num->real)
                   ((sin:real->real) (x:real))
                   (m:num))
             (x:real))) [15]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [PI2_LE])),3,14;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) /\
    (integrable:real#real->(real->real)->bool)
    ((real_of_num:num->real)0,
     (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real))
         ((m:num) + (d:num))) /\
    (integrable:real#real->(real->real)->bool)
    ((real_of_num:num->real)0,
     (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real)) (m:num)) /\
    (!(x:real).
         (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_le:real->real->bool) (x:real)
         ((real_div:real->real->real) (pi:real)
         ((real_of_num:num->real)2))
         ==> (real_le:real->real->bool)
             ((\(x:real).
                   (real_pow:real->num->real)
                   ((sin:real->real) (x:real))
                   ((m:num) + (d:num)))
             (x:real))
             ((\(x:real).
                   (real_pow:real->num->real)
                   ((sin:real->real) (x:real))
                   (m:num))
             (x:real))) [16]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (ONCE_DEPTH_CONV INTEGRABLE_CONV))),3,15;
    (real_le:real->real->bool)
    ((integral:real#real->(real->real)->real)
     ((real_of_num:num->real)0,
      (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real))
         ((m:num) + (d:num))))
    ((integral:real#real->(real->real)->real)
     ((real_of_num:num->real)0,
      (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real)) (m:num))) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INTEGRAL_LE),3,16;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,17;
  !(m:num) (n:num).
      (?(d:num). (n:num) = (m:num) + (d:num))
      ==> (real_le:real->real->bool)
          ((integral:real#real->(real->real)->real)
           ((real_of_num:num->real)0,
            (real_div:real->real->real) (pi:real)
            ((real_of_num:num->real)2))
          (\(x:real).
               (real_pow:real->num->real) ((sin:real->real) (x:real))
               (n:num)))
          ((integral:real#real->(real->real)->real)
           ((real_of_num:num->real)0,
            (real_div:real->real->real) (pi:real)
            ((real_of_num:num->real)2))
          (\(x:real).
               (real_pow:real->num->real) ((sin:real->real) (x:real))
               (m:num))) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_EXISTS]),18;
|miz}));;

let WALLIS_LT = Miz3_inline.prove
 (`!n. &0 < integral(&0,pi / &2) (\x. sin(x) pow n)`,
  ("@binding:100/stirling.ml:446:4:WALLIS_LT:0", {miz|!(n:num).
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((integral:real#real->(real->real)->real)
     ((real_of_num:num->real)0,
      (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num))) [1]
proof
  !(n:num).
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           (n:num)))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((integral:real#real->(real->real)->real)
           ((real_of_num:num->real)0,
            (real_div:real->real->real) (pi:real)
            ((real_of_num:num->real)2))
          (\(x:real).
               (real_pow:real->num->real) ((sin:real->real) (x:real))
               ((n:num) + 2))) [2]
  proof
    let n be num;
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((integral:real#real->(real->real)->real)
            ((real_of_num:num->real)0,
             (real_div:real->real->real) (pi:real)
             ((real_of_num:num->real)2))
           (\(x:real).
                (real_pow:real->num->real) ((sin:real->real) (x:real))
                (n:num))) [3];
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)1)) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)2)) [4]
      by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),3;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_div:real->real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
     ((real_of_num:num->real)1))
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)2))) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LT_DIV),3,4;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_div:real->real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
     ((real_of_num:num->real)1))
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)2))) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((integral:real#real->(real->real)->real)
     ((real_of_num:num->real)0,
      (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num))) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,5;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))
     ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
     ((real_of_num:num->real)2)))
    ((integral:real#real->(real->real)->real)
     ((real_of_num:num->real)0,
      (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LT_MUL),3,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [WALLIS_PARTS']),3,7;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real). (real_pow:real->num->real) ((sin:real->real) (x:real)) 0)) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real). (real_pow:real->num->real) ((sin:real->real) (x:real)) 1)) /\
  (!(n:num).
       (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((integral:real#real->(real->real)->real)
        ((real_of_num:num->real)0,
         (real_div:real->real->real) (pi:real)
         ((real_of_num:num->real)2))
       (\(x:real).
            (real_pow:real->num->real) ((sin:real->real) (x:real))
            (n:num)))
       ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((integral:real#real->(real->real)->real)
            ((real_of_num:num->real)0,
             (real_div:real->real->real) (pi:real)
             ((real_of_num:num->real)2))
           (\(x:real).
                (real_pow:real->num->real) ((sin:real->real) (x:real))
                ((n:num) + 2)))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WALLIS_0; WALLIS_1; PI2_LT; REAL_OF_NUM_LT; ARITH]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC ODDEVEN_INDUCT),8;
|miz}));;

let WALLIS_NZ = Miz3_inline.prove
 (`!n. ~(integral(&0,pi / &2) (\x. sin(x) pow n) = &0)`,
  ("@binding:100/stirling.ml:454:4:WALLIS_NZ:0", {miz|!(n:num).
    ~((integral:real#real->(real->real)->real)
      ((real_of_num:num->real)0,
       (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           (n:num)) =
      (real_of_num:num->real)0) [1]
proof
  !(n:num).
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           (n:num)))
      ==> ~((integral:real#real->(real->real)->real)
            ((real_of_num:num->real)0,
             (real_div:real->real->real) (pi:real)
             ((real_of_num:num->real)2))
            (\(x:real).
                 (real_pow:real->num->real) ((sin:real->real) (x:real))
                 (n:num)) =
            (real_of_num:num->real)0) [2] by REAL_ARITH_TAC;
  (!(n:num).
       (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((integral:real#real->(real->real)->real)
        ((real_of_num:num->real)0,
         (real_div:real->real->real) (pi:real)
         ((real_of_num:num->real)2))
       (\(x:real).
            (real_pow:real->num->real) ((sin:real->real) (x:real))
            (n:num))))
  ==> (!(n:num).
           ~((integral:real#real->(real->real)->real)
             ((real_of_num:num->real)0,
              (real_div:real->real->real) (pi:real)
              ((real_of_num:num->real)2))
             (\(x:real).
                  (real_pow:real->num->real)
                  ((sin:real->real) (x:real))
                  (n:num)) =
             (real_of_num:num->real)0)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_FORALL),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC WALLIS_LT),3;
|miz}));;

let WALLIS_BOUNDS = Miz3_inline.prove
 (`!n. integral(&0,pi / &2) (\x. sin(x) pow (n + 1))
        <= integral(&0,pi / &2) (\x. sin(x) pow n) /\
       integral(&0,pi / &2) (\x. sin(x) pow n) <=
        (&n + &2) / (&n + &1) * integral(&0,pi / &2) (\x. sin(x) pow (n + 1))`,
  ("@binding:100/stirling.ml:458:4:WALLIS_BOUNDS:0", {miz|!(n:num).
    (real_le:real->real->bool)
    ((integral:real#real->(real->real)->real)
     ((real_of_num:num->real)0,
      (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real))
         ((n:num) + 1)))
    ((integral:real#real->(real->real)->real)
     ((real_of_num:num->real)0,
      (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num))) /\
    (real_le:real->real->bool)
    ((integral:real#real->(real->real)->real)
     ((real_of_num:num->real)0,
      (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))
    ((real_mul:real->real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)2))
     ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
     ((real_of_num:num->real)1)))
    ((integral:real#real->(real->real)->real)
     ((real_of_num:num->real)0,
      (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real))
         ((n:num) + 1)))) [1]
proof
  let n be num;
  (integral:real#real->(real->real)->real)
  ((real_of_num:num->real)0,
   (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)) =
  (real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_of_num:num->real)2))
  ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
  ((real_of_num:num->real)1)))
  ((real_mul:real->real->real)
   ((real_div:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)1))
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_of_num:num->real)2)))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))) [2]
    by CONV_TAC REAL_FIELD;
  (real_le:real->real->bool)
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))
  ((real_mul:real->real->real)
   ((real_div:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)2))
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_of_num:num->real)1)))
  ((real_mul:real->real->real)
   ((real_div:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)1))
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_of_num:num->real)2)))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_EQ_IMP_LE),2;
  (real_le:real->real->bool)
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))
  ((real_mul:real->real->real)
   ((real_div:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)2))
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_of_num:num->real)1)))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2)))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WALLIS_PARTS']),3;
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
  ((real_of_num:num->real)2)) /\
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
  ((real_of_num:num->real)1)) [5] from REAL_ARITH_TAC;
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_of_num:num->real)2))
  ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
  ((real_of_num:num->real)1))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_LE_DIV),5;
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_of_num:num->real)2))
  ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
  ((real_of_num:num->real)1))) /\
  (real_le:real->real->bool)
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2)))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 1))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [WALLIS_MONO; ARITH_RULE (parse_term "n + 1 <= n + 2")]),6;
  (real_le:real->real->bool)
  ((real_mul:real->real->real)
   ((real_div:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)2))
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_of_num:num->real)1)))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2))))
  ((real_mul:real->real->real)
   ((real_div:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)2))
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_of_num:num->real)1)))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 1)))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_LE_LMUL),7;
  (real_le:real->real->bool)
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))
  ((real_mul:real->real->real)
   ((real_div:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)2))
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_of_num:num->real)1)))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2)))) /\
  (real_le:real->real->bool)
  ((real_mul:real->real->real)
   ((real_div:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)2))
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_of_num:num->real)1)))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 2))))
  ((real_mul:real->real->real)
   ((real_div:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)2))
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_of_num:num->real)1)))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 1)))) [9] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,8;
  ?(y:real).
      (real_le:real->real->bool)
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           (n:num)))
      (y:real) /\
      (real_le:real->real->bool) (y:real)
      ((real_mul:real->real->real)
       ((real_div:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)2))
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)1)))
      ((integral:real#real->(real->real)->real)
       ((real_of_num:num->real)0,
        (real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2))
      (\(x:real).
           (real_pow:real->num->real) ((sin:real->real) (x:real))
           ((n:num) + 1)))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC
  (parse_term
     "(&n + &2) / (&n + &1) *\n              integral (&0,pi / &2) (\\x. sin x pow (n + 2))")),9;
  (real_le:real->real->bool)
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))
  ((real_mul:real->real->real)
   ((real_div:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)2))
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_of_num:num->real)1)))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 1)))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_LE_TRANS),10;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [WALLIS_MONO; LE_ADD]),11;
|miz}));;

let WALLIS_RATIO_BOUNDS = Miz3_inline.prove
 (`!n. &1 <= integral(&0,pi / &2) (\x. sin(x) pow n) /
            integral(&0,pi / &2) (\x. sin(x) pow (n + 1)) /\
      integral(&0,pi / &2) (\x. sin(x) pow n) /
      integral(&0,pi / &2) (\x. sin(x) pow (n + 1)) <= (&n + &2) / (&n + &1)`,
  ("@binding:100/stirling.ml:475:4:WALLIS_RATIO_BOUNDS:0", {miz|!(n:num).
    (real_le:real->real->bool) ((real_of_num:num->real)1)
    ((real_div:real->real->real)
     ((integral:real#real->(real->real)->real)
      ((real_of_num:num->real)0,
       (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
     (\(x:real).
          (real_pow:real->num->real) ((sin:real->real) (x:real))
          (n:num)))
    ((integral:real#real->(real->real)->real)
     ((real_of_num:num->real)0,
      (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real))
         ((n:num) + 1)))) /\
    (real_le:real->real->bool)
    ((real_div:real->real->real)
     ((integral:real#real->(real->real)->real)
      ((real_of_num:num->real)0,
       (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
     (\(x:real).
          (real_pow:real->num->real) ((sin:real->real) (x:real))
          (n:num)))
    ((integral:real#real->(real->real)->real)
     ((real_of_num:num->real)0,
      (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real))
         ((n:num) + 1))))
    ((real_div:real->real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
     ((real_of_num:num->real)2))
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)1))) [1]
proof
  let n be num;
  (real_le:real->real->bool) ((real_of_num:num->real)1)
  ((real_div:real->real->real)
   ((integral:real#real->(real->real)->real)
    ((real_of_num:num->real)0,
     (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
   (\(x:real).
        (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 1)))) [2]
    by SIMP_TAC [REAL_LE_RDIV_EQ; WALLIS_LT; REAL_MUL_LID; WALLIS_BOUNDS];
  (real_le:real->real->bool)
  ((real_div:real->real->real)
   ((integral:real#real->(real->real)->real)
    ((real_of_num:num->real)0,
     (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
   (\(x:real).
        (real_pow:real->num->real) ((sin:real->real) (x:real)) (n:num)))
  ((integral:real#real->(real->real)->real)
   ((real_of_num:num->real)0,
    (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  (\(x:real).
       (real_pow:real->num->real) ((sin:real->real) (x:real))
       ((n:num) + 1))))
  ((real_div:real->real->real)
   ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
   ((real_of_num:num->real)2))
  ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
  ((real_of_num:num->real)1))) [3]
    from SIMP_TAC [REAL_LE_LDIV_EQ; WALLIS_LT; WALLIS_BOUNDS];
qed by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,3;
|miz}));;

let WALLIS = Miz3_inline.prove
 (`(\n. (&2 pow n * &(FACT n)) pow 4 / (&(FACT(2 * n)) * &(FACT(2 * n + 1))))
   --> pi / &2`,
  ("@binding:100/stirling.ml:484:4:WALLIS:0", {miz|(\(n:num).
     (real_div:real->real->real)
     ((real_pow:real->num->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_of_num:num->real)((FACT:num->num) (n:num))))
     4)
     ((real_mul:real->real->real)
      ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
     ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))) tends_num_real
(real_div:real->real->real) (pi:real) ((real_of_num:num->real)2) [1]
proof
  !(n:num).
      1 <= (n:num)
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_div:real->real->real)
            ((integral:real#real->(real->real)->real)
             ((real_of_num:num->real)0,
              (real_div:real->real->real) (pi:real)
              ((real_of_num:num->real)2))
            (\(x:real).
                 (real_pow:real->num->real) ((sin:real->real) (x:real))
                 (2 * (n:num))))
           ((integral:real#real->(real->real)->real)
            ((real_of_num:num->real)0,
             (real_div:real->real->real) (pi:real)
             ((real_of_num:num->real)2))
           (\(x:real).
                (real_pow:real->num->real) ((sin:real->real) (x:real))
                (2 * (n:num) + 1))))
          ((real_of_num:num->real)1)))
          ((real_abs:real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(n:num)))) [2]
  proof
    let n be num;
    assume 1 <= (n:num) [3];
    (real_le:real->real->bool) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(n:num))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)(n:num)) /\
        (real_le:real->real->bool) ((real_of_num:num->real)(n:num))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_of_num:num->real)(n:num)))
        ((real_of_num:num->real)1)) [4] from REAL_ARITH_TAC;
    1 <= (n:num)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)(n:num)) /\
        (real_le:real->real->bool) ((real_of_num:num->real)(n:num))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_of_num:num->real)(n:num)))
        ((real_of_num:num->real)1)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_LE]),4;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)(n:num)) /\
    (real_le:real->real->bool) ((real_of_num:num->real)(n:num))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)(n:num)))
    ((real_of_num:num->real)1)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,5;
    (real_le:real->real->bool)
    ((real_inv:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)(n:num)))
    ((real_of_num:num->real)1)))
    ((real_inv:real->real) ((real_of_num:num->real)(n:num))) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LE_INV2),3,6;
    (real_le:real->real->bool)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)(n:num)))
    ((real_of_num:num->real)1)))
    ((real_abs:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(n:num)))) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_div; REAL_MUL_LID; REAL_ABS_INV; REAL_ABS_NUM]),3,7;
    (real_le:real->real->bool)
    ((real_sub:real->real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_of_num:num->real)(n:num)))
      ((real_of_num:num->real)2))
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)(n:num)))
     ((real_of_num:num->real)1)))
    ((real_of_num:num->real)1))
    ((real_abs:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(n:num)))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [REAL_FIELD
     (parse_term "(&2 * &n + &2) / (&2 * &n + &1) - &1 = &1 / (&2 * &n + &1)")]),3,8;
    (real_le:real->real->bool)
    ((real_sub:real->real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((real_of_num:num->real)(2 * (n:num)))
      ((real_of_num:num->real)2))
     ((real_add:real->real->real)
      ((real_of_num:num->real)(2 * (n:num)))
     ((real_of_num:num->real)1)))
    ((real_of_num:num->real)1))
    ((real_abs:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(n:num)))) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_MUL]),3,9;
    (real_le:real->real->bool) ((real_of_num:num->real)1)
    ((real_div:real->real->real)
     ((integral:real#real->(real->real)->real)
      ((real_of_num:num->real)0,
       (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
     (\(x:real).
          (real_pow:real->num->real) ((sin:real->real) (x:real))
          (2 * (n:num))))
    ((integral:real#real->(real->real)->real)
     ((real_of_num:num->real)0,
      (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real))
         (2 * (n:num) + 1)))) /\
    (real_le:real->real->bool)
    ((real_div:real->real->real)
     ((integral:real#real->(real->real)->real)
      ((real_of_num:num->real)0,
       (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
     (\(x:real).
          (real_pow:real->num->real) ((sin:real->real) (x:real))
          (2 * (n:num))))
    ((integral:real#real->(real->real)->real)
     ((real_of_num:num->real)0,
      (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    (\(x:real).
         (real_pow:real->num->real) ((sin:real->real) (x:real))
         (2 * (n:num) + 1))))
    ((real_div:real->real->real)
     ((real_add:real->real->real)
      ((real_of_num:num->real)(2 * (n:num)))
     ((real_of_num:num->real)2))
    ((real_add:real->real->real) ((real_of_num:num->real)(2 * (n:num)))
    ((real_of_num:num->real)1))) /\
    (real_le:real->real->bool)
    ((real_sub:real->real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((real_of_num:num->real)(2 * (n:num)))
      ((real_of_num:num->real)2))
     ((real_add:real->real->real)
      ((real_of_num:num->real)(2 * (n:num)))
     ((real_of_num:num->real)1)))
    ((real_of_num:num->real)1))
    ((real_abs:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(n:num)))) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [WALLIS_RATIO_BOUNDS]),3,10;
    ?(d:real).
        (real_le:real->real->bool) ((real_of_num:num->real)1)
        ((real_div:real->real->real)
         ((integral:real#real->(real->real)->real)
          ((real_of_num:num->real)0,
           (real_div:real->real->real) (pi:real)
           ((real_of_num:num->real)2))
         (\(x:real).
              (real_pow:real->num->real) ((sin:real->real) (x:real))
              (2 * (n:num))))
        ((integral:real#real->(real->real)->real)
         ((real_of_num:num->real)0,
          (real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2))
        (\(x:real).
             (real_pow:real->num->real) ((sin:real->real) (x:real))
             (2 * (n:num) + 1)))) /\
        (real_le:real->real->bool)
        ((real_div:real->real->real)
         ((integral:real#real->(real->real)->real)
          ((real_of_num:num->real)0,
           (real_div:real->real->real) (pi:real)
           ((real_of_num:num->real)2))
         (\(x:real).
              (real_pow:real->num->real) ((sin:real->real) (x:real))
              (2 * (n:num))))
        ((integral:real#real->(real->real)->real)
         ((real_of_num:num->real)0,
          (real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2))
        (\(x:real).
             (real_pow:real->num->real) ((sin:real->real) (x:real))
             (2 * (n:num) + 1))))
        (d:real) /\
        (real_le:real->real->bool)
        ((real_sub:real->real->real) (d:real)
        ((real_of_num:num->real)1))
        ((real_abs:real->real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)(n:num)))) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "(&(2 * n) + &2) / (&(2 * n) + &1)")),3,11;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "!d. &1 <= x /\\ x <= d /\\ d - &1 <= e ==> abs(x - &1) <= e"))),3,12;
  !(n:num).
      (n:num) >= 1
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_div:real->real->real)
            ((integral:real#real->(real->real)->real)
             ((real_of_num:num->real)0,
              (real_div:real->real->real) (pi:real)
              ((real_of_num:num->real)2))
            (\(x:real).
                 (real_pow:real->num->real) ((sin:real->real) (x:real))
                 (2 * (n:num))))
           ((integral:real#real->(real->real)->real)
            ((real_of_num:num->real)0,
             (real_div:real->real->real) (pi:real)
             ((real_of_num:num->real)2))
           (\(x:real).
                (real_pow:real->num->real) ((sin:real->real) (x:real))
                (2 * (n:num) + 1))))
          ((real_of_num:num->real)1)))
          ((real_abs:real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(n:num)))) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GE]),2;
  ?(N:num).
      !(n:num).
          (n:num) >= (N:num)
          ==> (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_div:real->real->real)
                ((integral:real#real->(real->real)->real)
                 ((real_of_num:num->real)0,
                  (real_div:real->real->real) (pi:real)
                  ((real_of_num:num->real)2))
                (\(x:real).
                     (real_pow:real->num->real)
                     ((sin:real->real) (x:real))
                     (2 * (n:num))))
               ((integral:real#real->(real->real)->real)
                ((real_of_num:num->real)0,
                 (real_div:real->real->real) (pi:real)
                 ((real_of_num:num->real)2))
               (\(x:real).
                    (real_pow:real->num->real)
                    ((sin:real->real) (x:real))
                    (2 * (n:num) + 1))))
              ((real_of_num:num->real)1)))
              ((real_abs:real->real)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(n:num)))) [14]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "1")),13;
  (\(n:num).
       (real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)(n:num))) tends_num_real
  (real_of_num:num->real)0 /\
  (?(N:num).
       !(n:num).
           (n:num) >= (N:num)
           ==> (real_le:real->real->bool)
               ((real_abs:real->real)
               ((\(n:num).
                     (real_sub:real->real->real)
                     ((real_div:real->real->real)
                      ((integral:real#real->(real->real)->real)
                       ((real_of_num:num->real)0,
                        (real_div:real->real->real) (pi:real)
                        ((real_of_num:num->real)2))
                      (\(x:real).
                           (real_pow:real->num->real)
                           ((sin:real->real) (x:real))
                           (2 * (n:num))))
                     ((integral:real#real->(real->real)->real)
                      ((real_of_num:num->real)0,
                       (real_div:real->real->real) (pi:real)
                       ((real_of_num:num->real)2))
                     (\(x:real).
                          (real_pow:real->num->real)
                          ((sin:real->real) (x:real))
                          (2 * (n:num) + 1))))
                     ((real_of_num:num->real)1))
               (n:num)))
               ((real_abs:real->real)
               ((\(n:num).
                     (real_div:real->real->real)
                     ((real_of_num:num->real)1)
                     ((real_of_num:num->real)(n:num)))
               (n:num)))) [15]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SEQ_HARMONIC])),14;
  ?(f:num->real).
      (f:num->real) tends_num_real (real_of_num:num->real)0 /\
      (?(N:num).
           !(n:num).
               (n:num) >= (N:num)
               ==> (real_le:real->real->bool)
                   ((real_abs:real->real)
                   ((\(n:num).
                         (real_sub:real->real->real)
                         ((real_div:real->real->real)
                          ((integral:real#real->(real->real)->real)
                           ((real_of_num:num->real)0,
                            (real_div:real->real->real) (pi:real)
                            ((real_of_num:num->real)2))
                          (\(x:real).
                               (real_pow:real->num->real)
                               ((sin:real->real) (x:real))
                               (2 * (n:num))))
                         ((integral:real#real->(real->real)->real)
                          ((real_of_num:num->real)0,
                           (real_div:real->real->real) (pi:real)
                           ((real_of_num:num->real)2))
                         (\(x:real).
                              (real_pow:real->num->real)
                              ((sin:real->real) (x:real))
                              (2 * (n:num) + 1))))
                         ((real_of_num:num->real)1))
                   (n:num)))
                   ((real_abs:real->real) ((f:num->real) (n:num)))) [16]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\n. &1 / &n"))),15;
  (\(n:num).
       (real_sub:real->real->real)
       ((real_div:real->real->real)
        ((integral:real#real->(real->real)->real)
         ((real_of_num:num->real)0,
          (real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2))
        (\(x:real).
             (real_pow:real->num->real) ((sin:real->real) (x:real))
             (2 * (n:num))))
       ((integral:real#real->(real->real)->real)
        ((real_of_num:num->real)0,
         (real_div:real->real->real) (pi:real)
         ((real_of_num:num->real)2))
       (\(x:real).
            (real_pow:real->num->real) ((sin:real->real) (x:real))
            (2 * (n:num) + 1))))
       ((real_of_num:num->real)1)) tends_num_real
  (real_of_num:num->real)0 [17]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SEQ_LE_0),16;
  (\(n:num).
       (real_sub:real->real->real)
       ((real_div:real->real->real)
        ((integral:real#real->(real->real)->real)
         ((real_of_num:num->real)0,
          (real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2))
        (\(x:real).
             (real_pow:real->num->real) ((sin:real->real) (x:real))
             (2 * (n:num))))
       ((integral:real#real->(real->real)->real)
        ((real_of_num:num->real)0,
         (real_div:real->real->real) (pi:real)
         ((real_of_num:num->real)2))
       (\(x:real).
            (real_pow:real->num->real) ((sin:real->real) (x:real))
            (2 * (n:num) + 1))))
       ((real_of_num:num->real)1)) tends_num_real
  (real_of_num:num->real)0 /\
  (\(n:num). (real_of_num:num->real)1) tends_num_real
  (real_of_num:num->real)1 [18]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SEQ_CONST]),17;
  (\(n:num).
       (real_add:real->real->real)
       ((real_sub:real->real->real)
        ((real_div:real->real->real)
         ((integral:real#real->(real->real)->real)
          ((real_of_num:num->real)0,
           (real_div:real->real->real) (pi:real)
           ((real_of_num:num->real)2))
         (\(x:real).
              (real_pow:real->num->real) ((sin:real->real) (x:real))
              (2 * (n:num))))
        ((integral:real#real->(real->real)->real)
         ((real_of_num:num->real)0,
          (real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2))
        (\(x:real).
             (real_pow:real->num->real) ((sin:real->real) (x:real))
             (2 * (n:num) + 1))))
       ((real_of_num:num->real)1))
       ((real_of_num:num->real)1)) tends_num_real
  (real_add:real->real->real) ((real_of_num:num->real)0)
  ((real_of_num:num->real)1) [19]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SEQ_ADD),18;
  (\(n:num).
       (real_add:real->real->real)
       ((real_sub:real->real->real)
        ((real_div:real->real->real)
         ((integral:real#real->(real->real)->real)
          ((real_of_num:num->real)0,
           (real_div:real->real->real) (pi:real)
           ((real_of_num:num->real)2))
         (\(x:real).
              (real_pow:real->num->real) ((sin:real->real) (x:real))
              (2 * (n:num))))
        ((integral:real#real->(real->real)->real)
         ((real_of_num:num->real)0,
          (real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2))
        (\(x:real).
             (real_pow:real->num->real) ((sin:real->real) (x:real))
             (2 * (n:num) + 1))))
       ((real_of_num:num->real)1))
       ((real_of_num:num->real)1)) tends_num_real
  (real_of_num:num->real)1 [20]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_ADD_LID]),19;
  (\(n:num).
       (real_div:real->real->real)
       ((integral:real#real->(real->real)->real)
        ((real_of_num:num->real)0,
         (real_div:real->real->real) (pi:real)
         ((real_of_num:num->real)2))
       (\(x:real).
            (real_pow:real->num->real) ((sin:real->real) (x:real))
            (2 * (n:num))))
       ((integral:real#real->(real->real)->real)
        ((real_of_num:num->real)0,
         (real_div:real->real->real) (pi:real)
         ((real_of_num:num->real)2))
       (\(x:real).
            (real_pow:real->num->real) ((sin:real->real) (x:real))
            (2 * (n:num) + 1)))) tends_num_real
  (real_of_num:num->real)1 [21] by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ABS_CONV)
  [REAL_ARITH (parse_term "x = (x - &1) + &1")]),20;
  (\(n:num).
       (real_div:real->real->real) ((real_of_num:num->real)2) (pi:real)) tends_num_real
  (real_div:real->real->real) ((real_of_num:num->real)2) (pi:real) /\
  (\(n:num).
       (real_div:real->real->real)
       ((integral:real#real->(real->real)->real)
        ((real_of_num:num->real)0,
         (real_div:real->real->real) (pi:real)
         ((real_of_num:num->real)2))
       (\(x:real).
            (real_pow:real->num->real) ((sin:real->real) (x:real))
            (2 * (n:num))))
       ((integral:real#real->(real->real)->real)
        ((real_of_num:num->real)0,
         (real_div:real->real->real) (pi:real)
         ((real_of_num:num->real)2))
       (\(x:real).
            (real_pow:real->num->real) ((sin:real->real) (x:real))
            (2 * (n:num) + 1)))) tends_num_real
  (real_of_num:num->real)1 [22]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SEQ_CONST]),21;
  (\(n:num).
       (real_mul:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)2)
       (pi:real))
       ((real_div:real->real->real)
        ((integral:real#real->(real->real)->real)
         ((real_of_num:num->real)0,
          (real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2))
        (\(x:real).
             (real_pow:real->num->real) ((sin:real->real) (x:real))
             (2 * (n:num))))
       ((integral:real#real->(real->real)->real)
        ((real_of_num:num->real)0,
         (real_div:real->real->real) (pi:real)
         ((real_of_num:num->real)2))
       (\(x:real).
            (real_pow:real->num->real) ((sin:real->real) (x:real))
            (2 * (n:num) + 1))))) tends_num_real
  (real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)2) (pi:real))
  ((real_of_num:num->real)1) [23]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SEQ_MUL),22;
  (\(n:num).
       (real_mul:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)2)
       (pi:real))
       ((real_div:real->real->real)
        ((integral:real#real->(real->real)->real)
         ((real_of_num:num->real)0,
          (real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2))
        (\(x:real).
             (real_pow:real->num->real) ((sin:real->real) (x:real))
             (2 * (n:num))))
       ((integral:real#real->(real->real)->real)
        ((real_of_num:num->real)0,
         (real_div:real->real->real) (pi:real)
         ((real_of_num:num->real)2))
       (\(x:real).
            (real_pow:real->num->real) ((sin:real->real) (x:real))
            (2 * (n:num) + 1))))) tends_num_real
  (real_div:real->real->real) ((real_of_num:num->real)2) (pi:real) [24]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID]),23;
  (\(n:num).
       (real_mul:real->real->real)
       ((real_div:real->real->real)
        ((integral:real#real->(real->real)->real)
         ((real_of_num:num->real)0,
          (real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2))
        (\(x:real).
             (real_pow:real->num->real) ((sin:real->real) (x:real))
             (2 * (n:num))))
       ((integral:real#real->(real->real)->real)
        ((real_of_num:num->real)0,
         (real_div:real->real->real) (pi:real)
         ((real_of_num:num->real)2))
       (\(x:real).
            (real_pow:real->num->real) ((sin:real->real) (x:real))
            (2 * (n:num) + 1))))
       ((real_div:real->real->real) ((real_of_num:num->real)2)
       (pi:real))) tends_num_real
  (real_div:real->real->real) ((real_of_num:num->real)2) (pi:real) [25]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),24;
  (\(n:num).
       (real_div:real->real->real)
       ((real_mul:real->real->real)
        ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
       ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
       ((real_pow:real->num->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        ((real_of_num:num->real)((FACT:num->num) (n:num))))
       4)) tends_num_real
  (real_div:real->real->real) ((real_of_num:num->real)2) (pi:real) [26]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM WALLIS_QUOTIENT']),25;
  ~((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2) =
    (real_of_num:num->real)0)
  ==> ~((real_div:real->real->real) ((real_of_num:num->real)2)
        (pi:real) =
        (real_of_num:num->real)0) [27] from CONV_TAC REAL_FIELD;
  ~((real_div:real->real->real) ((real_of_num:num->real)2) (pi:real) =
    (real_of_num:num->real)0) [28]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC PI2_NZ),27;
  (\(n:num).
       (real_div:real->real->real)
       ((real_mul:real->real->real)
        ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
       ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
       ((real_pow:real->num->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        ((real_of_num:num->real)((FACT:num->num) (n:num))))
       4)) tends_num_real
  (real_div:real->real->real) ((real_of_num:num->real)2) (pi:real) /\
  ~((real_div:real->real->real) ((real_of_num:num->real)2) (pi:real) =
    (real_of_num:num->real)0) [29]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),26,28;
  (\(n:num).
       (real_inv:real->real)
       ((real_div:real->real->real)
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
        ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
       ((real_pow:real->num->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        ((real_of_num:num->real)((FACT:num->num) (n:num))))
       4))) tends_num_real
  (real_inv:real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)2) (pi:real)) [30]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SEQ_INV),29;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM REAL_INV_DIV]),30;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence determine the actual value of the limit.                            *)
(* ------------------------------------------------------------------------- *)

let LN_WALLIS = Miz3_inline.prove
 (`(\n. &4 * &n * ln(&2) + &4 * ln(&(FACT n)) -
        (ln(&(FACT(2 * n))) + ln(&(FACT(2 * n + 1))))) --> ln(pi / &2)`,
  ("@binding:100/stirling.ml:513:4:LN_WALLIS:0", {miz|(\(n:num).
     (real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)4)
     ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
     ((ln:real->real) ((real_of_num:num->real)2))))
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)4)
      ((ln:real->real)
      ((real_of_num:num->real)((FACT:num->num) (n:num)))))
     ((real_add:real->real->real)
      ((ln:real->real)
      ((real_of_num:num->real)((FACT:num->num) (2 * (n:num)))))
     ((ln:real->real)
     ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))))) tends_num_real
(ln:real->real)
((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) [1]
proof
  !(n:num).
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)) [2]
    by SIMP_TAC [REAL_POW_LT; REAL_OF_NUM_LT; ARITH];
  ((ln:real->real) diffl
   (real_mul:real->real->real)
   ((real_inv:real->real)
   ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)))
   ((real_of_num:num->real)1))
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
  ==> ((ln:real->real) diffl
       (real_inv:real->real)
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)2)))
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2)) [3] from REWRITE_TAC [REAL_MUL_RID];
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
   ==> ((\(x:real). (ln:real->real) (x:real)) diffl
        (real_mul:real->real->real)
        ((real_inv:real->real)
        ((real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2)))
        ((real_of_num:num->real)1))
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)2)))
  ==> ((ln:real->real) diffl
       (real_inv:real->real)
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)2)))
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [ETA_AX; PI2_LT; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH]),3;
  ((ln:real->real) diffl
   (real_inv:real->real)
   ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)))
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "pi / &2") (DIFF_CONV (parse_term "\\x. ln(x)")))),4;
  ?(l:real).
      ((ln:real->real) diffl (l:real))
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "inv(pi / &2)")),5;
  (ln:real->real) contl
  (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2) [7]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC DIFF_CONT),6;
  (ln:real->real) contl
  (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2) /\
  (\(n:num).
       (real_div:real->real->real)
       ((real_pow:real->num->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        ((real_of_num:num->real)((FACT:num->num) (n:num))))
       4)
       ((real_mul:real->real->real)
        ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
       ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))) tends_num_real
  (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WALLIS]),7;
  (\(n:num).
       (ln:real->real)
       ((real_div:real->real->real)
        ((real_pow:real->num->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_of_num:num->real)((FACT:num->num) (n:num))))
        4)
       ((real_mul:real->real->real)
        ((real_of_num:num->real)((FACT:num->num) (2 * (n:num))))
       ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1)))))) tends_num_real
  (ln:real->real)
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC CONTL_SEQ),8;
  (\(n:num).
       (real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
        ((ln:real->real) ((real_of_num:num->real)2)))
       ((ln:real->real)
       ((real_of_num:num->real)((FACT:num->num) (n:num))))))
       ((real_add:real->real->real)
        ((ln:real->real)
        ((real_of_num:num->real)((FACT:num->num) (2 * (n:num)))))
       ((ln:real->real)
       ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1)))))) tends_num_real
  (ln:real->real)
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) [10] by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "!n. &0 < &2 pow n")
  (fun th ->
     SIMP_TAC
       [th;
       GSYM LN_POW;
       REAL_OF_NUM_LT;
       ARITH;
       GSYM LN_MUL;
       FACT_LT;
       REAL_POW_LT;
       REAL_LT_MUL;
       GSYM LN_DIV])),2,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "&4 * x + &4 * y - z = &4 * (x + y) - z")]),10;
|miz}));;

let STIRLING = Miz3_inline.prove
 (`(\n. ln(&(FACT n)) - ((&n + &1 / &2) * ln(&n) - &n + ln(&2 * pi) / &2))
   --> &0`,
  ("@binding:100/stirling.ml:527:4:STIRLING:0", {miz|(\(n:num).
     (real_sub:real->real->real)
     ((ln:real->real)
     ((real_of_num:num->real)((FACT:num->num) (n:num))))
     ((real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)))
       ((ln:real->real) ((real_of_num:num->real)(n:num))))
      ((real_of_num:num->real)(n:num)))
     ((real_div:real->real->real)
      ((ln:real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      (pi:real)))
     ((real_of_num:num->real)2)))) tends_num_real
(real_of_num:num->real)0 [1]
proof
  !(C:real).
      (stirling:num->real) tends_num_real (C:real)
      ==> (\(n:num).
               (real_sub:real->real->real)
               ((ln:real->real)
               ((real_of_num:num->real)((FACT:num->num) (n:num))))
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)2)))
                ((ln:real->real) ((real_of_num:num->real)(n:num))))
               ((real_of_num:num->real)(n:num)))) tends_num_real
          (real_div:real->real->real)
          ((ln:real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (pi:real)))
          ((real_of_num:num->real)2) [2]
  proof
    let C be real;
    (\(x:num).
         (real_sub:real->real->real)
         ((ln:real->real)
         ((real_of_num:num->real)((FACT:num->num) (x:num))))
         ((real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(x:num))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2)))
          ((ln:real->real) ((real_of_num:num->real)(x:num))))
         ((real_of_num:num->real)(x:num)))) tends_num_real
    (C:real)
    ==> (\(n:num).
             (real_sub:real->real->real)
             ((ln:real->real)
             ((real_of_num:num->real)((FACT:num->num) (n:num))))
             ((real_sub:real->real->real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)2)))
              ((ln:real->real) ((real_of_num:num->real)(n:num))))
             ((real_of_num:num->real)(n:num)))) tends_num_real
        (real_div:real->real->real)
        ((ln:real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (pi:real)))
        ((real_of_num:num->real)2) [3]
    proof
      assume (\(x:num).
                  (real_sub:real->real->real)
                  ((ln:real->real)
                  ((real_of_num:num->real)((FACT:num->num) (x:num))))
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_add:real->real->real)
                     ((real_of_num:num->real)(x:num))
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_of_num:num->real)2)))
                   ((ln:real->real) ((real_of_num:num->real)(x:num))))
                  ((real_of_num:num->real)(x:num)))) tends_num_real
             (C:real) [4];
      (\(n:num).
           (real_sub:real->real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((real_mul:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((ln:real->real) ((real_of_num:num->real)2))))
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)2)))
            ((ln:real->real) ((real_of_num:num->real)(n:num))))
           ((real_of_num:num->real)(n:num)))))
           ((real_add:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real)
              ((real_add:real->real->real)
               ((real_of_num:num->real)(2 * (n:num)))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2)))
             ((ln:real->real) ((real_of_num:num->real)(2 * (n:num)))))
            ((real_of_num:num->real)(2 * (n:num))))
           ((real_sub:real->real->real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(2 * (n:num) + 1))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)2)))
            ((ln:real->real)
            ((real_of_num:num->real)(2 * (n:num) + 1))))
           ((real_of_num:num->real)(2 * (n:num) + 1))))) tends_num_real
      (real_sub:real->real->real)
      ((ln:real->real)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2)))
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       (C:real))
      ((real_add:real->real->real) (C:real) (C:real)))
      ==> (\(x:num).
               (real_sub:real->real->real)
               ((ln:real->real)
               ((real_of_num:num->real)((FACT:num->num) (x:num))))
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)(x:num))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)2)))
                ((ln:real->real) ((real_of_num:num->real)(x:num))))
               ((real_of_num:num->real)(x:num)))) tends_num_real
          (C:real)
      ==> (\(n:num).
               (real_sub:real->real->real)
               ((ln:real->real)
               ((real_of_num:num->real)((FACT:num->num) (n:num))))
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)2)))
                ((ln:real->real) ((real_of_num:num->real)(n:num))))
               ((real_of_num:num->real)(n:num)))) tends_num_real
          (real_div:real->real->real)
          ((ln:real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (pi:real)))
          ((real_of_num:num->real)2) [5]
      proof
        assume (\(n:num).
                    (real_sub:real->real->real)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)(n:num))
                     ((ln:real->real) ((real_of_num:num->real)2))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)4)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_add:real->real->real)
                       ((real_of_num:num->real)(n:num))
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_of_num:num->real)2)))
                     ((ln:real->real) ((real_of_num:num->real)(n:num))))
                    ((real_of_num:num->real)(n:num)))))
                    ((real_add:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_add:real->real->real)
                        ((real_of_num:num->real)(2 * (n:num)))
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)1)
                       ((real_of_num:num->real)2)))
                      ((ln:real->real)
                      ((real_of_num:num->real)(2 * (n:num)))))
                     ((real_of_num:num->real)(2 * (n:num))))
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_add:real->real->real)
                       ((real_of_num:num->real)(2 * (n:num) + 1))
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_of_num:num->real)2)))
                     ((ln:real->real)
                     ((real_of_num:num->real)(2 * (n:num) + 1))))
                    ((real_of_num:num->real)(2 * (n:num) + 1))))) tends_num_real
               (real_sub:real->real->real)
               ((ln:real->real)
               ((real_div:real->real->real) (pi:real)
               ((real_of_num:num->real)2)))
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                (C:real))
               ((real_add:real->real->real) (C:real) (C:real))) [6];
        (\(n:num).
             (\(n:num).
                  (real_mul:real->real->real)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)1)
                  ((real_of_num:num->real)(n:num)))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(n:num))
                  ((ln:real->real)
                  ((real_add:real->real->real)
                   ((real_of_num:num->real)1)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)1)
                  ((real_of_num:num->real)(n:num)))))))
             ((SUC:num->num) (n:num))) tends_num_real
        (real_mul:real->real->real) ((real_of_num:num->real)0)
        ((real_of_num:num->real)1)
        ==> (\(n:num).
                 (\(n:num).
                      (ln:real->real)
                      ((real_add:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_of_num:num->real)(n:num)))))
                 ((SUC:num->num) (n:num))) tends_num_real
            (real_of_num:num->real)0 [7] from MIZ3_HOL_RAW (fun () -> (fun _ -> (SIMP_TAC
  [real_div;
  REAL_MUL_LID;
  REAL_MUL_ASSOC;
  REAL_MUL_LINV;
  REAL_MUL_RID;
  REAL_OF_NUM_EQ;
  NOT_SUC])));
        (\(n:num).
             (real_mul:real->real->real)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num)))
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((ln:real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num))))))) tends_num_real
        (real_mul:real->real->real) ((real_of_num:num->real)0)
        ((real_of_num:num->real)1)
        ==> (\(n:num).
                 (ln:real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)(n:num))))) tends_num_real
            (real_of_num:num->real)0 [8]
          by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SEQ_SUC]),7;
        (\(n:num).
             (real_mul:real->real->real)
             ((\(n:num).
                   (real_div:real->real->real)
                   ((real_of_num:num->real)1)
                   ((real_of_num:num->real)(n:num)))
             (n:num))
             ((\(n:num).
                   (real_mul:real->real->real)
                   ((real_of_num:num->real)(n:num))
                   ((ln:real->real)
                   ((real_add:real->real->real)
                    ((real_of_num:num->real)1)
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)1)
                   ((real_of_num:num->real)(n:num))))))
             (n:num))) tends_num_real
        (real_mul:real->real->real) ((real_of_num:num->real)0)
        ((real_of_num:num->real)1)
        ==> (\(n:num).
                 (ln:real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)(n:num))))) tends_num_real
            (real_of_num:num->real)0 [9]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [])),8;
        (\(n:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num))) tends_num_real
        (real_of_num:num->real)0 /\
        (\(n:num).
             (real_mul:real->real->real)
             ((real_of_num:num->real)(n:num))
             ((ln:real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num)))))) tends_num_real
        (real_of_num:num->real)1
        ==> (\(n:num).
                 (ln:real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)(n:num))))) tends_num_real
            (real_of_num:num->real)0 [10]
          by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SEQ_MUL))),9;
        (\(n:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num))) tends_num_real
        (real_of_num:num->real)0
        ==> (\(n:num).
                 (real_mul:real->real->real)
                 ((real_of_num:num->real)(n:num))
                 ((ln:real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)(n:num)))))) tends_num_real
            (real_of_num:num->real)1
        ==> (\(n:num).
                 (ln:real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)(n:num))))) tends_num_real
            (real_of_num:num->real)0 [11]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_IMP]),10;
        (\(n:num).
             (real_mul:real->real->real)
             ((real_of_num:num->real)(n:num))
             ((ln:real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num)))))) tends_num_real
        (real_of_num:num->real)1
        ==> (\(n:num).
                 (ln:real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)(n:num))))) tends_num_real
            (real_of_num:num->real)0 [12]
          by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "&1") SEQ_HARMONIC)),11;
        (\(n:num).
             (ln:real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num))))) tends_num_real
        (real_of_num:num->real)0 [13]
          by MIZ3_HOL_BRANCHES [] 1 (MP_TAC LN_LIM_LEMMA),12;
        (\(n:num).
             (real_div:real->real->real) ((real_of_num:num->real)3)
             ((real_of_num:num->real)2)) tends_num_real
        (real_div:real->real->real) ((real_of_num:num->real)3)
        ((real_of_num:num->real)2) /\
        (\(n:num).
             (ln:real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num))))) tends_num_real
        (real_of_num:num->real)0 [14]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SEQ_CONST]),13;
        (\(n:num).
             (real_mul:real->real->real)
             ((real_div:real->real->real) ((real_of_num:num->real)3)
             ((real_of_num:num->real)2))
             ((ln:real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num)))))) tends_num_real
        (real_mul:real->real->real)
        ((real_div:real->real->real) ((real_of_num:num->real)3)
        ((real_of_num:num->real)2))
        ((real_of_num:num->real)0) [15]
          by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SEQ_MUL),14;
        (\(n:num).
             (real_mul:real->real->real)
             ((real_of_num:num->real)(n:num))
             ((ln:real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num)))))) tends_num_real
        (real_of_num:num->real)1 /\
        (\(n:num).
             (real_mul:real->real->real)
             ((real_div:real->real->real) ((real_of_num:num->real)3)
             ((real_of_num:num->real)2))
             ((ln:real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num)))))) tends_num_real
        (real_mul:real->real->real)
        ((real_div:real->real->real) ((real_of_num:num->real)3)
        ((real_of_num:num->real)2))
        ((real_of_num:num->real)0) [16]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LN_LIM_LEMMA]),15;
        (\(n:num).
             (real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((ln:real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num))))))
             ((real_mul:real->real->real)
              ((real_div:real->real->real) ((real_of_num:num->real)3)
              ((real_of_num:num->real)2))
             ((ln:real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num))))))) tends_num_real
        (real_add:real->real->real) ((real_of_num:num->real)1)
        ((real_mul:real->real->real)
         ((real_div:real->real->real) ((real_of_num:num->real)3)
         ((real_of_num:num->real)2))
        ((real_of_num:num->real)0)) [17]
          by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SEQ_ADD),16;
        (\(n:num).
             (real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((ln:real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num))))))
             ((real_mul:real->real->real)
              ((real_div:real->real->real) ((real_of_num:num->real)3)
              ((real_of_num:num->real)2))
             ((ln:real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num))))))) tends_num_real
        (real_of_num:num->real)1 [18]
          by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [REAL_ARITH (parse_term "&1 = &1 + &3 / &2 * &0")]),17;
        (\(n:num).
             (real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((real_div:real->real->real) ((real_of_num:num->real)3)
             ((real_of_num:num->real)2)))
             ((ln:real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num)))))) tends_num_real
        (real_of_num:num->real)1 [19]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ADD_RDISTRIB]),18;
        (\(_130016:num).
             (real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(_130016:num))
             ((real_div:real->real->real) ((real_of_num:num->real)3)
             ((real_of_num:num->real)2)))
             ((ln:real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(_130016:num)))))) tends_num_real
        (real_of_num:num->real)1 [20]
          by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (LAND_CONV (GEN_ALPHA_CONV (parse_term "n:num")))),19;
        (!(f:num->real) (l:real).
             (f:num->real) tends_num_real (l:real)
             ==> (\(n:num). (f:num->real) (2 * (n:num))) tends_num_real
                 (l:real))
        ==> (\(n:num).
                 (real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)(2 * (n:num)))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)3)
                 ((real_of_num:num->real)2)))
                 ((ln:real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)(2 * (n:num))))))) tends_num_real
            (real_of_num:num->real)1 [21]
          by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN MATCH_MP_TAC),20;
        (!(f:num->real) (l:real).
             (f:num->real) tends_num_real (l:real)
             ==> ~(2 = 0)
             ==> (\(n:num). (f:num->real) (2 * (n:num) + 0)) tends_num_real
                 (l:real))
        ==> (\(n:num).
                 (real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)2)
                  ((real_of_num:num->real)(n:num)))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)3)
                 ((real_of_num:num->real)2)))
                 ((ln:real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)2)
                 ((real_of_num:num->real)(n:num))))))) tends_num_real
            (real_of_num:num->real)1 [22]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ADD_CLAUSES; ARITH; REAL_OF_NUM_MUL]),21;
        (!(f:num->real) (l:real) (a:num) (b:num).
             (f:num->real) tends_num_real (l:real)
             ==> ~((a:num) = 0)
             ==> (\(n:num).
                      (f:num->real) ((a:num) * (n:num) + (b:num))) tends_num_real
                 (l:real))
        ==> (\(n:num).
                 (real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)2)
                  ((real_of_num:num->real)(n:num)))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)3)
                 ((real_of_num:num->real)2)))
                 ((ln:real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)2)
                 ((real_of_num:num->real)(n:num))))))) tends_num_real
            (real_of_num:num->real)1 [23] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (GENL [parse_term "f:num->real"; parse_term "l:real"]))
     (SPECL
        [parse_term "f:num->real";
        parse_term "l:real";
        parse_term "2";
        parse_term "0"]))),22;
        (!(f:num->real) (l:real).
             (f:num->real) tends_num_real (l:real)
             ==> (!(a:num) (b:num).
                      ~((a:num) = 0)
                      ==> (\(n:num).
                               (f:num->real)
                               ((a:num) * (n:num) + (b:num))) tends_num_real
                          (l:real)))
        ==> (\(n:num).
                 (real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)2)
                  ((real_of_num:num->real)(n:num)))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)3)
                 ((real_of_num:num->real)2)))
                 ((ln:real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)2)
                 ((real_of_num:num->real)(n:num))))))) tends_num_real
            (real_of_num:num->real)1 [24]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_IMP_FORALL_THM]),23;
        (\(n:num).
             (real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num)))
             ((real_div:real->real->real) ((real_of_num:num->real)3)
             ((real_of_num:num->real)2)))
             ((ln:real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((real_of_num:num->real)(n:num))))))) tends_num_real
        (real_of_num:num->real)1 [25]
          by MIZ3_HOL_BRANCHES [] 1 (MP_TAC SEQ_SUBSEQ),24;
        (\(_130012:num).
             (real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(_130012:num)))
             ((real_div:real->real->real) ((real_of_num:num->real)3)
             ((real_of_num:num->real)2)))
             ((ln:real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((real_of_num:num->real)(_130012:num))))))) tends_num_real
        (real_of_num:num->real)1 [26]
          by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (LAND_CONV (GEN_ALPHA_CONV (parse_term "n:num")))),25;
        (\(n:num).
             (real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)((SUC:num->num) (n:num))))
             ((real_div:real->real->real) ((real_of_num:num->real)3)
             ((real_of_num:num->real)2)))
             ((ln:real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((real_of_num:num->real)((SUC:num->num) (n:num)))))))) tends_num_real
        (real_of_num:num->real)1 [27]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM SEQ_SUC]),26;
        (\(n:num).
             (real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)((SUC:num->num) (n:num))))
             ((real_div:real->real->real) ((real_of_num:num->real)3)
             ((real_of_num:num->real)2)))
             ((ln:real->real)
             ((real_div:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)((SUC:num->num) (n:num))))
              ((real_of_num:num->real)1))
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((real_of_num:num->real)((SUC:num->num) (n:num))))))) tends_num_real
        (real_of_num:num->real)1 [28]
          by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [REAL_OF_NUM_LT;
  LT_0;
  REAL_FIELD
    (parse_term "&0 < x ==> (&2 * x + &1) / (&2 * x) = &1 + &1 / (&2 * x)")]),27;
        (\(n:num).
             (\(n:num).
                  (real_mul:real->real->real)
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((real_of_num:num->real)(n:num)))
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)3)
                  ((real_of_num:num->real)2)))
                  ((real_sub:real->real->real)
                   ((ln:real->real)
                   ((real_add:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)2)
                    ((real_of_num:num->real)(n:num)))
                   ((real_of_num:num->real)1)))
                  ((ln:real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)2)
                  ((real_of_num:num->real)(n:num))))))
             ((SUC:num->num) (n:num))) tends_num_real
        (real_of_num:num->real)1 [29] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [GSYM LN_DIV;
  REAL_LT_MUL;
  REAL_OF_NUM_LT;
  LT_0;
  ARITH;
  REAL_ARITH (parse_term "&0 < &2 * &n + &1")])),28;
        (\(n:num).
             (real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num)))
             ((real_div:real->real->real) ((real_of_num:num->real)3)
             ((real_of_num:num->real)2)))
             ((real_sub:real->real->real)
              ((ln:real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(n:num)))
              ((real_of_num:num->real)1)))
             ((ln:real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((real_of_num:num->real)(n:num)))))) tends_num_real
        (real_of_num:num->real)1 [30]
          by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SEQ_SUC]),29;
        (\(n:num).
             (real_neg:real->real)
             ((real_mul:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(n:num)))
              ((real_div:real->real->real) ((real_of_num:num->real)3)
              ((real_of_num:num->real)2)))
             ((real_sub:real->real->real)
              ((ln:real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(n:num)))
              ((real_of_num:num->real)1)))
             ((ln:real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((real_of_num:num->real)(n:num))))))) tends_num_real
        (real_neg:real->real) ((real_of_num:num->real)1) [31]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM SEQ_NEG]),30;
        (\(n:num).
             (real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num)))
             ((real_div:real->real->real) ((real_of_num:num->real)3)
             ((real_of_num:num->real)2)))
             ((real_sub:real->real->real)
              ((ln:real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num))))
             ((ln:real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num)))
             ((real_of_num:num->real)1))))) tends_num_real
        (real_neg:real->real) ((real_of_num:num->real)1) [32]
          by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "a * (b - c) = --(a * (c - b))")]),31;
        (\(n:num).
             (real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num)))
             ((real_div:real->real->real) ((real_of_num:num->real)3)
             ((real_of_num:num->real)2)))
             ((real_sub:real->real->real)
              ((ln:real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num))))
             ((ln:real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num)))
             ((real_of_num:num->real)1))))) tends_num_real
        (real_neg:real->real) ((real_of_num:num->real)1) /\
        (\(n:num). (real_of_num:num->real)1) tends_num_real
        (real_of_num:num->real)1 [33]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SEQ_CONST]),32;
        (\(n:num).
             (real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(n:num)))
              ((real_div:real->real->real) ((real_of_num:num->real)3)
              ((real_of_num:num->real)2)))
             ((real_sub:real->real->real)
              ((ln:real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num))))
             ((ln:real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num)))
             ((real_of_num:num->real)1)))))
             ((real_of_num:num->real)1)) tends_num_real
        (real_add:real->real->real)
        ((real_neg:real->real) ((real_of_num:num->real)1))
        ((real_of_num:num->real)1) [34]
          by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SEQ_ADD),33;
        (\(n:num).
             (real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(n:num)))
              ((real_div:real->real->real) ((real_of_num:num->real)3)
              ((real_of_num:num->real)2)))
             ((real_sub:real->real->real)
              ((ln:real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num))))
             ((ln:real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num)))
             ((real_of_num:num->real)1)))))
             ((real_of_num:num->real)1)) tends_num_real
        (real_of_num:num->real)0 [35]
          by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [REAL_ARITH (parse_term "&0 = -- &1 + &1")]),34;
        (\(n:num).
             (real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(n:num)))
              ((real_div:real->real->real) ((real_of_num:num->real)3)
              ((real_of_num:num->real)2)))
             ((ln:real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((real_of_num:num->real)(n:num)))))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             ((real_mul:real->real->real)
              ((real_add:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_of_num:num->real)(n:num)))
               ((real_of_num:num->real)1))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2)))
             ((ln:real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num)))
             ((real_of_num:num->real)1)))))) tends_num_real
        (real_of_num:num->real)0 [36]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(&2 * n + &3 / &2) * l + &1 - ((&2 * n + &1) + &1 / &2) * l' =\n    (&2 * n + &3 / &2) * (l - l') + &1")]),35;
        (\(n:num).
             (real_sub:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(n:num)))
               ((real_of_num:num->real)2))
              ((ln:real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num)))))
             ((real_of_num:num->real)1))
             ((real_add:real->real->real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_of_num:num->real)(n:num)))
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)2)))
              ((ln:real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num)))))
             ((real_mul:real->real->real)
              ((real_add:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_of_num:num->real)(n:num)))
               ((real_of_num:num->real)1))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2)))
             ((ln:real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num)))
             ((real_of_num:num->real)1)))))) tends_num_real
        (real_of_num:num->real)0 [37]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "((&4 * n + &2) * l + &1) - ((&2 * n + &1 / &2) * l + z) =\n    (&2 * n + &3 / &2) * l + &1 - z")]),36;
        (\(_130008:num).
             (real_sub:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(_130008:num)))
               ((real_of_num:num->real)2))
              ((ln:real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(_130008:num)))))
             ((real_of_num:num->real)1))
             ((real_add:real->real->real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_of_num:num->real)(_130008:num)))
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)2)))
              ((ln:real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(_130008:num)))))
             ((real_mul:real->real->real)
              ((real_add:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_of_num:num->real)(_130008:num)))
               ((real_of_num:num->real)1))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2)))
             ((ln:real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(_130008:num)))
             ((real_of_num:num->real)1)))))) tends_num_real
        (real_of_num:num->real)0 [38]
          by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (LAND_CONV (GEN_ALPHA_CONV (parse_term "n:num")))),37;
        (\(n:num).
             (real_sub:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)((SUC:num->num) (n:num))))
               ((real_of_num:num->real)2))
              ((ln:real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)((SUC:num->num) (n:num))))))
             ((real_of_num:num->real)1))
             ((real_add:real->real->real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_of_num:num->real)((SUC:num->num) (n:num))))
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)2)))
              ((ln:real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)((SUC:num->num) (n:num))))))
             ((real_mul:real->real->real)
              ((real_add:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_of_num:num->real)((SUC:num->num) (n:num))))
               ((real_of_num:num->real)1))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2)))
             ((ln:real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)((SUC:num->num) (n:num))))
             ((real_of_num:num->real)1)))))) tends_num_real
        (real_of_num:num->real)0 [39]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM SEQ_SUC]),38;
        (\(n:num).
             (\(n:num).
                  (real_sub:real->real->real)
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_of_num:num->real)(n:num)))
                    ((real_of_num:num->real)2))
                   ((real_add:real->real->real)
                    ((ln:real->real) ((real_of_num:num->real)2))
                   ((ln:real->real) ((real_of_num:num->real)(n:num)))))
                  ((real_of_num:num->real)1))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)2)
                     ((real_of_num:num->real)(n:num)))
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_of_num:num->real)2)))
                   ((ln:real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((real_of_num:num->real)(n:num)))))
                  ((real_mul:real->real->real)
                   ((real_add:real->real->real)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)2)
                     ((real_of_num:num->real)(n:num)))
                    ((real_of_num:num->real)1))
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)1)
                   ((real_of_num:num->real)2)))
                  ((ln:real->real)
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((real_of_num:num->real)(n:num)))
                  ((real_of_num:num->real)1))))))
             ((SUC:num->num) (n:num))) tends_num_real
        (real_of_num:num->real)0 [40]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM LN_MUL; REAL_OF_NUM_LT; ARITH; LT_0])),39;
        (\(n:num).
             (real_sub:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(n:num)))
               ((real_of_num:num->real)2))
              ((real_add:real->real->real)
               ((ln:real->real) ((real_of_num:num->real)2))
              ((ln:real->real) ((real_of_num:num->real)(n:num)))))
             ((real_of_num:num->real)1))
             ((real_add:real->real->real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_of_num:num->real)(n:num)))
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)2)))
              ((ln:real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num)))))
             ((real_mul:real->real->real)
              ((real_add:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_of_num:num->real)(n:num)))
               ((real_of_num:num->real)1))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2)))
             ((ln:real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num)))
             ((real_of_num:num->real)1)))))) tends_num_real
        (real_of_num:num->real)0 [41]
          by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SEQ_SUC]),40;
        (\(n:num).
             (real_sub:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((ln:real->real) ((real_of_num:num->real)2)))
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((real_mul:real->real->real)
               ((real_of_num:num->real)(n:num))
              ((ln:real->real) ((real_of_num:num->real)2))))
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)2)))
              ((ln:real->real) ((real_of_num:num->real)(n:num)))))
             ((real_of_num:num->real)1))))
             ((real_add:real->real->real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_of_num:num->real)(n:num)))
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)2)))
              ((ln:real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num)))))
             ((real_mul:real->real->real)
              ((real_add:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_of_num:num->real)(n:num)))
               ((real_of_num:num->real)1))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2)))
             ((ln:real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num)))
             ((real_of_num:num->real)1)))))) tends_num_real
        (real_of_num:num->real)0 [42]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "&2 * l + &4 * n * l + &4 * (n + &1 / &2) * x + &1 =\n                          (&4 * n + &2) * (l + x) + &1")]),41;
        (\(n:num).
             (real_add:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((ln:real->real) ((real_of_num:num->real)2)))
             ((real_sub:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)4)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((ln:real->real) ((real_of_num:num->real)2))))
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_add:real->real->real)
                 ((real_of_num:num->real)(n:num))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)2)))
               ((ln:real->real) ((real_of_num:num->real)(n:num))))
              ((real_of_num:num->real)(n:num)))))
             ((real_add:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)2)
                 ((real_of_num:num->real)(n:num)))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)2)))
               ((ln:real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(n:num)))))
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num))))
             ((real_sub:real->real->real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)2)
                 ((real_of_num:num->real)(n:num)))
                ((real_of_num:num->real)1))
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)2)))
              ((ln:real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(n:num)))
              ((real_of_num:num->real)1))))
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(n:num)))
             ((real_of_num:num->real)1)))))) tends_num_real
        (real_of_num:num->real)0 [43]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "a + (b + &4 * (c - x)) - ((d - &2 * x) + (e - (&2 * x + &1))) =\n    (a + b + &4 * c + &1) - (d + e)")]),42;
        (\(n:num).
             (real_add:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((ln:real->real) ((real_of_num:num->real)2)))
             ((real_sub:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)4)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((ln:real->real) ((real_of_num:num->real)2))))
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_add:real->real->real)
                 ((real_of_num:num->real)(n:num))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)2)))
               ((ln:real->real) ((real_of_num:num->real)(n:num))))
              ((real_of_num:num->real)(n:num)))))
             ((real_add:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_add:real->real->real)
                 ((real_of_num:num->real)(2 * (n:num)))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)2)))
               ((ln:real->real) ((real_of_num:num->real)(2 * (n:num)))))
              ((real_of_num:num->real)(2 * (n:num))))
             ((real_sub:real->real->real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_of_num:num->real)(2 * (n:num) + 1))
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)2)))
              ((ln:real->real)
              ((real_of_num:num->real)(2 * (n:num) + 1))))
             ((real_of_num:num->real)(2 * (n:num) + 1)))))) tends_num_real
        (real_of_num:num->real)0 [44]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL]),43;
        (\(n:num).
             (real_add:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((ln:real->real) ((real_of_num:num->real)2)))
             ((real_sub:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)4)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((ln:real->real) ((real_of_num:num->real)2))))
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_add:real->real->real)
                 ((real_of_num:num->real)(n:num))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)2)))
               ((ln:real->real) ((real_of_num:num->real)(n:num))))
              ((real_of_num:num->real)(n:num)))))
             ((real_add:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_add:real->real->real)
                 ((real_of_num:num->real)(2 * (n:num)))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)2)))
               ((ln:real->real) ((real_of_num:num->real)(2 * (n:num)))))
              ((real_of_num:num->real)(2 * (n:num))))
             ((real_sub:real->real->real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_of_num:num->real)(2 * (n:num) + 1))
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)2)))
              ((ln:real->real)
              ((real_of_num:num->real)(2 * (n:num) + 1))))
             ((real_of_num:num->real)(2 * (n:num) + 1)))))) tends_num_real
        (real_sub:real->real->real)
        ((real_add:real->real->real)
         ((ln:real->real) ((real_of_num:num->real)2))
        ((ln:real->real) (pi:real)))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (C:real))
        ==> (real_sub:real->real->real)
            ((real_add:real->real->real)
             ((ln:real->real) ((real_of_num:num->real)2))
            ((ln:real->real) (pi:real)))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (C:real)) =
            (real_of_num:num->real)0 [45] by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (REWRITE_RULE [TAUT (parse_term "a /\\ b ==> c <=> b ==> a ==> c")]
     SEQ_UNIQ)),44;
        (\(n:num).
             (real_add:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((ln:real->real) ((real_of_num:num->real)2)))
             ((real_sub:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)4)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((ln:real->real) ((real_of_num:num->real)2))))
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_add:real->real->real)
                 ((real_of_num:num->real)(n:num))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)2)))
               ((ln:real->real) ((real_of_num:num->real)(n:num))))
              ((real_of_num:num->real)(n:num)))))
             ((real_add:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_add:real->real->real)
                 ((real_of_num:num->real)(2 * (n:num)))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)2)))
               ((ln:real->real) ((real_of_num:num->real)(2 * (n:num)))))
              ((real_of_num:num->real)(2 * (n:num))))
             ((real_sub:real->real->real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_of_num:num->real)(2 * (n:num) + 1))
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)2)))
              ((ln:real->real)
              ((real_of_num:num->real)(2 * (n:num) + 1))))
             ((real_of_num:num->real)(2 * (n:num) + 1)))))) tends_num_real
        (real_sub:real->real->real)
        ((real_add:real->real->real)
         ((ln:real->real) ((real_of_num:num->real)2))
        ((ln:real->real) (pi:real)))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (C:real))
        ==> (C:real) =
            (real_div:real->real->real)
            ((real_add:real->real->real)
             ((ln:real->real) ((real_of_num:num->real)2))
            ((ln:real->real) (pi:real)))
            ((real_of_num:num->real)2) [46]
          by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [REAL_ARITH (parse_term "C = (l + p) / &2 <=> (l + p) - &2 * C = &0")]),45;
        (\(n:num).
             (real_add:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((ln:real->real) ((real_of_num:num->real)2)))
             ((real_sub:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)4)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((ln:real->real) ((real_of_num:num->real)2))))
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_add:real->real->real)
                 ((real_of_num:num->real)(n:num))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)2)))
               ((ln:real->real) ((real_of_num:num->real)(n:num))))
              ((real_of_num:num->real)(n:num)))))
             ((real_add:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_add:real->real->real)
                 ((real_of_num:num->real)(2 * (n:num)))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)2)))
               ((ln:real->real) ((real_of_num:num->real)(2 * (n:num)))))
              ((real_of_num:num->real)(2 * (n:num))))
             ((real_sub:real->real->real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_of_num:num->real)(2 * (n:num) + 1))
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)2)))
              ((ln:real->real)
              ((real_of_num:num->real)(2 * (n:num) + 1))))
             ((real_of_num:num->real)(2 * (n:num) + 1)))))) tends_num_real
        (real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((ln:real->real) ((real_of_num:num->real)2)))
        ((real_sub:real->real->real)
         ((real_sub:real->real->real) ((ln:real->real) (pi:real))
         ((ln:real->real) ((real_of_num:num->real)2)))
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         (C:real))
        ((real_add:real->real->real) (C:real) (C:real))))
        ==> (C:real) =
            (real_div:real->real->real)
            ((real_add:real->real->real)
             ((ln:real->real) ((real_of_num:num->real)2))
            ((ln:real->real) (pi:real)))
            ((real_of_num:num->real)2) [47]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "&2 * l + p - l - (&4 * C - (C + C)) =\n                          (l + p) - &2 * C")]),46;
        (\(n:num).
             (real_add:real->real->real)
             ((\(x:num).
                   (real_mul:real->real->real)
                   ((real_of_num:num->real)2)
                   ((ln:real->real) ((real_of_num:num->real)2)))
             (n:num))
             ((\(n:num).
                   (real_sub:real->real->real)
                   ((real_add:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)4)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)(n:num))
                    ((ln:real->real) ((real_of_num:num->real)2))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_add:real->real->real)
                      ((real_of_num:num->real)(n:num))
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_of_num:num->real)2)))
                    ((ln:real->real) ((real_of_num:num->real)(n:num))))
                   ((real_of_num:num->real)(n:num)))))
                   ((real_add:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_add:real->real->real)
                       ((real_of_num:num->real)(2 * (n:num)))
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_of_num:num->real)2)))
                     ((ln:real->real)
                     ((real_of_num:num->real)(2 * (n:num)))))
                    ((real_of_num:num->real)(2 * (n:num))))
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_add:real->real->real)
                      ((real_of_num:num->real)(2 * (n:num) + 1))
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_of_num:num->real)2)))
                    ((ln:real->real)
                    ((real_of_num:num->real)(2 * (n:num) + 1))))
                   ((real_of_num:num->real)(2 * (n:num) + 1)))))
             (n:num))) tends_num_real
        (real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((ln:real->real) ((real_of_num:num->real)2)))
        ((real_sub:real->real->real)
         ((ln:real->real)
         ((real_div:real->real->real) (pi:real)
         ((real_of_num:num->real)2)))
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         (C:real))
        ((real_add:real->real->real) (C:real) (C:real))))
        ==> (C:real) =
            (real_div:real->real->real)
            ((ln:real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (pi:real)))
            ((real_of_num:num->real)2) [48]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LN_DIV; PI_POS; REAL_OF_NUM_LT; ARITH; LN_MUL])),47;
        (\(x:num).
             (real_mul:real->real->real) ((real_of_num:num->real)2)
             ((ln:real->real) ((real_of_num:num->real)2))) tends_num_real
        (real_mul:real->real->real) ((real_of_num:num->real)2)
        ((ln:real->real) ((real_of_num:num->real)2)) /\
        (\(n:num).
             (real_sub:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((real_mul:real->real->real)
               ((real_of_num:num->real)(n:num))
              ((ln:real->real) ((real_of_num:num->real)2))))
             ((real_mul:real->real->real) ((real_of_num:num->real)4)
             ((real_sub:real->real->real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)2)))
              ((ln:real->real) ((real_of_num:num->real)(n:num))))
             ((real_of_num:num->real)(n:num)))))
             ((real_add:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_add:real->real->real)
                 ((real_of_num:num->real)(2 * (n:num)))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)2)))
               ((ln:real->real) ((real_of_num:num->real)(2 * (n:num)))))
              ((real_of_num:num->real)(2 * (n:num))))
             ((real_sub:real->real->real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_of_num:num->real)(2 * (n:num) + 1))
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)2)))
              ((ln:real->real)
              ((real_of_num:num->real)(2 * (n:num) + 1))))
             ((real_of_num:num->real)(2 * (n:num) + 1))))) tends_num_real
        (real_sub:real->real->real)
        ((ln:real->real)
        ((real_div:real->real->real) (pi:real)
        ((real_of_num:num->real)2)))
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         (C:real))
        ((real_add:real->real->real) (C:real) (C:real)))
        ==> (C:real) =
            (real_div:real->real->real)
            ((ln:real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (pi:real)))
            ((real_of_num:num->real)2) [49]
          by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SEQ_ADD))),48;
        (C:real) =
        (real_div:real->real->real)
        ((ln:real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (pi:real)))
        ((real_of_num:num->real)2) [50]
          by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) MP_TAC (CONJ (SPEC (parse_term "&2 * ln(&2)") SEQ_CONST)))),6,49;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (SUBGOAL_THEN (parse_term "C = ln(&2 * pi) / &2") (fun th -> REWRITE_TAC [th])),6,50;
      (\(n:num).
           (real_sub:real->real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((real_mul:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((ln:real->real) ((real_of_num:num->real)2))))
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)2)))
            ((ln:real->real) ((real_of_num:num->real)(n:num))))
           ((real_of_num:num->real)(n:num)))))
           ((real_add:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real)
              ((real_add:real->real->real)
               ((real_of_num:num->real)(2 * (n:num)))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2)))
             ((ln:real->real) ((real_of_num:num->real)(2 * (n:num)))))
            ((real_of_num:num->real)(2 * (n:num))))
           ((real_sub:real->real->real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(2 * (n:num) + 1))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)2)))
            ((ln:real->real)
            ((real_of_num:num->real)(2 * (n:num) + 1))))
           ((real_of_num:num->real)(2 * (n:num) + 1))))) tends_num_real
      (real_sub:real->real->real)
      ((ln:real->real)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2)))
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       (C:real))
      ((real_add:real->real->real) (C:real) (C:real)))
      ==> (\(n:num).
               (real_sub:real->real->real)
               ((ln:real->real)
               ((real_of_num:num->real)((FACT:num->num) (n:num))))
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)2)))
                ((ln:real->real) ((real_of_num:num->real)(n:num))))
               ((real_of_num:num->real)(n:num)))) tends_num_real
          (real_div:real->real->real)
          ((ln:real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (pi:real)))
          ((real_of_num:num->real)2) [51]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun th -> then_ (POP_ASSUM MP_TAC) (ASSUME_TAC th))),4,5;
      (\(n:num).
           (real_sub:real->real->real)
           ((\(n:num).
                 (real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)4)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((ln:real->real) ((real_of_num:num->real)2))))
                 ((real_sub:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)4)
                  ((ln:real->real)
                  ((real_of_num:num->real)((FACT:num->num) (n:num)))))
                 ((real_add:real->real->real)
                  ((ln:real->real)
                  ((real_of_num:num->real)((FACT:num->num)
                                          (2 * (n:num)))))
                 ((ln:real->real)
                 ((real_of_num:num->real)((FACT:num->num)
                                         (2 * (n:num) + 1)))))))
           (n:num))
           ((\(n:num).
                 (real_sub:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)4)
                 ((real_sub:real->real->real)
                  ((ln:real->real)
                  ((real_of_num:num->real)((FACT:num->num) (n:num))))
                 ((real_sub:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_add:real->real->real)
                    ((real_of_num:num->real)(n:num))
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)1)
                   ((real_of_num:num->real)2)))
                  ((ln:real->real) ((real_of_num:num->real)(n:num))))
                 ((real_of_num:num->real)(n:num)))))
                 ((real_add:real->real->real)
                  ((real_sub:real->real->real)
                   ((ln:real->real)
                   ((real_of_num:num->real)((FACT:num->num)
                                           (2 * (n:num)))))
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_add:real->real->real)
                     ((real_of_num:num->real)(2 * (n:num)))
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_of_num:num->real)2)))
                   ((ln:real->real)
                   ((real_of_num:num->real)(2 * (n:num)))))
                  ((real_of_num:num->real)(2 * (n:num)))))
                 ((real_sub:real->real->real)
                  ((ln:real->real)
                  ((real_of_num:num->real)((FACT:num->num)
                                          (2 * (n:num) + 1))))
                 ((real_sub:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_add:real->real->real)
                    ((real_of_num:num->real)(2 * (n:num) + 1))
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)1)
                   ((real_of_num:num->real)2)))
                  ((ln:real->real)
                  ((real_of_num:num->real)(2 * (n:num) + 1))))
                 ((real_of_num:num->real)(2 * (n:num) + 1))))))
           (n:num))) tends_num_real
      (real_sub:real->real->real)
      ((ln:real->real)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2)))
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       (C:real))
      ((real_add:real->real->real) (C:real) (C:real)))
      ==> (\(n:num).
               (real_sub:real->real->real)
               ((ln:real->real)
               ((real_of_num:num->real)((FACT:num->num) (n:num))))
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)2)))
                ((ln:real->real) ((real_of_num:num->real)(n:num))))
               ((real_of_num:num->real)(n:num)))) tends_num_real
          (real_div:real->real->real)
          ((ln:real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (pi:real)))
          ((real_of_num:num->real)2) [52]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [ARITH_RULE
     (parse_term
        "(a + &4 * x - (y + z)) - (&4 * (x - b) - ((y - c) + (z - d))) =\n    (a + &4 * b) - (c + d)")])),4,51;
      (\(n:num).
           (real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((ln:real->real) ((real_of_num:num->real)2))))
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((ln:real->real)
            ((real_of_num:num->real)((FACT:num->num) (n:num)))))
           ((real_add:real->real->real)
            ((ln:real->real)
            ((real_of_num:num->real)((FACT:num->num) (2 * (n:num)))))
           ((ln:real->real)
           ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))))) tends_num_real
      (ln:real->real)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2)) /\
      (\(n:num).
           (real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_sub:real->real->real)
            ((ln:real->real)
            ((real_of_num:num->real)((FACT:num->num) (n:num))))
           ((real_sub:real->real->real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)2)))
            ((ln:real->real) ((real_of_num:num->real)(n:num))))
           ((real_of_num:num->real)(n:num)))))
           ((real_add:real->real->real)
            ((real_sub:real->real->real)
             ((ln:real->real)
             ((real_of_num:num->real)((FACT:num->num) (2 * (n:num)))))
            ((real_sub:real->real->real)
             ((real_mul:real->real->real)
              ((real_add:real->real->real)
               ((real_of_num:num->real)(2 * (n:num)))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2)))
             ((ln:real->real) ((real_of_num:num->real)(2 * (n:num)))))
            ((real_of_num:num->real)(2 * (n:num)))))
           ((real_sub:real->real->real)
            ((ln:real->real)
            ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
           ((real_sub:real->real->real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(2 * (n:num) + 1))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)2)))
            ((ln:real->real)
            ((real_of_num:num->real)(2 * (n:num) + 1))))
           ((real_of_num:num->real)(2 * (n:num) + 1)))))) tends_num_real
      (real_sub:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)4) (C:real))
      ((real_add:real->real->real) (C:real) (C:real))
      ==> (\(n:num).
               (real_sub:real->real->real)
               ((ln:real->real)
               ((real_of_num:num->real)((FACT:num->num) (n:num))))
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)2)))
                ((ln:real->real) ((real_of_num:num->real)(n:num))))
               ((real_of_num:num->real)(n:num)))) tends_num_real
          (real_div:real->real->real)
          ((ln:real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (pi:real)))
          ((real_of_num:num->real)2) [53]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SEQ_SUB))),4,52;
      (\(n:num).
           (real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((ln:real->real) ((real_of_num:num->real)2))))
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((ln:real->real)
            ((real_of_num:num->real)((FACT:num->num) (n:num)))))
           ((real_add:real->real->real)
            ((ln:real->real)
            ((real_of_num:num->real)((FACT:num->num) (2 * (n:num)))))
           ((ln:real->real)
           ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))))) tends_num_real
      (ln:real->real)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2))
      ==> (\(n:num).
               (real_sub:real->real->real)
               ((\(n:num).
                     (real_mul:real->real->real)
                     ((real_of_num:num->real)4)
                     ((real_sub:real->real->real)
                      ((ln:real->real)
                      ((real_of_num:num->real)((FACT:num->num) (n:num))))
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_add:real->real->real)
                        ((real_of_num:num->real)(n:num))
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)1)
                       ((real_of_num:num->real)2)))
                      ((ln:real->real)
                      ((real_of_num:num->real)(n:num))))
                     ((real_of_num:num->real)(n:num)))))
               (n:num))
               ((\(n:num).
                     (real_add:real->real->real)
                     ((real_sub:real->real->real)
                      ((ln:real->real)
                      ((real_of_num:num->real)((FACT:num->num)
                                              (2 * (n:num)))))
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_add:real->real->real)
                        ((real_of_num:num->real)(2 * (n:num)))
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)1)
                       ((real_of_num:num->real)2)))
                      ((ln:real->real)
                      ((real_of_num:num->real)(2 * (n:num)))))
                     ((real_of_num:num->real)(2 * (n:num)))))
                     ((real_sub:real->real->real)
                      ((ln:real->real)
                      ((real_of_num:num->real)((FACT:num->num)
                                              (2 * (n:num) + 1))))
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_add:real->real->real)
                        ((real_of_num:num->real)(2 * (n:num) + 1))
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)1)
                       ((real_of_num:num->real)2)))
                      ((ln:real->real)
                      ((real_of_num:num->real)(2 * (n:num) + 1))))
                     ((real_of_num:num->real)(2 * (n:num) + 1)))))
               (n:num))) tends_num_real
          (real_sub:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          (C:real))
          ((real_add:real->real->real) (C:real) (C:real))
      ==> (\(n:num).
               (real_sub:real->real->real)
               ((ln:real->real)
               ((real_of_num:num->real)((FACT:num->num) (n:num))))
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)2)))
                ((ln:real->real) ((real_of_num:num->real)(n:num))))
               ((real_of_num:num->real)(n:num)))) tends_num_real
          (real_div:real->real->real)
          ((ln:real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (pi:real)))
          ((real_of_num:num->real)2) [54]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IMP_IMP])),4,53;
      (\(n:num).
           (real_sub:real->real->real)
           ((\(n:num).
                 (real_mul:real->real->real) ((real_of_num:num->real)4)
                 ((real_sub:real->real->real)
                  ((ln:real->real)
                  ((real_of_num:num->real)((FACT:num->num) (n:num))))
                 ((real_sub:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_add:real->real->real)
                    ((real_of_num:num->real)(n:num))
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)1)
                   ((real_of_num:num->real)2)))
                  ((ln:real->real) ((real_of_num:num->real)(n:num))))
                 ((real_of_num:num->real)(n:num)))))
           (n:num))
           ((\(n:num).
                 (real_add:real->real->real)
                 ((real_sub:real->real->real)
                  ((ln:real->real)
                  ((real_of_num:num->real)((FACT:num->num)
                                          (2 * (n:num)))))
                 ((real_sub:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_add:real->real->real)
                    ((real_of_num:num->real)(2 * (n:num)))
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)1)
                   ((real_of_num:num->real)2)))
                  ((ln:real->real)
                  ((real_of_num:num->real)(2 * (n:num)))))
                 ((real_of_num:num->real)(2 * (n:num)))))
                 ((real_sub:real->real->real)
                  ((ln:real->real)
                  ((real_of_num:num->real)((FACT:num->num)
                                          (2 * (n:num) + 1))))
                 ((real_sub:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_add:real->real->real)
                    ((real_of_num:num->real)(2 * (n:num) + 1))
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)1)
                   ((real_of_num:num->real)2)))
                  ((ln:real->real)
                  ((real_of_num:num->real)(2 * (n:num) + 1))))
                 ((real_of_num:num->real)(2 * (n:num) + 1)))))
           (n:num))) tends_num_real
      (real_sub:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)4) (C:real))
      ((real_add:real->real->real) (C:real) (C:real))
      ==> (\(n:num).
               (real_sub:real->real->real)
               ((ln:real->real)
               ((real_of_num:num->real)((FACT:num->num) (n:num))))
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)2)))
                ((ln:real->real) ((real_of_num:num->real)(n:num))))
               ((real_of_num:num->real)(n:num)))) tends_num_real
          (real_div:real->real->real)
          ((ln:real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (pi:real)))
          ((real_of_num:num->real)2) [55]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (MP_TAC LN_WALLIS)),4,54;
      (\(n:num).
           (real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_sub:real->real->real)
            ((ln:real->real)
            ((real_of_num:num->real)((FACT:num->num) (n:num))))
           ((real_sub:real->real->real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)2)))
            ((ln:real->real) ((real_of_num:num->real)(n:num))))
           ((real_of_num:num->real)(n:num))))) tends_num_real
      (real_mul:real->real->real) ((real_of_num:num->real)4) (C:real) /\
      (\(n:num).
           (real_add:real->real->real)
           ((real_sub:real->real->real)
            ((ln:real->real)
            ((real_of_num:num->real)((FACT:num->num) (2 * (n:num)))))
           ((real_sub:real->real->real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(2 * (n:num)))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)2)))
            ((ln:real->real) ((real_of_num:num->real)(2 * (n:num)))))
           ((real_of_num:num->real)(2 * (n:num)))))
           ((real_sub:real->real->real)
            ((ln:real->real)
            ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
           ((real_sub:real->real->real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(2 * (n:num) + 1))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)2)))
            ((ln:real->real)
            ((real_of_num:num->real)(2 * (n:num) + 1))))
           ((real_of_num:num->real)(2 * (n:num) + 1))))) tends_num_real
      (real_add:real->real->real) (C:real) (C:real)
      ==> (\(n:num).
               (real_sub:real->real->real)
               ((ln:real->real)
               ((real_of_num:num->real)((FACT:num->num) (n:num))))
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)2)))
                ((ln:real->real) ((real_of_num:num->real)(n:num))))
               ((real_of_num:num->real)(n:num)))) tends_num_real
          (real_div:real->real->real)
          ((ln:real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (pi:real)))
          ((real_of_num:num->real)2) [56]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SEQ_SUB))),4,55;
      (\(n:num).
           (real_mul:real->real->real)
           ((\(x:num). (real_of_num:num->real)4) (n:num))
           ((\(x:num).
                 (real_sub:real->real->real)
                 ((ln:real->real)
                 ((real_of_num:num->real)((FACT:num->num) (x:num))))
                 ((real_sub:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_add:real->real->real)
                    ((real_of_num:num->real)(x:num))
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)1)
                   ((real_of_num:num->real)2)))
                  ((ln:real->real) ((real_of_num:num->real)(x:num))))
                 ((real_of_num:num->real)(x:num))))
           (n:num))) tends_num_real
      (real_mul:real->real->real) ((real_of_num:num->real)4) (C:real)
      ==> (\(n:num).
               (real_add:real->real->real)
               ((\(n:num).
                     (real_sub:real->real->real)
                     ((ln:real->real)
                     ((real_of_num:num->real)((FACT:num->num)
                                             (2 * (n:num)))))
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_add:real->real->real)
                        ((real_of_num:num->real)(2 * (n:num)))
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)1)
                       ((real_of_num:num->real)2)))
                      ((ln:real->real)
                      ((real_of_num:num->real)(2 * (n:num)))))
                     ((real_of_num:num->real)(2 * (n:num)))))
               (n:num))
               ((\(n:num).
                     (real_sub:real->real->real)
                     ((ln:real->real)
                     ((real_of_num:num->real)((FACT:num->num)
                                             (2 * (n:num) + 1))))
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_add:real->real->real)
                        ((real_of_num:num->real)(2 * (n:num) + 1))
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)1)
                       ((real_of_num:num->real)2)))
                      ((ln:real->real)
                      ((real_of_num:num->real)(2 * (n:num) + 1))))
                     ((real_of_num:num->real)(2 * (n:num) + 1))))
               (n:num))) tends_num_real
          (real_add:real->real->real) (C:real) (C:real)
      ==> (\(n:num).
               (real_sub:real->real->real)
               ((ln:real->real)
               ((real_of_num:num->real)((FACT:num->num) (n:num))))
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)2)))
                ((ln:real->real) ((real_of_num:num->real)(n:num))))
               ((real_of_num:num->real)(n:num)))) tends_num_real
          (real_div:real->real->real)
          ((ln:real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (pi:real)))
          ((real_of_num:num->real)2) [57]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IMP_IMP])),4,56;
      (\(n:num).
           (real_add:real->real->real)
           ((\(n:num).
                 (real_sub:real->real->real)
                 ((ln:real->real)
                 ((real_of_num:num->real)((FACT:num->num)
                                         (2 * (n:num)))))
                 ((real_sub:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_add:real->real->real)
                    ((real_of_num:num->real)(2 * (n:num)))
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)1)
                   ((real_of_num:num->real)2)))
                  ((ln:real->real)
                  ((real_of_num:num->real)(2 * (n:num)))))
                 ((real_of_num:num->real)(2 * (n:num)))))
           (n:num))
           ((\(n:num).
                 (real_sub:real->real->real)
                 ((ln:real->real)
                 ((real_of_num:num->real)((FACT:num->num)
                                         (2 * (n:num) + 1))))
                 ((real_sub:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_add:real->real->real)
                    ((real_of_num:num->real)(2 * (n:num) + 1))
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)1)
                   ((real_of_num:num->real)2)))
                  ((ln:real->real)
                  ((real_of_num:num->real)(2 * (n:num) + 1))))
                 ((real_of_num:num->real)(2 * (n:num) + 1))))
           (n:num))) tends_num_real
      (real_add:real->real->real) (C:real) (C:real)
      ==> (\(n:num).
               (real_sub:real->real->real)
               ((ln:real->real)
               ((real_of_num:num->real)((FACT:num->num) (n:num))))
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)2)))
                ((ln:real->real) ((real_of_num:num->real)(n:num))))
               ((real_of_num:num->real)(n:num)))) tends_num_real
          (real_div:real->real->real)
          ((ln:real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (pi:real)))
          ((real_of_num:num->real)2) [58] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (MATCH_MP SEQ_MUL))
     (CONJ (SPEC (parse_term "&4") SEQ_CONST))))),4,57;
      (\(n:num).
           (real_sub:real->real->real)
           ((ln:real->real)
           ((real_of_num:num->real)((FACT:num->num) (2 * (n:num)))))
           ((real_sub:real->real->real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(2 * (n:num)))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)2)))
            ((ln:real->real) ((real_of_num:num->real)(2 * (n:num)))))
           ((real_of_num:num->real)(2 * (n:num))))) tends_num_real
      (C:real) /\
      (\(n:num).
           (real_sub:real->real->real)
           ((ln:real->real)
           ((real_of_num:num->real)((FACT:num->num) (2 * (n:num) + 1))))
           ((real_sub:real->real->real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(2 * (n:num) + 1))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)2)))
            ((ln:real->real)
            ((real_of_num:num->real)(2 * (n:num) + 1))))
           ((real_of_num:num->real)(2 * (n:num) + 1)))) tends_num_real
      (C:real)
      ==> (\(n:num).
               (real_sub:real->real->real)
               ((ln:real->real)
               ((real_of_num:num->real)((FACT:num->num) (n:num))))
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)2)))
                ((ln:real->real) ((real_of_num:num->real)(n:num))))
               ((real_of_num:num->real)(n:num)))) tends_num_real
          (real_div:real->real->real)
          ((ln:real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (pi:real)))
          ((real_of_num:num->real)2) [59]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SEQ_ADD))),4,58;
      (~(2 = 0)
       ==> (\(n:num).
                (\(x:num).
                     (real_sub:real->real->real)
                     ((ln:real->real)
                     ((real_of_num:num->real)((FACT:num->num) (x:num))))
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_add:real->real->real)
                        ((real_of_num:num->real)(x:num))
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)1)
                       ((real_of_num:num->real)2)))
                      ((ln:real->real)
                      ((real_of_num:num->real)(x:num))))
                     ((real_of_num:num->real)(x:num))))
                (2 * (n:num) + 0)) tends_num_real
           (C:real))
      ==> (~(2 = 0)
           ==> (\(n:num).
                    (\(x:num).
                         (real_sub:real->real->real)
                         ((ln:real->real)
                         ((real_of_num:num->real)((FACT:num->num)
                                                 (x:num))))
                         ((real_sub:real->real->real)
                          ((real_mul:real->real->real)
                           ((real_add:real->real->real)
                            ((real_of_num:num->real)(x:num))
                           ((real_div:real->real->real)
                            ((real_of_num:num->real)1)
                           ((real_of_num:num->real)2)))
                          ((ln:real->real)
                          ((real_of_num:num->real)(x:num))))
                         ((real_of_num:num->real)(x:num))))
                    (2 * (n:num) + 1)) tends_num_real
               (C:real))
      ==> (\(n:num).
               (real_sub:real->real->real)
               ((ln:real->real)
               ((real_of_num:num->real)((FACT:num->num) (n:num))))
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)2)))
                ((ln:real->real) ((real_of_num:num->real)(n:num))))
               ((real_of_num:num->real)(n:num)))) tends_num_real
          (real_div:real->real->real)
          ((ln:real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (pi:real)))
          ((real_of_num:num->real)2) [60]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH; ADD_CLAUSES; IMP_IMP])),4,59;
      (~(2 = 0)
       ==> (\(n:num).
                (\(x:num).
                     (real_sub:real->real->real)
                     ((ln:real->real)
                     ((real_of_num:num->real)((FACT:num->num) (x:num))))
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_add:real->real->real)
                        ((real_of_num:num->real)(x:num))
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)1)
                       ((real_of_num:num->real)2)))
                      ((ln:real->real)
                      ((real_of_num:num->real)(x:num))))
                     ((real_of_num:num->real)(x:num))))
                (2 * (n:num) + 1)) tends_num_real
           (C:real))
      ==> (\(n:num).
               (real_sub:real->real->real)
               ((ln:real->real)
               ((real_of_num:num->real)((FACT:num->num) (n:num))))
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)2)))
                ((ln:real->real) ((real_of_num:num->real)(n:num))))
               ((real_of_num:num->real)(n:num)))) tends_num_real
          (real_div:real->real->real)
          ((ln:real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (pi:real)))
          ((real_of_num:num->real)2) [61] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPECL [parse_term "2"; parse_term "0"]))
     (MATCH_MP SEQ_SUBSEQ)))),4,60;
    qed by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPECL [parse_term "2"; parse_term "1"]))
     (MATCH_MP SEQ_SUBSEQ))),4,61;
    (\(x:num). (stirling:num->real) (x:num)) tends_num_real (C:real)
    ==> (\(n:num).
             (real_sub:real->real->real)
             ((ln:real->real)
             ((real_of_num:num->real)((FACT:num->num) (n:num))))
             ((real_sub:real->real->real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)2)))
              ((ln:real->real) ((real_of_num:num->real)(n:num))))
             ((real_of_num:num->real)(n:num)))) tends_num_real
        (real_div:real->real->real)
        ((ln:real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (pi:real)))
        ((real_of_num:num->real)2) [62]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [stirling]),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC (funpow 2 LAND_CONV) [GSYM ETA_AX]),62;
  (\(n:num).
       (real_sub:real->real->real)
       ((ln:real->real)
       ((real_of_num:num->real)((FACT:num->num) (n:num))))
       ((real_sub:real->real->real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)2)))
        ((ln:real->real) ((real_of_num:num->real)(n:num))))
       ((real_of_num:num->real)(n:num)))) tends_num_real
  (real_div:real->real->real)
  ((ln:real->real)
  ((real_mul:real->real->real) ((real_of_num:num->real)2) (pi:real)))
  ((real_of_num:num->real)2) [63]
    by MIZ3_HOL_BRANCHES [] 1 (X_CHOOSE_THEN (parse_term "C:real") MP_TAC STIRLING_CONVERGES),2;
  (\(n:num).
       (real_sub:real->real->real)
       ((ln:real->real)
       ((real_of_num:num->real)((FACT:num->num) (n:num))))
       ((real_sub:real->real->real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)2)))
        ((ln:real->real) ((real_of_num:num->real)(n:num))))
       ((real_of_num:num->real)(n:num)))) tends_num_real
  (real_div:real->real->real)
  ((ln:real->real)
  ((real_mul:real->real->real) ((real_of_num:num->real)2) (pi:real)))
  ((real_of_num:num->real)2) /\
  (\(n:num).
       (real_div:real->real->real)
       ((ln:real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       (pi:real)))
       ((real_of_num:num->real)2)) tends_num_real
  (real_div:real->real->real)
  ((ln:real->real)
  ((real_mul:real->real->real) ((real_of_num:num->real)2) (pi:real)))
  ((real_of_num:num->real)2) [64]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SEQ_CONST]),63;
  (\(n:num).
       (real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((ln:real->real)
        ((real_of_num:num->real)((FACT:num->num) (n:num))))
       ((real_sub:real->real->real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)2)))
        ((ln:real->real) ((real_of_num:num->real)(n:num))))
       ((real_of_num:num->real)(n:num))))
       ((real_div:real->real->real)
        ((ln:real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (pi:real)))
       ((real_of_num:num->real)2))) tends_num_real
  (real_sub:real->real->real)
  ((real_div:real->real->real)
   ((ln:real->real)
   ((real_mul:real->real->real) ((real_of_num:num->real)2) (pi:real)))
  ((real_of_num:num->real)2))
  ((real_div:real->real->real)
   ((ln:real->real)
   ((real_mul:real->real->real) ((real_of_num:num->real)2) (pi:real)))
  ((real_of_num:num->real)2)) [65]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SEQ_SUB),64;
  (\(n:num).
       (real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((ln:real->real)
        ((real_of_num:num->real)((FACT:num->num) (n:num))))
       ((real_sub:real->real->real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)2)))
        ((ln:real->real) ((real_of_num:num->real)(n:num))))
       ((real_of_num:num->real)(n:num))))
       ((real_div:real->real->real)
        ((ln:real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (pi:real)))
       ((real_of_num:num->real)2))) tends_num_real
  (real_of_num:num->real)0 [66]
    by MIZ3_HOL_BRANCHES [] 1 (SUBST1_TAC (SYM (SPEC (parse_term "ln(&2 * pi) / &2") REAL_SUB_REFL))),65;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ARITH (parse_term "a - (b - c + d) = (a - (b - c)) - d")]),66;
|miz}));;

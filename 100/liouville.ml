(* ========================================================================= *)
(* Liouville approximation theorem.                                          *)
(* ========================================================================= *)

needs "Library/floor.ml";;
needs "Library/poly.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition of algebraic and transcendental.                               *)
(* ------------------------------------------------------------------------- *)

let algebraic = new_definition
 `algebraic(x) <=> ?p. ALL integer p /\ ~(poly p = poly []) /\ poly p x = &0`;;

let transcendental = new_definition
 `transcendental(x) <=> ~(algebraic x)`;;

(* ------------------------------------------------------------------------- *)
(* Some trivialities.                                                        *)
(* ------------------------------------------------------------------------- *)

let REAL_INTEGER_EQ_0 = Miz3_inline.prove
 (`!x. integer x /\ abs(x) < &1 ==> x = &0`,
  ("@binding:100/liouville.ml:22:4:REAL_INTEGER_EQ_0:0", {miz|!(x:real).
    (integer:real->bool) (x:real) /\
    (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_of_num:num->real)1)
    ==> (x:real) = (real_of_num:num->real)0 [1] by MESON_TAC [REAL_ABS_INTEGER_LEMMA; REAL_NOT_LE];
|miz}));;

let FACT_LE_REFL = Miz3_inline.prove
 (`!n. n <= FACT n`,
  ("@binding:100/liouville.ml:26:4:FACT_LE_REFL:0", {miz|!(n:num). (n:num) <= (FACT:num->num) (n:num) [1]
proof
  0 <= (FACT:num->num) 0 [2] by REWRITE_TAC [FACT; ARITH];
  !(n:num).
      (n:num) <= (FACT:num->num) (n:num)
      ==> (SUC:num->num) (n:num) <=
          (FACT:num->num) ((SUC:num->num) (n:num)) [3]
  proof
    let n be num;
    assume (n:num) <= (FACT:num->num) (n:num) [4];
    (SUC:num->num) (n:num) * 1 <=
    (SUC:num->num) (n:num) * (FACT:num->num) (n:num) [5] by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC
  [LE_MULT_LCANCEL;
  NOT_SUC;
  FACT_LT;
  ARITH_RULE (parse_term "1 <= n <=> 0 < n")]),4;
    (SUC:num->num) (n:num) <=
    (SUC:num->num) (n:num) * (FACT:num->num) (n:num) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "x * 1 <= a ==> x <= a"))),4,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FACT; ARITH]),4,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let EXP_LE_REFL = Miz3_inline.prove
 (`!a. 1 < a ==> !n. n <= a EXP n`,
  ("@binding:100/liouville.ml:33:4:EXP_LE_REFL:0", {miz|!(a:num). 1 < (a:num) ==> (!(n:num). (n:num) <= (a:num) EXP (n:num)) [1]
proof
  let a be num;
  1 < (a:num) ==> (!(n:num). (n:num) <= (a:num) EXP (n:num)) [2]
  proof
    assume 1 < (a:num) [3];
    0 <= (a:num) EXP 0 [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [EXP; ARITH]),3;
    !(n:num).
        (n:num) <= (a:num) EXP (n:num)
        ==> (SUC:num->num) (n:num) <=
            (a:num) EXP (SUC:num->num) (n:num) [5]
    proof
      let n be num;
      assume (n:num) <= (a:num) EXP (n:num) [6];
      1 < (a:num) ==> 1 < (a:num) /\ ~((a:num) = 0 /\ ~((n:num) = 0)) [7]
        from ARITH_TAC;
      1 < (a:num) /\ ~((a:num) = 0 /\ ~((n:num) = 0)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,7;
      1 * (a:num) EXP (n:num) < (a:num) * (a:num) EXP (n:num) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LT_MULT_RCANCEL; EXP_EQ_0]),3,8;
      (SUC:num->num) (n:num) <= (a:num) * (a:num) EXP (n:num) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (ARITH_RULE (parse_term "n <= x ==> 1 * x < y ==> SUC n <= y"))))),3,6,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXP; ARITH]),3,6,10;
  qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,4,5;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Inequality variant of mean value theorem.                                 *)
(* ------------------------------------------------------------------------- *)

let MVT_INEQ = Miz3_inline.prove
 (`!f f' a d M.
        &0 < M /\ &0 < d /\
        (!x. abs(x - a) <= d ==> (f diffl f'(x)) x /\ abs(f' x) < M)
        ==> !x. abs(x - a) <= d ==> abs(f x - f a) < M * d`,
  ("@binding:100/liouville.ml:45:4:MVT_INEQ:0", {miz|!(f:real->real) (f':real->real) (a:real) (d:real) (M:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (M:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
    (!(x:real).
         (real_le:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (x:real) (a:real)))
         (d:real)
         ==> ((f:real->real) diffl (f':real->real) (x:real)) (x:real) /\
             (real_lt:real->real->bool)
             ((real_abs:real->real) ((f':real->real) (x:real)))
             (M:real))
    ==> (!(x:real).
             (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (a:real)))
             (d:real)
             ==> (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) ((f:real->real) (x:real))
                 ((f:real->real) (a:real))))
                 ((real_mul:real->real->real) (M:real) (d:real))) [1]
proof
  !(f':real->real) (f:real->real) (x:real) (a:real) (M:real) 
      (d:real).
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (x:real) (a:real)))
      (d:real)
      ==> (!(x:real).
               (real_le:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real) (a:real)))
               (d:real)
               ==> (real_lt:real->real->bool)
                   ((real_abs:real->real) ((f':real->real) (x:real)))
                   (M:real))
      ==> (!(x:real).
               (real_le:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real) (a:real)))
               (d:real)
               ==> ((f:real->real) diffl (f':real->real) (x:real))
                   (x:real))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (d:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (M:real)
      ==> (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) ((f:real->real) (x:real))
          ((f:real->real) (a:real))))
          ((real_mul:real->real->real) (M:real) (d:real)) [2]
  proof
    let f' f be real->real;
    let x a M d be real;
    assume (real_le:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (x:real) (a:real)))
           (d:real) [3];
    assume !(x:real).
               (real_le:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real) (a:real)))
               (d:real)
               ==> (real_lt:real->real->bool)
                   ((real_abs:real->real) ((f':real->real) (x:real)))
                   (M:real) [4];
    assume !(x:real).
               (real_le:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real) (a:real)))
               (d:real)
               ==> ((f:real->real) diffl (f':real->real) (x:real))
                   (x:real) [5];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (d:real) [6];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (M:real) [7];
    (x:real) = (a:real)
    ==> (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((f:real->real) (x:real))
        ((f:real->real) (a:real))))
        ((real_mul:real->real->real) (M:real) (d:real)) [8]
    proof
      assume (x:real) = (a:real) [9];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_SUB_REFL; REAL_ABS_NUM; REAL_LT_MUL]),7,6,5,4,3,9;
    (real_lt:real->real->bool) (x:real) (a:real)
    ==> (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((f:real->real) (x:real))
        ((f:real->real) (a:real))))
        ((real_mul:real->real->real) (M:real) (d:real)) [10]
    proof
      assume (real_lt:real->real->bool) (x:real) (a:real) [11];
      !(z:real).
          (real_sub:real->real->real) ((f:real->real) (a:real))
          ((f:real->real) (x:real)) =
          (real_mul:real->real->real)
          ((real_sub:real->real->real) (a:real) (x:real))
          ((f':real->real) (z:real))
          ==> (real_lt:real->real->bool) (z:real) (a:real)
          ==> (real_lt:real->real->bool) (x:real) (z:real)
          ==> (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) ((f:real->real) (x:real))
              ((f:real->real) (a:real))))
              ((real_mul:real->real->real) (M:real) (d:real)) [12]
      proof
        let z be real;
        assume (real_sub:real->real->real) ((f:real->real) (a:real))
               ((f:real->real) (x:real)) =
               (real_mul:real->real->real)
               ((real_sub:real->real->real) (a:real) (x:real))
               ((f':real->real) (z:real)) [13];
        assume (real_lt:real->real->bool) (z:real) (a:real) [14];
        assume (real_lt:real->real->bool) (x:real) (z:real) [15];
        (real_sub:real->real->real) ((f:real->real) (a:real))
        ((f:real->real) (x:real)) =
        (real_mul:real->real->real)
        ((real_sub:real->real->real) (a:real) (x:real))
        ((f':real->real) (z:real)) /\
        (real_lt:real->real->bool) (z:real) (a:real) /\
        (real_lt:real->real->bool) (x:real) (z:real) /\
        (real_lt:real->real->bool) (x:real) (a:real) /\
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (x:real) (a:real)))
        (d:real) /\
        (!(x:real).
             (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (a:real)))
             (d:real)
             ==> (real_lt:real->real->bool)
                 ((real_abs:real->real) ((f':real->real) (x:real)))
                 (M:real)) /\
        (!(x:real).
             (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (a:real)))
             (d:real)
             ==> ((f:real->real) diffl (f':real->real) (x:real))
                 (x:real)) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (M:real)
        ==> (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (a:real) (x:real)))
            (d:real) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_abs:real->real) ((f':real->real) (z:real))) [16]
          from REAL_ARITH_TAC;
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (a:real) (x:real)))
        (d:real) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_abs:real->real) ((f':real->real) (z:real))) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),7,6,5,4,3,11,15,14,13,16;
        (real_sub:real->real->real) ((f:real->real) (a:real))
        ((f:real->real) (x:real)) =
        (real_mul:real->real->real)
        ((real_sub:real->real->real) (a:real) (x:real))
        ((f':real->real) (z:real)) /\
        (real_lt:real->real->bool) (z:real) (a:real) /\
        (real_lt:real->real->bool) (x:real) (z:real) /\
        (real_lt:real->real->bool) (x:real) (a:real) /\
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (x:real) (a:real)))
        (d:real) /\
        (!(x:real).
             (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (a:real)))
             (d:real)
             ==> ((f:real->real) diffl (f':real->real) (x:real))
                 (x:real)) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (M:real)
        ==> (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (z:real) (a:real)))
            (d:real) [18] from REAL_ARITH_TAC;
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (z:real) (a:real)))
        (d:real) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),7,6,5,3,11,15,14,13,18;
        (real_le:real->real->bool)
        ((real_mul:real->real->real)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (a:real) (x:real)))
        ((real_abs:real->real) ((f':real->real) (z:real))))
        ((real_mul:real->real->real) (d:real)
        ((real_abs:real->real) ((f':real->real) (z:real)))) /\
        (real_lt:real->real->bool)
        ((real_mul:real->real->real) (d:real)
        ((real_abs:real->real) ((f':real->real) (z:real))))
        ((real_mul:real->real->real) (d:real) (M:real)) [20] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (thenl_ CONJ_TAC
  [MATCH_MP_TAC REAL_LE_RMUL;
  then_ (then_ (MATCH_MP_TAC REAL_LT_LMUL) (ASM_REWRITE_TAC []))
    (FIRST_X_ASSUM MATCH_MP_TAC)]),7,6,5,4,3,11,15,14,13,17,19;
        ?(y:real).
            (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (a:real) (x:real)))
            ((real_abs:real->real) ((f':real->real) (z:real))))
            (y:real) /\
            (real_lt:real->real->bool) (y:real)
            ((real_mul:real->real->real) (d:real) (M:real)) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "d * abs(f'(z:real))")),7,6,5,4,3,11,15,14,13,20;
        (real_lt:real->real->bool)
        ((real_mul:real->real->real)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (a:real) (x:real)))
        ((real_abs:real->real) ((f':real->real) (z:real))))
        ((real_mul:real->real->real) (d:real) (M:real)) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),7,6,5,4,3,11,15,14,13,21;
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((f:real->real) (a:real))
        ((f:real->real) (x:real))))
        ((real_mul:real->real->real) (d:real) (M:real)) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ABS_MUL]),7,6,5,4,3,11,15,14,13,22;
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((f:real->real) (a:real))
        ((f:real->real) (x:real))))
        ((real_mul:real->real->real) (M:real) (d:real)) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),7,6,5,4,3,11,15,14,13,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ABS_SUB]),7,6,5,4,3,11,15,14,13,24;
      (?(z:real).
           (real_lt:real->real->bool) (x:real) (z:real) /\
           (real_lt:real->real->bool) (z:real) (a:real) /\
           (real_sub:real->real->real) ((f:real->real) (a:real))
           ((f:real->real) (x:real)) =
           (real_mul:real->real->real)
           ((real_sub:real->real->real) (a:real) (x:real))
           ((f':real->real) (z:real)))
      ==> (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) ((f:real->real) (x:real))
          ((f:real->real) (a:real))))
          ((real_mul:real->real->real) (M:real) (d:real)) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,3,11,12;
      ((real_lt:real->real->bool) (x:real) (a:real) /\
       (!(x':real).
            (real_le:real->real->bool) (x:real) (x':real) /\
            (real_le:real->real->bool) (x':real) (a:real)
            ==> ((f:real->real) diffl (f':real->real) (x':real))
                (x':real))
       ==> (?(z:real).
                (real_lt:real->real->bool) (x:real) (z:real) /\
                (real_lt:real->real->bool) (z:real) (a:real) /\
                (real_sub:real->real->real) ((f:real->real) (a:real))
                ((f:real->real) (x:real)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (a:real) (x:real))
                ((f':real->real) (z:real))))
      ==> (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) ((f:real->real) (x:real))
          ((f:real->real) (a:real))))
          ((real_mul:real->real->real) (M:real) (d:real)) [26] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (thenl_ ANTS_TAC
  [then_
     (then_
        (then_ (then_ (ASM_REWRITE_TAC []) (REPEAT STRIP_TAC))
           (FIRST_X_ASSUM MATCH_MP_TAC))
        (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ)))) REAL_ARITH_TAC;
  ALL_TAC]),7,6,5,4,3,11,25;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "f:real->real";
     parse_term "f':real->real";
     parse_term "x:real";
     parse_term "a:real"] MVT_ALT)),7,6,5,4,3,11,26;
    (real_lt:real->real->bool) (a:real) (x:real)
    ==> (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((f:real->real) (x:real))
        ((f:real->real) (a:real))))
        ((real_mul:real->real->real) (M:real) (d:real)) [27]
    proof
      assume (real_lt:real->real->bool) (a:real) (x:real) [28];
      !(z:real).
          (real_sub:real->real->real) ((f:real->real) (x:real))
          ((f:real->real) (a:real)) =
          (real_mul:real->real->real)
          ((real_sub:real->real->real) (x:real) (a:real))
          ((f':real->real) (z:real))
          ==> (real_lt:real->real->bool) (z:real) (x:real)
          ==> (real_lt:real->real->bool) (a:real) (z:real)
          ==> (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) ((f:real->real) (x:real))
              ((f:real->real) (a:real))))
              ((real_mul:real->real->real) (M:real) (d:real)) [29]
      proof
        let z be real;
        assume (real_sub:real->real->real) ((f:real->real) (x:real))
               ((f:real->real) (a:real)) =
               (real_mul:real->real->real)
               ((real_sub:real->real->real) (x:real) (a:real))
               ((f':real->real) (z:real)) [30];
        assume (real_lt:real->real->bool) (z:real) (x:real) [31];
        assume (real_lt:real->real->bool) (a:real) (z:real) [32];
        (real_sub:real->real->real) ((f:real->real) (x:real))
        ((f:real->real) (a:real)) =
        (real_mul:real->real->real)
        ((real_sub:real->real->real) (x:real) (a:real))
        ((f':real->real) (z:real)) /\
        (real_lt:real->real->bool) (z:real) (x:real) /\
        (real_lt:real->real->bool) (a:real) (z:real) /\
        (real_lt:real->real->bool) (a:real) (x:real) /\
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (x:real) (a:real)))
        (d:real) /\
        (!(x:real).
             (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (a:real)))
             (d:real)
             ==> (real_lt:real->real->bool)
                 ((real_abs:real->real) ((f':real->real) (x:real)))
                 (M:real)) /\
        (!(x:real).
             (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (a:real)))
             (d:real)
             ==> ((f:real->real) diffl (f':real->real) (x:real))
                 (x:real)) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (M:real)
        ==> (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (x:real) (a:real)))
            (d:real) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_abs:real->real) ((f':real->real) (z:real))) [33]
          from REAL_ARITH_TAC;
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (x:real) (a:real)))
        (d:real) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_abs:real->real) ((f':real->real) (z:real))) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),7,6,5,4,3,28,32,31,30,33;
        (real_sub:real->real->real) ((f:real->real) (x:real))
        ((f:real->real) (a:real)) =
        (real_mul:real->real->real)
        ((real_sub:real->real->real) (x:real) (a:real))
        ((f':real->real) (z:real)) /\
        (real_lt:real->real->bool) (z:real) (x:real) /\
        (real_lt:real->real->bool) (a:real) (z:real) /\
        (real_lt:real->real->bool) (a:real) (x:real) /\
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (x:real) (a:real)))
        (d:real) /\
        (!(x:real).
             (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (a:real)))
             (d:real)
             ==> ((f:real->real) diffl (f':real->real) (x:real))
                 (x:real)) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (M:real)
        ==> (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (z:real) (a:real)))
            (d:real) [35] from REAL_ARITH_TAC;
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (z:real) (a:real)))
        (d:real) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),7,6,5,3,28,32,31,30,35;
        (real_le:real->real->bool)
        ((real_mul:real->real->real)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (x:real) (a:real)))
        ((real_abs:real->real) ((f':real->real) (z:real))))
        ((real_mul:real->real->real) (d:real)
        ((real_abs:real->real) ((f':real->real) (z:real)))) /\
        (real_lt:real->real->bool)
        ((real_mul:real->real->real) (d:real)
        ((real_abs:real->real) ((f':real->real) (z:real))))
        ((real_mul:real->real->real) (d:real) (M:real)) [37] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (thenl_ CONJ_TAC
  [MATCH_MP_TAC REAL_LE_RMUL;
  then_ (then_ (MATCH_MP_TAC REAL_LT_LMUL) (ASM_REWRITE_TAC []))
    (FIRST_X_ASSUM MATCH_MP_TAC)]),7,6,5,4,3,28,32,31,30,34,36;
        ?(y:real).
            (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (a:real)))
            ((real_abs:real->real) ((f':real->real) (z:real))))
            (y:real) /\
            (real_lt:real->real->bool) (y:real)
            ((real_mul:real->real->real) (d:real) (M:real)) [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "d * abs(f'(z:real))")),7,6,5,4,3,28,32,31,30,37;
        (real_lt:real->real->bool)
        ((real_mul:real->real->real)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (x:real) (a:real)))
        ((real_abs:real->real) ((f':real->real) (z:real))))
        ((real_mul:real->real->real) (d:real) (M:real)) [39]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),7,6,5,4,3,28,32,31,30,38;
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((f:real->real) (x:real))
        ((f:real->real) (a:real))))
        ((real_mul:real->real->real) (d:real) (M:real)) [40]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ABS_MUL]),7,6,5,4,3,28,32,31,30,39;
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((f:real->real) (x:real))
        ((f:real->real) (a:real))))
        ((real_mul:real->real->real) (M:real) (d:real)) [41]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),7,6,5,4,3,28,32,31,30,40;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),7,6,5,4,3,28,32,31,30,41;
      (?(z:real).
           (real_lt:real->real->bool) (a:real) (z:real) /\
           (real_lt:real->real->bool) (z:real) (x:real) /\
           (real_sub:real->real->real) ((f:real->real) (x:real))
           ((f:real->real) (a:real)) =
           (real_mul:real->real->real)
           ((real_sub:real->real->real) (x:real) (a:real))
           ((f':real->real) (z:real)))
      ==> (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) ((f:real->real) (x:real))
          ((f:real->real) (a:real))))
          ((real_mul:real->real->real) (M:real) (d:real)) [42]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,3,28,29;
      ((real_lt:real->real->bool) (a:real) (x:real) /\
       (!(x':real).
            (real_le:real->real->bool) (a:real) (x':real) /\
            (real_le:real->real->bool) (x':real) (x:real)
            ==> ((f:real->real) diffl (f':real->real) (x':real))
                (x':real))
       ==> (?(z:real).
                (real_lt:real->real->bool) (a:real) (z:real) /\
                (real_lt:real->real->bool) (z:real) (x:real) /\
                (real_sub:real->real->real) ((f:real->real) (x:real))
                ((f:real->real) (a:real)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (x:real) (a:real))
                ((f':real->real) (z:real))))
      ==> (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) ((f:real->real) (x:real))
          ((f:real->real) (a:real))))
          ((real_mul:real->real->real) (M:real) (d:real)) [43] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (thenl_ ANTS_TAC
  [then_
     (then_
        (then_ (then_ (ASM_REWRITE_TAC []) (REPEAT STRIP_TAC))
           (FIRST_X_ASSUM MATCH_MP_TAC))
        (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ)))) REAL_ARITH_TAC;
  ALL_TAC]),7,6,5,4,3,28,42;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "f:real->real";
     parse_term "f':real->real";
     parse_term "a:real";
     parse_term "x:real"] MVT_ALT)),7,6,5,4,3,28,43;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 3 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
  (REAL_ARITH (parse_term "x = a \\/ x < a \\/ a < x"))),7,6,5,4,3,8,10,27;
  !(f:real->real) (f':real->real) (a:real) (d:real) (M:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (M:real) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
      (!(x:real).
           (real_le:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (x:real) (a:real)))
           (d:real)
           ==> ((f:real->real) diffl (f':real->real) (x:real)) (x:real)) /\
      (!(x:real).
           (real_le:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (x:real) (a:real)))
           (d:real)
           ==> (real_lt:real->real->bool)
               ((real_abs:real->real) ((f':real->real) (x:real)))
               (M:real))
      ==> (!(x:real).
               (real_le:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real) (a:real)))
               (d:real)
               ==> (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real)
                    ((f:real->real) (x:real))
                   ((f:real->real) (a:real))))
                   ((real_mul:real->real->real) (M:real) (d:real))) [44]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  !(f:real->real) (f':real->real) (a:real) (d:real) (M:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (M:real) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
      (!(x:real).
           ((real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (x:real) (a:real)))
            (d:real)
            ==> ((f:real->real) diffl (f':real->real) (x:real))
                (x:real)) /\
           ((real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (x:real) (a:real)))
            (d:real)
            ==> (real_lt:real->real->bool)
                ((real_abs:real->real) ((f':real->real) (x:real)))
                (M:real)))
      ==> (!(x:real).
               (real_le:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real) (a:real)))
               (d:real)
               ==> (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real)
                    ((f:real->real) (x:real))
                   ((f:real->real) (a:real))))
                   ((real_mul:real->real->real) (M:real) (d:real))) [45]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_AND_THM]),44;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "a ==> b /\\ c <=> (a ==> b) /\\ (a ==> c)")]),45;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Appropriate multiple of poly on rational is an integer.                   *)
(* ------------------------------------------------------------------------- *)

let POLY_MULTIPLE_INTEGER = Miz3_inline.prove
 (`!p q l. ALL integer l ==> integer(&q pow (LENGTH l) * poly l (&p / &q))`,
  ("@binding:100/liouville.ml:79:4:POLY_MULTIPLE_INTEGER:0", {miz|!(p:num) (q:num) (l:(real)list).
    (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
    (l:(real)list)
    ==> (integer:real->bool)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)(q:num))
         ((LENGTH:(real)list->num) (l:(real)list)))
        ((poly:(real)list->real->real) (l:(real)list)
        ((real_div:real->real->real) ((real_of_num:num->real)(p:num))
        ((real_of_num:num->real)(q:num))))) [1]
proof
  let p be num;
  !(q:num) (l:(real)list).
      (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
      (l:(real)list)
      ==> (integer:real->bool)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)(q:num))
           ((LENGTH:(real)list->num) (l:(real)list)))
          ((poly:(real)list->real->real) (l:(real)list)
          ((real_div:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_of_num:num->real)(q:num))))) [2]
  proof
    let q be num;
    (q:num) = 0
    ==> (!(l:(real)list).
             (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
             (l:(real)list)
             ==> (integer:real->bool)
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)(q:num))
                  ((LENGTH:(real)list->num) (l:(real)list)))
                 ((poly:(real)list->real->real) (l:(real)list)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num)))))) [3]
    proof
      assume (q:num) = 0 [4];
      (ALL:(real->bool)->(real)list->bool) (integer:real->bool) []
      ==> (integer:real->bool)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)(q:num))
           ((LENGTH:(real)list->num) []))
          ((poly:(real)list->real->real) []
          ((real_div:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_of_num:num->real)(q:num))))) [5]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [poly; REAL_MUL_RZERO; INTEGER_CLOSED]),4;
      !(h:real) (t:(real)list).
          ((ALL:(real->bool)->(real)list->bool) (integer:real->bool)
           (t:(real)list)
           ==> (integer:real->bool)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(q:num))
                ((LENGTH:(real)list->num) (t:(real)list)))
               ((poly:(real)list->real->real) (t:(real)list)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(p:num))
               ((real_of_num:num->real)(q:num))))))
          ==> (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list))
          ==> (integer:real->bool)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(q:num))
               ((LENGTH:(real)list->num)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))))
              ((poly:(real)list->real->real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))
              ((real_div:real->real->real)
               ((real_of_num:num->real)(p:num))
              ((real_of_num:num->real)(q:num))))) [6]
      proof
        let h be real;
        let t be (real)list;
        assume (ALL:(real->bool)->(real)list->bool)
               (integer:real->bool)
               (t:(real)list)
               ==> (integer:real->bool)
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)(q:num))
                    ((LENGTH:(real)list->num) (t:(real)list)))
                   ((poly:(real)list->real->real) (t:(real)list)
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)(p:num))
                   ((real_of_num:num->real)(q:num))))) [7];
        (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
        ==> (integer:real->bool)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(q:num))
             ((LENGTH:(real)list->num)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list))))
            ((real_add:real->real->real) (h:real)
            ((real_mul:real->real->real)
             ((real_div:real->real->real)
              ((real_of_num:num->real)(p:num))
             ((real_of_num:num->real)(q:num)))
            ((poly:(real)list->real->real) (t:(real)list)
            ((real_div:real->real->real)
             ((real_of_num:num->real)(p:num))
            ((real_of_num:num->real)(q:num))))))) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LENGTH; real_pow; REAL_MUL_LZERO; INTEGER_CLOSED]),4,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [poly; REAL_MUL_RZERO; INTEGER_CLOSED]),4,7,8;
    qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),4,5,6;
    ~((q:num) = 0)
    ==> (!(l:(real)list).
             (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
             (l:(real)list)
             ==> (integer:real->bool)
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)(q:num))
                  ((LENGTH:(real)list->num) (l:(real)list)))
                 ((poly:(real)list->real->real) (l:(real)list)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num)))))) [9]
    proof
      assume ~((q:num) = 0) [10];
      (ALL:(real->bool)->(real)list->bool) (integer:real->bool) []
      ==> (integer:real->bool)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)(q:num))
           ((LENGTH:(real)list->num) []))
          ((poly:(real)list->real->real) []
          ((real_div:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_of_num:num->real)(q:num))))) [11]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [poly; REAL_MUL_RZERO; INTEGER_CLOSED]),10;
      !(h:real) (t:(real)list).
          ((ALL:(real->bool)->(real)list->bool) (integer:real->bool)
           (t:(real)list)
           ==> (integer:real->bool)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(q:num))
                ((LENGTH:(real)list->num) (t:(real)list)))
               ((poly:(real)list->real->real) (t:(real)list)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(p:num))
               ((real_of_num:num->real)(q:num))))))
          ==> (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list))
          ==> (integer:real->bool)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(q:num))
               ((LENGTH:(real)list->num)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))))
              ((poly:(real)list->real->real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))
              ((real_div:real->real->real)
               ((real_of_num:num->real)(p:num))
              ((real_of_num:num->real)(q:num))))) [12]
      proof
        let h be real;
        let t be (real)list;
        assume (ALL:(real->bool)->(real)list->bool)
               (integer:real->bool)
               (t:(real)list)
               ==> (integer:real->bool)
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)(q:num))
                    ((LENGTH:(real)list->num) (t:(real)list)))
                   ((poly:(real)list->real->real) (t:(real)list)
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)(p:num))
                   ((real_of_num:num->real)(q:num))))) [13];
        (integer:real->bool) (h:real) /\
        (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
        (t:(real)list)
        ==> (integer:real->bool)
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(q:num))
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(q:num))
             ((LENGTH:(real)list->num) (t:(real)list))))
            ((real_add:real->real->real) (h:real)
            ((real_mul:real->real->real)
             ((real_div:real->real->real)
              ((real_of_num:num->real)(p:num))
             ((real_of_num:num->real)(q:num)))
            ((poly:(real)list->real->real) (t:(real)list)
            ((real_div:real->real->real)
             ((real_of_num:num->real)(p:num))
            ((real_of_num:num->real)(q:num))))))) [14]
        proof
          assume (integer:real->bool) (h:real) /\
                 (ALL:(real->bool)->(real)list->bool)
                 (integer:real->bool)
                 (t:(real)list) [15];
          (integer:real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)(q:num))
          ((real_mul:real->real->real) (h:real)
          ((real_pow:real->num->real) ((real_of_num:num->real)(q:num))
          ((LENGTH:(real)list->num) (t:(real)list))))) /\
          (integer:real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)(q:num))
           ((LENGTH:(real)list->num) (t:(real)list)))
          ((poly:(real)list->real->real) (t:(real)list)
          ((real_div:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_of_num:num->real)(q:num)))))) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [INTEGER_CLOSED]),10,13,15;
          (integer:real->bool)
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(q:num))
           ((real_mul:real->real->real) (h:real)
           ((real_pow:real->num->real) ((real_of_num:num->real)(q:num))
           ((LENGTH:(real)list->num) (t:(real)list)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)(q:num))
           ((LENGTH:(real)list->num) (t:(real)list)))
          ((poly:(real)list->real->real) (t:(real)list)
          ((real_div:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_of_num:num->real)(q:num))))))) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (el 1 (CONJUNCTS INTEGER_CLOSED))),10,13,15,16;
          (integer:real->bool)
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(q:num))
           ((real_mul:real->real->real) (h:real)
           ((real_pow:real->num->real) ((real_of_num:num->real)(q:num))
           ((LENGTH:(real)list->num) (t:(real)list)))))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(q:num))
           ((real_div:real->real->real)
            ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)(q:num))))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)(q:num))
           ((LENGTH:(real)list->num) (t:(real)list)))
          ((poly:(real)list->real->real) (t:(real)list)
          ((real_div:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_of_num:num->real)(q:num))))))) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [REAL_DIV_LMUL; REAL_OF_NUM_EQ]),10,13,15,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(q * qp) * (h + pq * pol) = q * h * qp + (q * pq) * (qp * pol)")]),10,13,15,18;
        (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
        ==> (integer:real->bool)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(q:num))
             ((LENGTH:(real)list->num)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list))))
            ((real_add:real->real->real) (h:real)
            ((real_mul:real->real->real)
             ((real_div:real->real->real)
              ((real_of_num:num->real)(p:num))
             ((real_of_num:num->real)(q:num)))
            ((poly:(real)list->real->real) (t:(real)list)
            ((real_div:real->real->real)
             ((real_of_num:num->real)(p:num))
            ((real_of_num:num->real)(q:num))))))) [19]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LENGTH; real_pow; ALL]),10,13,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [poly; REAL_MUL_RZERO; INTEGER_CLOSED]),10,13,19;
      !(l:(real)list).
          (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
          (l:(real)list)
          ==> (integer:real->bool)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(q:num))
               ((LENGTH:(real)list->num) (l:(real)list)))
              ((poly:(real)list->real->real) (l:(real)list)
              ((real_div:real->real->real)
               ((real_of_num:num->real)(p:num))
              ((real_of_num:num->real)(q:num))))) [20]
        by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),10,11,12;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),10,20;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "q = 0")),3,9;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* First show any root is surrounded by an other-root-free zone.             *)
(* ------------------------------------------------------------------------- *)

let SEPARATE_FINITE_SET = Miz3_inline.prove
 (`!a s. FINITE s
         ==> ~(a IN s) ==> ?d. &0 < d /\ !x. x IN s ==> d <= abs(x - a)`,
  ("@binding:100/liouville.ml:97:4:SEPARATE_FINITE_SET:0", {miz|!(a:real) (s:real->bool).
    (FINITE:(real->bool)->bool) (s:real->bool)
    ==> ~((a:real) IN (s:real->bool))
    ==> (?(d:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (d:real) /\
             (!(x:real).
                  (x:real) IN (s:real->bool)
                  ==> (real_le:real->real->bool) (d:real)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x:real) (a:real))))) [1]
proof
  let a be real;
  ?(d:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) [2]
    by MESON_TAC [REAL_LT_01];
  !(x:real) (s:real->bool).
      (~((a:real) IN (s:real->bool))
       ==> (?(d:real).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (d:real) /\
                (!(x:real).
                     (x:real) IN (s:real->bool)
                     ==> (real_le:real->real->bool) (d:real)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real) (x:real)
                         (a:real)))))) /\
      ~((x:real) IN (s:real->bool)) /\
      (FINITE:(real->bool)->bool) (s:real->bool)
      ==> ~((a:real) = (x:real)) /\ ~((a:real) IN (s:real->bool))
      ==> (?(d:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (d:real) /\
               (!(x':real).
                    (x':real) = (x:real) \/ (x':real) IN (s:real->bool)
                    ==> (real_le:real->real->bool) (d:real)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x':real)
                        (a:real))))) [3]
  proof
    let x be real;
    let s be real->bool;
    ~((a:real) IN (s:real->bool))
    ==> ~((a:real) = (x:real))
    ==> (~((a:real) IN (s:real->bool))
         ==> (?(d:real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (d:real) /\
                  (!(x:real).
                       (x:real) IN (s:real->bool)
                       ==> (real_le:real->real->bool) (d:real)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (a:real)))))) /\
        ~((x:real) IN (s:real->bool)) /\
        (FINITE:(real->bool)->bool) (s:real->bool)
    ==> (?(d:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (d:real) /\
             (!(x':real).
                  (x':real) = (x:real) \/ (x':real) IN (s:real->bool)
                  ==> (real_le:real->real->bool) (d:real)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x':real) (a:real))))) [4]
    proof
      assume ~((a:real) IN (s:real->bool)) [5];
      assume ~((a:real) = (x:real)) [6];
      !(d:real).
          (FINITE:(real->bool)->bool) (s:real->bool)
          ==> ~((x:real) IN (s:real->bool))
          ==> (!(x:real).
                   (x:real) IN (s:real->bool)
                   ==> (real_le:real->real->bool) (d:real)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real) (x:real) (a:real))))
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (d:real)
          ==> (?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(x':real).
                        (x':real) = (x:real) \/
                        (x':real) IN (s:real->bool)
                        ==> (real_le:real->real->bool) (d:real)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (x':real)
                            (a:real))))) [7]
      proof
        let d be real;
        assume (FINITE:(real->bool)->bool) (s:real->bool) [8];
        assume ~((x:real) IN (s:real->bool)) [9];
        assume !(x:real).
                   (x:real) IN (s:real->bool)
                   ==> (real_le:real->real->bool) (d:real)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real) (x:real) (a:real))) [10];
        assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (d:real) [11];
        !(x':real).
            (x':real) = (x:real) \/ (x':real) IN (s:real->bool)
            ==> (real_le:real->real->bool) (d:real)
                ((real_abs:real->real)
                ((real_sub:real->real->real) (x':real) (a:real))) \/
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real) (x:real) (a:real)))
                ((real_abs:real->real)
                ((real_sub:real->real->real) (x':real) (a:real))) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_LE_REFL]),6,5,11,10,9,8;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_min:real->real->real) (d:real)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (x:real) (a:real)))) /\
        (!(x':real).
             (x':real) = (x:real) \/ (x':real) IN (s:real->bool)
             ==> (real_le:real->real->bool)
                 ((real_min:real->real->real) (d:real)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real) (a:real))))
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x':real) (a:real)))) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MIN_LE; REAL_LT_MIN; GSYM REAL_ABS_NZ; REAL_SUB_0]),6,5,11,10,9,8,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "min d (abs(x - a))")),6,5,11,10,9,8,13;
      (?(d:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (d:real) /\
           (!(x:real).
                (x:real) IN (s:real->bool)
                ==> (real_le:real->real->bool) (d:real)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x:real) (a:real))))) /\
      ~((x:real) IN (s:real->bool)) /\
      (FINITE:(real->bool)->bool) (s:real->bool)
      ==> (?(d:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (d:real) /\
               (!(x':real).
                    (x':real) = (x:real) \/ (x':real) IN (s:real->bool)
                    ==> (real_le:real->real->bool) (d:real)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x':real)
                        (a:real))))) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),6,5,7;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,5,14;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),4;
  (?(d:real).
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real)) /\
  (!(x:real) (s:real->bool).
       (~((a:real) IN (s:real->bool))
        ==> (?(d:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (d:real) /\
                 (!(x:real).
                      (x:real) IN (s:real->bool)
                      ==> (real_le:real->real->bool) (d:real)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real) (x:real)
                          (a:real)))))) /\
       ~((x:real) IN (s:real->bool)) /\
       (FINITE:(real->bool)->bool) (s:real->bool)
       ==> ~((a:real) = (x:real)) /\ ~((a:real) IN (s:real->bool))
       ==> (?(d:real).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (d:real) /\
                (!(x':real).
                     (x':real) = (x:real) \/
                     (x':real) IN (s:real->bool)
                     ==> (real_le:real->real->bool) (d:real)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real) (x':real)
                         (a:real)))))) [15]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,3;
  (~((a:real) IN {})
   ==> (?(d:real).
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (d:real) /\
            (!(x:real).
                 (x:real) IN {}
                 ==> (real_le:real->real->bool) (d:real)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real) (x:real) (a:real)))))) /\
  (!(x:real) (s:real->bool).
       (~((a:real) IN (s:real->bool))
        ==> (?(d:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (d:real) /\
                 (!(x:real).
                      (x:real) IN (s:real->bool)
                      ==> (real_le:real->real->bool) (d:real)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real) (x:real)
                          (a:real)))))) /\
       ~((x:real) IN (s:real->bool)) /\
       (FINITE:(real->bool)->bool) (s:real->bool)
       ==> ~((a:real) IN (x:real) INSERT (s:real->bool))
       ==> (?(d:real).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (d:real) /\
                (!(x':real).
                     (x':real) IN (x:real) INSERT (s:real->bool)
                     ==> (real_le:real->real->bool) (d:real)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real) (x':real)
                         (a:real)))))) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM]),15;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),16;
|miz}));;

let POLY_ROOT_SEPARATE_LE = Miz3_inline.prove
 (`!p x. poly p x = &0 /\ ~(poly p = poly [])
         ==> ?d. &0 < d /\
                 !x'. &0 < abs(x' - x) /\ abs(x' - x) < d
                      ==> ~(poly p x' = &0)`,
  ("@binding:100/liouville.ml:109:4:POLY_ROOT_SEPARATE_LE:0", {miz|!(p:(real)list) (x:real).
    (poly:(real)list->real->real) (p:(real)list) (x:real) =
    (real_of_num:num->real)0 /\
    ~((poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) [])
    ==> (?(d:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (d:real) /\
             (!(x':real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real))) /\
                  (real_lt:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real)))
                  (d:real)
                  ==> ~((poly:(real)list->real->real) (p:(real)list)
                        (x':real) =
                        (real_of_num:num->real)0))) [1]
proof
  !(x:real) (p:(real)list).
      ~((poly:(real)list->real->real) (p:(real)list) =
        (poly:(real)list->real->real) [])
      ==> (poly:(real)list->real->real) (p:(real)list) (x:real) =
          (real_of_num:num->real)0
      ==> (?(d:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (d:real) /\
               (!(x':real).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x':real) (x:real))) /\
                    (real_lt:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x':real) (x:real)))
                    (d:real)
                    ==> ~((poly:(real)list->real->real) (p:(real)list)
                          (x':real) =
                          (real_of_num:num->real)0))) [2]
  proof
    let x be real;
    let p be (real)list;
    assume ~((poly:(real)list->real->real) (p:(real)list) =
             (poly:(real)list->real->real) []) [3];
    assume (poly:(real)list->real->real) (p:(real)list) (x:real) =
           (real_of_num:num->real)0 [4];
    !(d:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
        (!(x':real).
             (poly:(real)list->real->real) (p:(real)list) (x':real) =
             (real_of_num:num->real)0 /\
             ~((x':real) = (x:real))
             ==> (real_le:real->real->bool) (d:real)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x':real) (x:real))))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (d:real) /\
            (!(x':real).
                 ~((x':real) = (x:real)) /\
                 (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x':real) (x:real)))
                 (d:real)
                 ==> ~((poly:(real)list->real->real) (p:(real)list)
                       (x':real) =
                       (real_of_num:num->real)0)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [REAL_NOT_LT]),4,3;
    !(d:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
        (!(x':real).
             (poly:(real)list->real->real) (p:(real)list) (x':real) =
             (real_of_num:num->real)0 /\
             ~((x':real) = (x:real))
             ==> (real_le:real->real->bool) (d:real)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x':real) (x:real))))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (d:real) /\
            (!(x':real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x':real) (x:real))) /\
                 (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x':real) (x:real)))
                 (d:real)
                 ==> ~((poly:(real)list->real->real) (p:(real)list)
                       (x':real) =
                       (real_of_num:num->real)0)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM REAL_ABS_NZ; REAL_SUB_0]),4,3,5;
    !(d:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
        (!(x':real).
             (x':real) IN
             {(x:real) | (poly:(real)list->real->real) (p:(real)list)
                         (x:real) =
                         (real_of_num:num->real)0} /\
             ~((x':real) = (x:real))
             ==> (real_le:real->real->bool) (d:real)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x':real) (x:real))))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (d:real) /\
            (!(x':real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x':real) (x:real))) /\
                 (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x':real) (x:real)))
                 (d:real)
                 ==> ~((poly:(real)list->real->real) (p:(real)list)
                       (x':real) =
                       (real_of_num:num->real)0)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),4,3,6;
    (?(d:real).
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
         (!(x':real).
              (x':real) IN
              {(x:real) | (poly:(real)list->real->real) (p:(real)list)
                          (x:real) =
                          (real_of_num:num->real)0} /\
              ~((x':real) = (x:real))
              ==> (real_le:real->real->bool) (d:real)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real)))))
    ==> (?(d:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (d:real) /\
             (!(x':real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real))) /\
                  (real_lt:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real)))
                  (d:real)
                  ==> ~((poly:(real)list->real->real) (p:(real)list)
                        (x':real) =
                        (real_of_num:num->real)0))) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,3,7;
    ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((FINITE :(real->bool)->bool)
       ((((DELETE) :(real->bool)->real->real->bool)
         ((GSPEC :(real->bool)->real->bool)
          (\(v :real).
           (((?) :(real->bool)->bool)
            (\(x :real).
             ((((SETSPEC :real->bool->real->bool) (v :real))
               ((((=) :real->real->bool)
                 (((poly :(real)list->real->real) (p :(real)list))
                  (x :real)))
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) (_0 :num))))) (x :real)))))))
        (x :real))))
     ((((==>) :bool->bool->bool)
       (((~) :bool->bool)
        ((((IN) :real->(real->bool)->bool) (x :real))
         ((((DELETE) :(real->bool)->real->real->bool)
           ((GSPEC :(real->bool)->real->bool)
            (\(v :real).
             (((?) :(real->bool)->bool)
              (\(x :real).
               ((((SETSPEC :real->bool->real->bool) (v :real))
                 ((((=) :real->real->bool)
                   (((poly :(real)list->real->real) (p :(real)list))
                    (x :real)))
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num))))) (x :real)))))))
          (x :real)))))
      (((?) :(real->bool)->bool)
       (\(d :real).
        ((((/\) :bool->bool->bool)
          (((real_lt :real->real->bool)
            ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
           (d :real)))
         (((!) :(real->bool)->bool)
          (\(x' :real).
           ((((==>) :bool->bool->bool)
             ((((IN) :real->(real->bool)->bool) (x' :real))
              ((((DELETE) :(real->bool)->real->real->bool)
                ((GSPEC :(real->bool)->real->bool)
                 (\(v :real).
                  (((?) :(real->bool)->bool)
                   (\(x :real).
                    ((((SETSPEC :real->bool->real->bool) (v :real))
                      ((((=) :real->real->bool)
                        (((poly :(real)list->real->real)
                          (p :(real)list)) (x :real)))
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num) (_0 :num))))) (x :real)))))))
               (x :real))))
            (((real_le :real->real->bool) (d :real))
             ((real_abs :real->real)
              (((real_sub :real->real->real) (x' :real)) (x :real)))))))))))))
    (((?) :(real->bool)->bool)
    (\(d :real).
     ((((/\) :bool->bool->bool)
       (((real_lt :real->real->bool)
         ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
        (d :real)))
      (((!) :(real->bool)->bool)
       (\(x' :real).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((real_lt :real->real->bool)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) (_0 :num))))
             ((real_abs :real->real)
              (((real_sub :real->real->real) (x' :real)) (x :real)))))
           (((real_lt :real->real->bool)
             ((real_abs :real->real)
              (((real_sub :real->real->real) (x' :real)) (x :real))))
            (d :real))))
         (((~) :bool->bool)
          ((((=) :real->real->bool)
            (((poly :(real)list->real->real) (p :(real)list))
             (x' :real)))
           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))))))) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [POLY_ROOTS_FINITE_SET; FINITE_DELETE; IN_DELETE]),4,3,8;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL [parse_term "x:real"; parse_term "{x | poly p x = &0} DELETE x"]
     SEPARATE_FINITE_SET)),4,3,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let POLY_ROOT_SEPARATE_LT = Miz3_inline.prove
 (`!p x. poly p x = &0 /\ ~(poly p = poly [])
         ==> ?d. &0 < d /\
                 !x'. &0 < abs(x' - x) /\ abs(x' - x) <= d
                      ==> ~(poly p x' = &0)`,
  ("@binding:100/liouville.ml:121:4:POLY_ROOT_SEPARATE_LT:0", {miz|!(p:(real)list) (x:real).
    (poly:(real)list->real->real) (p:(real)list) (x:real) =
    (real_of_num:num->real)0 /\
    ~((poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) [])
    ==> (?(d:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (d:real) /\
             (!(x':real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real))) /\
                  (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real)))
                  (d:real)
                  ==> ~((poly:(real)list->real->real) (p:(real)list)
                        (x':real) =
                        (real_of_num:num->real)0))) [1]
proof
  !(x:real) (p:(real)list).
      (poly:(real)list->real->real) (p:(real)list) (x:real) =
      (real_of_num:num->real)0 /\
      ~((poly:(real)list->real->real) (p:(real)list) =
        (poly:(real)list->real->real) [])
      ==> (?(d:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (d:real) /\
               (!(x':real).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x':real) (x:real))) /\
                    (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x':real) (x:real)))
                    (d:real)
                    ==> ~((poly:(real)list->real->real) (p:(real)list)
                          (x':real) =
                          (real_of_num:num->real)0))) [2]
  proof
    let x be real;
    let p be (real)list;
    !(d:real).
        (!(x':real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x':real) (x:real))) /\
             (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x':real) (x:real)))
             (d:real)
             ==> ~((poly:(real)list->real->real) (p:(real)list)
                   (x':real) =
                   (real_of_num:num->real)0))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (d:real)
        ==> (?(d:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (d:real) /\
                 (!(x':real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x':real) (x:real))) /\
                      (real_le:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x':real) (x:real)))
                      (d:real)
                      ==> ~((poly:(real)list->real->real)
                            (p:(real)list)
                            (x':real) =
                            (real_of_num:num->real)0))) [3]
    proof
      let d be real;
      assume !(x':real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x':real) (x:real))) /\
                 (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x':real) (x:real)))
                 (d:real)
                 ==> ~((poly:(real)list->real->real) (p:(real)list)
                       (x':real) =
                       (real_of_num:num->real)0) [4];
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (d:real) [5];
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_div:real->real->real) (d:real) ((real_of_num:num->real)2)) /\
      (!(x':real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (x':real) (x:real))) /\
           (real_le:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (x':real) (x:real)))
           ((real_div:real->real->real) (d:real)
           ((real_of_num:num->real)2))
           ==> ~((poly:(real)list->real->real) (p:(real)list) (x':real) =
                 (real_of_num:num->real)0)) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [REAL_ARITH
     (parse_term "&0 < d ==> &0 < d / &2 /\\ (x <= d / &2 ==> x < d)")]),5,4;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "d / &2")),5,4,6;
    (?(d:real).
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
         (!(x':real).
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (x':real) (x:real))) /\
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (x':real) (x:real)))
              (d:real)
              ==> ~((poly:(real)list->real->real) (p:(real)list)
                    (x':real) =
                    (real_of_num:num->real)0)))
    ==> (?(d:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (d:real) /\
             (!(x':real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real))) /\
                  (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real)))
                  (d:real)
                  ==> ~((poly:(real)list->real->real) (p:(real)list)
                        (x':real) =
                        (real_of_num:num->real)0))) [7]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:real") STRIP_ASSUME_TAC)),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP POLY_ROOT_SEPARATE_LE))),7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And also there is a positive bound on a polynomial in an interval.        *)
(* ------------------------------------------------------------------------- *)

let POLY_BOUND_INTERVAL = Miz3_inline.prove
 (`!p d x. ?M. &0 < M /\ !x'. abs(x' - x) <= d ==> abs(poly p x') < M`,
  ("@binding:100/liouville.ml:135:4:POLY_BOUND_INTERVAL:0", {miz|!(p:(real)list) (d:real) (x:real).
    ?(M:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (M:real) /\
        (!(x':real).
             (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x':real) (x:real)))
             (d:real)
             ==> (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (x':real)))
                 (M:real)) [1]
proof
  !(x:real) (d:real) (p:(real)list).
      ?(M:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (M:real) /\
          (!(x':real).
               (real_le:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x':real) (x:real)))
               (d:real)
               ==> (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (x':real)))
                   (M:real)) [2]
  proof
    let x d be real;
    let p be (real)list;
    !(M:real).
        (!(x':real).
             (real_le:real->real->bool)
             ((real_sub:real->real->real) (x:real) (d:real))
             (x':real) /\
             (real_le:real->real->bool) (x':real)
             ((real_add:real->real->real) (x:real) (d:real))
             ==> (real_le:real->real->bool)
                 ((real_abs:real->real)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (x':real)))
                 (M:real))
        ==> (?(M:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (M:real) /\
                 (!(x':real).
                      (real_le:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x':real) (x:real)))
                      (d:real)
                      ==> (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (x':real)))
                          (M:real))) [3]
    proof
      let M be real;
      assume !(x':real).
                 (real_le:real->real->bool)
                 ((real_sub:real->real->real) (x:real) (d:real))
                 (x':real) /\
                 (real_le:real->real->bool) (x':real)
                 ((real_add:real->real->real) (x:real) (d:real))
                 ==> (real_le:real->real->bool)
                     ((real_abs:real->real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (x':real)))
                     (M:real) [4];
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (M:real))) [5]
        by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),4;
      !(x':real).
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (x':real) (x:real)))
          (d:real)
          ==> (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((poly:(real)list->real->real) (p:(real)list) (x':real)))
              ((real_add:real->real->real) ((real_of_num:num->real)1)
              ((real_abs:real->real) (M:real))) [6]
      proof
        let x' be real;
        assume (real_le:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x':real) (x:real)))
               (d:real) [7];
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (x':real) (x:real)))
        (d:real)
        ==> (real_le:real->real->bool)
            ((real_sub:real->real->real) (x:real) (d:real))
            (x':real) /\
            (real_le:real->real->bool) (x':real)
            ((real_add:real->real->real) (x:real) (d:real)) [8]
          from REAL_ARITH_TAC;
        (real_le:real->real->bool)
        ((real_sub:real->real->real) (x:real) (d:real))
        (x':real) /\
        (real_le:real->real->bool) (x':real)
        ((real_add:real->real->real) (x:real) (d:real)) [9]
          by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),7,8;
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((poly:(real)list->real->real) (p:(real)list) (x':real)))
        (M:real) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,7,9;
        (real_lt:real->real->bool) (M:real)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        ((real_abs:real->real) (M:real))) [11]
          by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,7;
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((poly:(real)list->real->real) (p:(real)list) (x':real)))
        (M:real) /\
        (real_lt:real->real->bool) (M:real)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        ((real_abs:real->real) (M:real))) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,7,10,11;
        ?(y:real).
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((poly:(real)list->real->real) (p:(real)list) (x':real)))
            (y:real) /\
            (real_lt:real->real->bool) (y:real)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            ((real_abs:real->real) (M:real))) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "M:real")),4,7,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),4,7,13;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (M:real))) /\
      (!(x':real).
           (real_le:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (x':real) (x:real)))
           (d:real)
           ==> (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((poly:(real)list->real->real) (p:(real)list) (x':real)))
               ((real_add:real->real->real) ((real_of_num:num->real)1)
               ((real_abs:real->real) (M:real)))) [14]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,5,6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "&1 + abs M")),4,14;
    (?(M:real).
         !(x':real).
             (real_le:real->real->bool)
             ((real_sub:real->real->real) (x:real) (d:real))
             (x':real) /\
             (real_le:real->real->bool) (x':real)
             ((real_add:real->real->real) (x:real) (d:real))
             ==> (real_le:real->real->bool)
                 ((real_abs:real->real)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (x':real)))
                 (M:real))
    ==> (?(M:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (M:real) /\
             (!(x':real).
                  (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real)))
                  (d:real)
                  ==> (real_lt:real->real->bool)
                      ((real_abs:real->real)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (x':real)))
                      (M:real))) [15]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "M:real"))),3;
    ((!(x':real).
          (real_le:real->real->bool)
          ((real_sub:real->real->real) (x:real) (d:real))
          (x':real) /\
          (real_le:real->real->bool) (x':real)
          ((real_add:real->real->real) (x:real) (d:real))
          ==> (poly:(real)list->real->real) (p:(real)list) contl
              (x':real))
     ==> (?(M:real).
              !(x':real).
                  (real_le:real->real->bool)
                  ((real_sub:real->real->real) (x:real) (d:real))
                  (x':real) /\
                  (real_le:real->real->bool) (x':real)
                  ((real_add:real->real->real) (x:real) (d:real))
                  ==> (real_le:real->real->bool)
                      ((real_abs:real->real)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (x':real)))
                      (M:real)))
    ==> (?(M:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (M:real) /\
             (!(x':real).
                  (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real)))
                  (d:real)
                  ==> (real_lt:real->real->bool)
                      ((real_abs:real->real)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (x':real)))
                      (M:real))) [16]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REWRITE_RULE [ETA_AX] (SPEC_ALL POLY_CONT)]),15;
  qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (SPECL [parse_term "poly p"; parse_term "x - d"; parse_term "x + d"]
     CONT_BOUNDED_ABS)),16;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now put these together to get the interval we need.                       *)
(* ------------------------------------------------------------------------- *)

let LIOUVILLE_INTERVAL = Miz3_inline.prove
 (`!p x. poly p x = &0 /\ ~(poly p = poly [])
         ==> ?c. &0 < c /\
                 (!x'. abs(x' - x) <= c
                       ==> abs(poly(poly_diff p) x') < &1 / c) /\
                 (!x'. &0 < abs(x' - x) /\ abs(x' - x) <= c
                       ==> ~(poly p x' = &0))`,
  ("@binding:100/liouville.ml:150:4:LIOUVILLE_INTERVAL:0", {miz|!(p:(real)list) (x:real).
    (poly:(real)list->real->real) (p:(real)list) (x:real) =
    (real_of_num:num->real)0 /\
    ~((poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) [])
    ==> (?(c:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (c:real) /\
             (!(x':real).
                  (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real)))
                  (c:real)
                  ==> (real_lt:real->real->bool)
                      ((real_abs:real->real)
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x':real)))
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)1)
                      (c:real))) /\
             (!(x':real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real))) /\
                  (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real)))
                  (c:real)
                  ==> ~((poly:(real)list->real->real) (p:(real)list)
                        (x':real) =
                        (real_of_num:num->real)0))) [1]
proof
  !(x:real) (p:(real)list).
      ~((poly:(real)list->real->real) (p:(real)list) =
        (poly:(real)list->real->real) [])
      ==> (poly:(real)list->real->real) (p:(real)list) (x:real) =
          (real_of_num:num->real)0
      ==> (?(c:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (c:real) /\
               (!(x':real).
                    (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x':real) (x:real)))
                    (c:real)
                    ==> (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (x':real)))
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)1)
                        (c:real))) /\
               (!(x':real).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x':real) (x:real))) /\
                    (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x':real) (x:real)))
                    (c:real)
                    ==> ~((poly:(real)list->real->real) (p:(real)list)
                          (x':real) =
                          (real_of_num:num->real)0))) [2]
  proof
    let x be real;
    let p be (real)list;
    assume ~((poly:(real)list->real->real) (p:(real)list) =
             (poly:(real)list->real->real) []) [3];
    assume (poly:(real)list->real->real) (p:(real)list) (x:real) =
           (real_of_num:num->real)0 [4];
    !(d:real).
        (!(x':real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x':real) (x:real))) /\
             (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x':real) (x:real)))
             (d:real)
             ==> ~((poly:(real)list->real->real) (p:(real)list)
                   (x':real) =
                   (real_of_num:num->real)0))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (d:real)
        ==> (?(c:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (c:real) /\
                 (!(x':real).
                      (real_le:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x':real) (x:real)))
                      (c:real)
                      ==> (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x':real)))
                          ((real_div:real->real->real)
                           ((real_of_num:num->real)1)
                          (c:real))) /\
                 (!(x':real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x':real) (x:real))) /\
                      (real_le:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x':real) (x:real)))
                      (c:real)
                      ==> ~((poly:(real)list->real->real)
                            (p:(real)list)
                            (x':real) =
                            (real_of_num:num->real)0))) [5]
    proof
      let d be real;
      assume !(x':real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x':real) (x:real))) /\
                 (real_le:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x':real) (x:real)))
                 (d:real)
                 ==> ~((poly:(real)list->real->real) (p:(real)list)
                       (x':real) =
                       (real_of_num:num->real)0) [6];
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (d:real) [7];
      !(M:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (M:real) /\
          (!(x':real).
               (real_le:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x':real) (x:real)))
               (d:real)
               ==> (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((poly:(real)list->real->real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (x':real)))
                   (M:real))
          ==> (?(c:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (c:real) /\
                   (!(x':real).
                        (real_le:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x':real)
                        (x:real)))
                        (c:real)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (x':real)))
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)1)
                            (c:real))) /\
                   (!(x':real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x':real)
                        (x:real))) /\
                        (real_le:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x':real)
                        (x:real)))
                        (c:real)
                        ==> ~((poly:(real)list->real->real)
                              (p:(real)list)
                              (x':real) =
                              (real_of_num:num->real)0))) [8]
      proof
        let M be real;
        assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (M:real) /\
               (!(x':real).
                    (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x':real) (x:real)))
                    (d:real)
                    ==> (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (x':real)))
                        (M:real)) [9];
        !(y:real).
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (y:real) (x:real)))
            (d:real) /\
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (y:real) (x:real)))
            ((real_inv:real->real) (M:real))
            ==> (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (y:real)))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_min:real->real->real) (d:real)
                ((real_inv:real->real) (M:real)))) [10]
        proof
          let y be real;
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (y:real) (x:real)))
          ((real_inv:real->real) (M:real))
          ==> (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (y:real) (x:real)))
              (d:real)
          ==> (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (y:real)))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_min:real->real->real) (d:real)
              ((real_inv:real->real) (M:real)))) [11]
          proof
            assume (real_le:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (y:real) (x:real)))
                   ((real_inv:real->real) (M:real)) [12];
            assume (real_le:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (y:real) (x:real)))
                   (d:real) [13];
            ((real_lt:real->real->bool) ((real_of_num:num->real)0)
             (d:real) /\
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_inv:real->real) (M:real))) /\
            ((real_le:real->real->bool) (d:real)
             ((real_inv:real->real) (M:real)) \/
             (real_le:real->real->bool)
             ((real_inv:real->real) (M:real))
             ((real_inv:real->real) (M:real))) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_LT_INV_EQ; REAL_LE_REFL]),4,3,7,6,9,13,12;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_min:real->real->real) (d:real)
            ((real_inv:real->real) (M:real))) /\
            (real_le:real->real->bool)
            ((real_min:real->real->real) (d:real)
            ((real_inv:real->real) (M:real)))
            ((real_inv:real->real) (M:real)) [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MIN_LE; REAL_LT_MIN]),4,3,7,6,9,13,12,14;
            (real_le:real->real->bool)
            ((real_inv:real->real) ((real_inv:real->real) (M:real)))
            ((real_inv:real->real)
            ((real_min:real->real->real) (d:real)
            ((real_inv:real->real) (M:real)))) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),4,3,7,6,9,13,12,15;
            (real_le:real->real->bool)
            ((real_inv:real->real) ((real_inv:real->real) (M:real)))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_min:real->real->real) (d:real)
            ((real_inv:real->real) (M:real)))) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_LID]),4,3,7,6,9,13,12,16;
            (real_le:real->real->bool) (M:real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_min:real->real->real) (d:real)
            ((real_inv:real->real) (M:real)))) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_INV_INV]),4,3,7,6,9,13,12,17;
            (real_lt:real->real->bool)
            ((real_abs:real->real)
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (y:real)))
            (M:real) /\
            (real_le:real->real->bool) (M:real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_min:real->real->real) (d:real)
            ((real_inv:real->real) (M:real)))) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),4,3,7,6,9,13,12,18;
            ?(y':real).
                (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (y:real)))
                (y':real) /\
                (real_le:real->real->bool) (y':real)
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_min:real->real->real) (d:real)
                ((real_inv:real->real) (M:real)))) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "M:real")),4,3,7,6,9,13,12,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LTE_TRANS),4,3,7,6,9,13,12,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,7,6,9,11;
        !(x':real).
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (x':real) (x:real)))
            (d:real) /\
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (x':real) (x:real)))
            ((real_inv:real->real) (M:real))
            ==> (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (x':real)))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_min:real->real->real) (d:real)
                ((real_inv:real->real) (M:real)))) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:real")),4,3,7,6,9,10;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_min:real->real->real) (d:real)
        ((real_inv:real->real) (M:real))) /\
        (!(x':real).
             (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x':real) (x:real)))
             ((real_min:real->real->real) (d:real)
             ((real_inv:real->real) (M:real)))
             ==> (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((poly:(real)list->real->real)
                  ((poly_diff:(real)list->(real)list) (p:(real)list))
                 (x':real)))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_min:real->real->real) (d:real)
                 ((real_inv:real->real) (M:real))))) /\
        (!(x':real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x':real) (x:real))) /\
             (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x':real) (x:real)))
             ((real_min:real->real->real) (d:real)
             ((real_inv:real->real) (M:real)))
             ==> ~((poly:(real)list->real->real) (p:(real)list)
                   (x':real) =
                   (real_of_num:num->real)0)) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_MIN; REAL_LE_MIN; REAL_LT_INV_EQ]),4,3,7,6,9,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "min d (inv M)")),4,3,7,6,9,22;
      (?(M:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (M:real) /\
           (!(x':real).
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real) (x':real) (x:real)))
                (d:real)
                ==> (real_lt:real->real->bool)
                    ((real_abs:real->real)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x':real)))
                    (M:real)))
      ==> (?(c:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (c:real) /\
               (!(x':real).
                    (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x':real) (x:real)))
                    (c:real)
                    ==> (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (x':real)))
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)1)
                        (c:real))) /\
               (!(x':real).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x':real) (x:real))) /\
                    (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x':real) (x:real)))
                    (c:real)
                    ==> ~((poly:(real)list->real->real) (p:(real)list)
                          (x':real) =
                          (real_of_num:num->real)0))) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "M:real"))),4,3,7,6,8;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "poly_diff p"; parse_term "d:real"; parse_term "x:real"]
     POLY_BOUND_INTERVAL)),4,3,7,6,23;
    (?(d:real).
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
         (!(x':real).
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (x':real) (x:real))) /\
              (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (x':real) (x:real)))
              (d:real)
              ==> ~((poly:(real)list->real->real) (p:(real)list)
                    (x':real) =
                    (real_of_num:num->real)0)))
    ==> (?(c:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (c:real) /\
             (!(x':real).
                  (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real)))
                  (c:real)
                  ==> (real_lt:real->real->bool)
                      ((real_abs:real->real)
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x':real)))
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)1)
                      (c:real))) /\
             (!(x':real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real))) /\
                  (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real)))
                  (c:real)
                  ==> ~((poly:(real)list->real->real) (p:(real)list)
                        (x':real) =
                        (real_of_num:num->real)0))) [24]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:real") STRIP_ASSUME_TAC)),4,3,5;
    ((poly:(real)list->real->real) (p:(real)list) (x:real) =
     (real_of_num:num->real)0 /\
     ~((poly:(real)list->real->real) (p:(real)list) =
       (poly:(real)list->real->real) [])
     ==> (?(d:real).
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (d:real) /\
              (!(x':real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x':real) (x:real))) /\
                   (real_le:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x':real) (x:real)))
                   (d:real)
                   ==> ~((poly:(real)list->real->real) (p:(real)list)
                         (x':real) =
                         (real_of_num:num->real)0))))
    ==> (?(c:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (c:real) /\
             (!(x':real).
                  (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real)))
                  (c:real)
                  ==> (real_lt:real->real->bool)
                      ((real_abs:real->real)
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x':real)))
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)1)
                      (c:real))) /\
             (!(x':real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real))) /\
                  (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real)))
                  (c:real)
                  ==> ~((poly:(real)list->real->real) (p:(real)list)
                        (x':real) =
                        (real_of_num:num->real)0))) [25]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,24;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL [parse_term "p:real list"; parse_term "x:real"]
     POLY_ROOT_SEPARATE_LT)),4,3,25;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Liouville's approximation theorem.                                        *)
(* ------------------------------------------------------------------------- *)

let LIOUVILLE = Miz3_inline.prove
 (`!x. algebraic x
       ==> ?n c. c > &0 /\
                 !p q. ~(q = 0) ==> &p / &q = x \/
                                    abs(x - &p / &q) > c / &q pow n`,
  ("@binding:100/liouville.ml:175:4:LIOUVILLE:0", {miz|!(x:real).
    (algebraic:real->bool) (x:real)
    ==> (?(n:num) (c:real).
             (real_gt:real->real->bool) (c:real)
             ((real_of_num:num->real)0) /\
             (!(p:num) (q:num).
                  ~((q:num) = 0)
                  ==> (real_div:real->real->real)
                      ((real_of_num:num->real)(p:num))
                      ((real_of_num:num->real)(q:num)) =
                      (x:real) \/
                      (real_gt:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x:real)
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)(p:num))
                      ((real_of_num:num->real)(q:num)))))
                      ((real_div:real->real->real) (c:real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)(q:num))
                      (n:num))))) [1]
proof
  let x be real;
  !(l:(real)list).
      (poly:(real)list->real->real) (l:(real)list) (x:real) =
      (real_of_num:num->real)0
      ==> ~((poly:(real)list->real->real) (l:(real)list) =
            (poly:(real)list->real->real) [])
      ==> (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
          (l:(real)list)
      ==> (?(n:num) (c:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (c:real) /\
               (!(p:num) (q:num).
                    ~((q:num) = 0)
                    ==> (real_div:real->real->real)
                        ((real_of_num:num->real)(p:num))
                        ((real_of_num:num->real)(q:num)) =
                        (x:real) \/
                        (real_lt:real->real->bool)
                        ((real_div:real->real->real) (c:real)
                        ((real_pow:real->num->real)
                         ((real_of_num:num->real)(q:num))
                        (n:num)))
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)(p:num))
                        ((real_of_num:num->real)(q:num))))))) [2]
  proof
    let l be (real)list;
    assume (poly:(real)list->real->real) (l:(real)list) (x:real) =
           (real_of_num:num->real)0 [3];
    assume ~((poly:(real)list->real->real) (l:(real)list) =
             (poly:(real)list->real->real) []) [4];
    assume (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
           (l:(real)list) [5];
    !(c:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real) /\
        (!(x':real).
             (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x':real) (x:real)))
             (c:real)
             ==> (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((poly:(real)list->real->real)
                  ((poly_diff:(real)list->(real)list) (l:(real)list))
                 (x':real)))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 (c:real))) /\
        (!(x':real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x':real) (x:real))) /\
             (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x':real) (x:real)))
             (c:real)
             ==> ~((poly:(real)list->real->real) (l:(real)list)
                   (x':real) =
                   (real_of_num:num->real)0))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (c:real) /\
            (!(p:num) (q:num).
                 ~((q:num) = 0)
                 ==> (real_div:real->real->real)
                     ((real_of_num:num->real)(p:num))
                     ((real_of_num:num->real)(q:num)) =
                     (x:real) \/
                     (real_lt:real->real->bool)
                     ((real_div:real->real->real) (c:real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     ((LENGTH:(real)list->num) (l:(real)list))))
                     ((real_abs:real->real)
                     ((real_sub:real->real->real) (x:real)
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)(p:num))
                     ((real_of_num:num->real)(q:num)))))) [6]
    proof
      let c be real;
      (!(x':real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (x':real) (x:real))) /\
           (real_le:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (x':real) (x:real)))
           (c:real)
           ==> ~((poly:(real)list->real->real) (l:(real)list) (x':real) =
                 (real_of_num:num->real)0))
      ==> (!(x':real).
               (real_le:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x':real) (x:real)))
               (c:real)
               ==> (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((poly:(real)list->real->real)
                    ((poly_diff:(real)list->(real)list) (l:(real)list))
                   (x':real)))
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)1)
                   (c:real)))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (c:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (c:real) /\
          (!(p:num) (q:num).
               ~((q:num) = 0)
               ==> (real_div:real->real->real)
                   ((real_of_num:num->real)(p:num))
                   ((real_of_num:num->real)(q:num)) =
                   (x:real) \/
                   (real_lt:real->real->bool)
                   ((real_div:real->real->real) (c:real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(q:num))
                   ((LENGTH:(real)list->num) (l:(real)list))))
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x:real)
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)(p:num))
                   ((real_of_num:num->real)(q:num)))))) [7]
      proof
        assume !(x':real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x':real) (x:real))) /\
                   (real_le:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x':real) (x:real)))
                   (c:real)
                   ==> ~((poly:(real)list->real->real) (l:(real)list)
                         (x':real) =
                         (real_of_num:num->real)0) [8];
        assume !(x':real).
                   (real_le:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x':real) (x:real)))
                   (c:real)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((poly:(real)list->real->real)
                        ((poly_diff:(real)list->(real)list)
                        (l:(real)list))
                       (x':real)))
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)1)
                       (c:real)) [9];
        assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (c:real) [10];
        !(p:num) (q:num).
            ~((q:num) = 0)
            ==> (real_div:real->real->real)
                ((real_of_num:num->real)(p:num))
                ((real_of_num:num->real)(q:num)) =
                (x:real) \/
                ~(real_le:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num)))))
                 ((real_div:real->real->real) (c:real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(q:num))
                 ((LENGTH:(real)list->num) (l:(real)list)))) [11]
        proof
          let p q be num;
          ~((q:num) = 0)
          ==> (real_div:real->real->real)
              ((real_of_num:num->real)(p:num))
              ((real_of_num:num->real)(q:num)) =
              (x:real) \/
              ~(real_le:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(p:num))
               ((real_of_num:num->real)(q:num)))))
               ((real_div:real->real->real) (c:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(q:num))
               ((LENGTH:(real)list->num) (l:(real)list)))) [12]
          proof
            assume ~((q:num) = 0) [13];
            (real_div:real->real->real)
            ((real_of_num:num->real)(p:num))
            ((real_of_num:num->real)(q:num)) =
            (x:real)
            ==> (real_div:real->real->real)
                ((real_of_num:num->real)(p:num))
                ((real_of_num:num->real)(q:num)) =
                (x:real) \/
                ~(real_le:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num)))))
                 ((real_div:real->real->real) (c:real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(q:num))
                 ((LENGTH:(real)list->num) (l:(real)list)))) [14]
            proof
              assume (real_div:real->real->real)
                     ((real_of_num:num->real)(p:num))
                     ((real_of_num:num->real)(q:num)) =
                     (x:real) [15];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,10,9,8,13,15;
            ~((real_div:real->real->real)
              ((real_of_num:num->real)(p:num))
              ((real_of_num:num->real)(q:num)) =
              (x:real))
            ==> (real_div:real->real->real)
                ((real_of_num:num->real)(p:num))
                ((real_of_num:num->real)(q:num)) =
                (x:real) \/
                ~(real_le:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num)))))
                 ((real_div:real->real->real) (c:real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(q:num))
                 ((LENGTH:(real)list->num) (l:(real)list)))) [16]
            proof
              assume ~((real_div:real->real->real)
                       ((real_of_num:num->real)(p:num))
                       ((real_of_num:num->real)(q:num)) =
                       (x:real)) [17];
              (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (x:real)
              ((real_div:real->real->real)
               ((real_of_num:num->real)(p:num))
              ((real_of_num:num->real)(q:num)))))
              ((real_div:real->real->real) (c:real)
              ((real_pow:real->num->real)
               ((real_of_num:num->real)(q:num))
              ((LENGTH:(real)list->num) (l:(real)list))))
              ==> (F:bool) [18]
              proof
                assume (real_le:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real) (x:real)
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)(p:num))
                       ((real_of_num:num->real)(q:num)))))
                       ((real_div:real->real->real) (c:real)
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)(q:num))
                       ((LENGTH:(real)list->num) (l:(real)list)))) [19];
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num)))
                (x:real))) [20]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM REAL_ABS_NZ; REAL_SUB_0]),5,4,3,10,9,13,17,19;
                ~((q:num) = 0) ==> 1 <= (q:num) [21]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ARITH_TAC),5,4,3,10,9,17;
                1 <= (q:num) [22]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(q = 0)")),5,4,3,10,9,13,17,21;
                (real_le:real->real->bool) ((real_of_num:num->real)1)
                ((real_of_num:num->real)(q:num)) [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE]),5,4,3,10,9,13,17,22;
                (real_le:real->real->bool) ((real_of_num:num->real)1)
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(q:num))
                ((LENGTH:(real)list->num) (l:(real)list))) [24]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LE_1),5,4,3,10,9,13,17,23;
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                (c:real) /\
                (real_le:real->real->bool) ((real_of_num:num->real)1)
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(q:num))
                ((LENGTH:(real)list->num) (l:(real)list))) [25]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_IMP_LE]),5,4,3,10,9,13,17,24;
                (real_le:real->real->bool)
                ((real_mul:real->real->real) (c:real)
                ((real_of_num:num->real)1))
                ((real_mul:real->real->real) (c:real)
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(q:num))
                ((LENGTH:(real)list->num) (l:(real)list)))) [26]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),5,4,3,10,9,13,17,25;
                (real_le:real->real->bool) (c:real)
                ((real_mul:real->real->real) (c:real)
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(q:num))
                ((LENGTH:(real)list->num) (l:(real)list)))) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID]),5,4,3,10,9,13,17,26;
                (real_le:real->real->bool)
                ((real_div:real->real->real) (c:real)
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(q:num))
                ((LENGTH:(real)list->num) (l:(real)list))))
                (c:real) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_POW_LT; REAL_OF_NUM_LT; REAL_LE_LDIV_EQ; LT_NZ]),5,4,3,10,9,13,17,27;
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num)))
                (x:real)))
                (c:real) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (REAL_ARITH
           (parse_term "abs(x - y) <= d ==> d <= e ==> abs(y - x) <= e"))))),5,4,3,10,9,13,17,19,28;
                !(x':real).
                    (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x':real) (x:real)))
                    ((real_div:real->real->real) (c:real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)(q:num))
                    ((LENGTH:(real)list->num) (l:(real)list))))
                    ==> (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (l:(real)list))
                        (x':real)))
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)1)
                        (c:real)) [30]
                proof
                  let x' be real;
                  assume (real_le:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real) (x':real) (x:real)))
                         ((real_div:real->real->real) (c:real)
                         ((real_pow:real->num->real)
                         ((real_of_num:num->real)(q:num))
                         ((LENGTH:(real)list->num) (l:(real)list)))) [31];
                  (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x':real) (x:real)))
                  (c:real) [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP (REAL_ARITH (parse_term "x <= d ==> d <= e ==> x <= e"))))),5,4,3,10,13,17,19,31,28;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,3,10,9,13,17,19,31,32;
                !(x':real).
                    (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x':real) (x:real)))
                    ((real_div:real->real->real) (c:real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)(q:num))
                    ((LENGTH:(real)list->num) (l:(real)list))))
                    ==> ((poly:(real)list->real->real) (l:(real)list) diffl
                         (poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (l:(real)list))
                         (x':real))
                        (x':real) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (l:(real)list))
                        (x':real)))
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)1)
                        (c:real)) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REWRITE_RULE [ETA_AX] (SPEC_ALL POLY_DIFF)]),5,4,3,10,9,13,17,19,30;
                (real_lt:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_abs:real->real)
                 ((poly:(real)list->real->real) (l:(real)list)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num)))))
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(q:num))
                ((LENGTH:(real)list->num) (l:(real)list))))
                ((real_of_num:num->real)1)
                ==> (real_lt:real->real->bool)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     ((LENGTH:(real)list->num) (l:(real)list)))
                    ((real_abs:real->real)
                    ((poly:(real)list->real->real) (l:(real)list)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)(p:num))
                    ((real_of_num:num->real)(q:num))))))
                    ((real_of_num:num->real)1) [34]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [REAL_MUL_AC]),5,4,3,10,9,13,17,19;
                (real_lt:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_abs:real->real)
                 ((poly:(real)list->real->real) (l:(real)list)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num)))))
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(q:num))
                ((LENGTH:(real)list->num) (l:(real)list))))
                ((real_of_num:num->real)1)
                ==> (real_lt:real->real->bool)
                    ((real_abs:real->real)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     ((LENGTH:(real)list->num) (l:(real)list)))
                    ((poly:(real)list->real->real) (l:(real)list)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)(p:num))
                    ((real_of_num:num->real)(q:num))))))
                    ((real_of_num:num->real)1) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_POW; REAL_ABS_NUM]),5,4,3,10,9,13,17,19,34;
                (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((poly:(real)list->real->real) (l:(real)list)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(p:num))
                ((real_of_num:num->real)(q:num)))))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(q:num))
                ((LENGTH:(real)list->num) (l:(real)list))))
                ==> (real_lt:real->real->bool)
                    ((real_abs:real->real)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     ((LENGTH:(real)list->num) (l:(real)list)))
                    ((poly:(real)list->real->real) (l:(real)list)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)(p:num))
                    ((real_of_num:num->real)(q:num))))))
                    ((real_of_num:num->real)1) [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_POW_LT; REAL_OF_NUM_LT; REAL_LT_RDIV_EQ; LT_NZ]),5,4,3,10,9,13,17,19,35;
                ((real_le:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num)))))
                 ((real_div:real->real->real) (c:real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(q:num))
                 ((LENGTH:(real)list->num) (l:(real)list))))
                 ==> (real_lt:real->real->bool)
                     ((real_abs:real->real)
                     ((poly:(real)list->real->real) (l:(real)list)
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)(p:num))
                     ((real_of_num:num->real)(q:num)))))
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     ((LENGTH:(real)list->num) (l:(real)list)))))
                ==> (real_lt:real->real->bool)
                    ((real_abs:real->real)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     ((LENGTH:(real)list->num) (l:(real)list)))
                    ((poly:(real)list->real->real) (l:(real)list)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)(p:num))
                    ((real_of_num:num->real)(q:num))))))
                    ((real_of_num:num->real)1) [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,13,17,19,36;
                ((real_le:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)(p:num))
                  ((real_of_num:num->real)(q:num)))
                 (x:real)))
                 ((real_div:real->real->real) (c:real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(q:num))
                 ((LENGTH:(real)list->num) (l:(real)list))))
                 ==> (real_lt:real->real->bool)
                     ((real_abs:real->real)
                     ((poly:(real)list->real->real) (l:(real)list)
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)(p:num))
                     ((real_of_num:num->real)(q:num)))))
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     ((LENGTH:(real)list->num) (l:(real)list)))))
                ==> (real_lt:real->real->bool)
                    ((real_abs:real->real)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     ((LENGTH:(real)list->num) (l:(real)list)))
                    ((poly:(real)list->real->real) (l:(real)list)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)(p:num))
                    ((real_of_num:num->real)(q:num))))))
                    ((real_of_num:num->real)1) [38]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ABS_SUB]),5,4,3,10,9,13,17,19,37;
                ((real_le:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)(p:num))
                  ((real_of_num:num->real)(q:num)))
                 (x:real)))
                 ((real_div:real->real->real) (c:real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(q:num))
                 ((LENGTH:(real)list->num) (l:(real)list))))
                 ==> (real_lt:real->real->bool)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real)
                      ((poly:(real)list->real->real) (l:(real)list)
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)(p:num))
                      ((real_of_num:num->real)(q:num))))
                     ((real_of_num:num->real)0)))
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     ((LENGTH:(real)list->num) (l:(real)list)))))
                ==> (real_lt:real->real->bool)
                    ((real_abs:real->real)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     ((LENGTH:(real)list->num) (l:(real)list)))
                    ((poly:(real)list->real->real) (l:(real)list)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)(p:num))
                    ((real_of_num:num->real)(q:num))))))
                    ((real_of_num:num->real)1) [39]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_SUB_RZERO]),5,4,3,10,9,13,17,19,38;
                (!(x':real).
                     (real_le:real->real->bool)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real) (x':real) (x:real)))
                     ((real_div:real->real->real) (c:real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     ((LENGTH:(real)list->num) (l:(real)list))))
                     ==> (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real)
                          ((poly:(real)list->real->real) (l:(real)list)
                          (x':real))
                         ((real_of_num:num->real)0)))
                         ((real_div:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_pow:real->num->real)
                          ((real_of_num:num->real)(q:num))
                         ((LENGTH:(real)list->num) (l:(real)list)))))
                ==> (real_lt:real->real->bool)
                    ((real_abs:real->real)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     ((LENGTH:(real)list->num) (l:(real)list)))
                    ((poly:(real)list->real->real) (l:(real)list)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)(p:num))
                    ((real_of_num:num->real)(q:num))))))
                    ((real_of_num:num->real)1) [40]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "&p / &q")))),5,4,3,10,9,13,17,19,39;
                (!(x':real).
                     (real_le:real->real->bool)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real) (x':real) (x:real)))
                     ((real_mul:real->real->real) (c:real)
                     ((real_inv:real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     ((LENGTH:(real)list->num) (l:(real)list)))))
                     ==> (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real)
                          ((poly:(real)list->real->real) (l:(real)list)
                          (x':real))
                         ((real_of_num:num->real)0)))
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_inv:real->real)
                         ((real_pow:real->num->real)
                          ((real_of_num:num->real)(q:num))
                         ((LENGTH:(real)list->num) (l:(real)list))))))
                ==> (real_lt:real->real->bool)
                    ((real_abs:real->real)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     ((LENGTH:(real)list->num) (l:(real)list)))
                    ((poly:(real)list->real->real) (l:(real)list)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)(p:num))
                    ((real_inv:real->real)
                    ((real_of_num:num->real)(q:num)))))))
                    ((real_of_num:num->real)1) [41]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM real_div]),5,4,3,10,9,13,17,19,40;
                (!(x':real).
                     (real_le:real->real->bool)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real) (x':real) (x:real)))
                     ((real_mul:real->real->real) (c:real)
                     ((real_inv:real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     ((LENGTH:(real)list->num) (l:(real)list)))))
                     ==> (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real)
                          ((poly:(real)list->real->real) (l:(real)list)
                          (x':real))
                         ((real_of_num:num->real)0)))
                         ((real_mul:real->real->real)
                          ((real_mul:real->real->real)
                           ((real_inv:real->real) (c:real))
                          (c:real))
                         ((real_inv:real->real)
                         ((real_pow:real->num->real)
                          ((real_of_num:num->real)(q:num))
                         ((LENGTH:(real)list->num) (l:(real)list))))))
                ==> (real_lt:real->real->bool)
                    ((real_abs:real->real)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     ((LENGTH:(real)list->num) (l:(real)list)))
                    ((poly:(real)list->real->real) (l:(real)list)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)(p:num))
                    ((real_inv:real->real)
                    ((real_of_num:num->real)(q:num)))))))
                    ((real_of_num:num->real)1) [42]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_MUL_LINV; REAL_LT_IMP_NZ]),5,4,3,10,9,13,17,19,41;
                (!(x':real).
                     (real_le:real->real->bool)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real) (x':real) (x:real)))
                     ((real_div:real->real->real) (c:real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     ((LENGTH:(real)list->num) (l:(real)list))))
                     ==> (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real)
                          ((poly:(real)list->real->real) (l:(real)list)
                          (x':real))
                         ((real_of_num:num->real)0)))
                         ((real_mul:real->real->real)
                          ((real_div:real->real->real)
                           ((real_of_num:num->real)1)
                          (c:real))
                         ((real_div:real->real->real) (c:real)
                         ((real_pow:real->num->real)
                          ((real_of_num:num->real)(q:num))
                         ((LENGTH:(real)list->num) (l:(real)list))))))
                ==> (real_lt:real->real->bool)
                    ((real_abs:real->real)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     ((LENGTH:(real)list->num) (l:(real)list)))
                    ((poly:(real)list->real->real) (l:(real)list)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)(p:num))
                    ((real_of_num:num->real)(q:num))))))
                    ((real_of_num:num->real)1) [43]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_ASSOC; REAL_MUL_LID]),5,4,3,10,9,13,17,19,42;
                ((!(x':real).
                      (real_le:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x':real) (x:real)))
                      ((real_div:real->real->real) (c:real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)(q:num))
                      ((LENGTH:(real)list->num) (l:(real)list))))
                      ==> ((poly:(real)list->real->real) (l:(real)list) diffl
                           (poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (l:(real)list))
                           (x':real))
                          (x':real) /\
                          (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (l:(real)list))
                          (x':real)))
                          ((real_div:real->real->real)
                           ((real_of_num:num->real)1)
                          (c:real)))
                 ==> (!(x':real).
                          (real_le:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real) (x':real)
                          (x:real)))
                          ((real_div:real->real->real) (c:real)
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)(q:num))
                          ((LENGTH:(real)list->num) (l:(real)list))))
                          ==> (real_lt:real->real->bool)
                              ((real_abs:real->real)
                              ((real_sub:real->real->real)
                               ((poly:(real)list->real->real)
                                (l:(real)list)
                               (x':real))
                              ((real_of_num:num->real)0)))
                              ((real_mul:real->real->real)
                               ((real_div:real->real->real)
                                ((real_of_num:num->real)1)
                               (c:real))
                              ((real_div:real->real->real) (c:real)
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(q:num))
                              ((LENGTH:(real)list->num) (l:(real)list)))))))
                ==> (real_lt:real->real->bool)
                    ((real_abs:real->real)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     ((LENGTH:(real)list->num) (l:(real)list)))
                    ((poly:(real)list->real->real) (l:(real)list)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)(p:num))
                    ((real_of_num:num->real)(q:num))))))
                    ((real_of_num:num->real)1) [44]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,3,10,9,13,17,19,33,43;
                ((real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 (c:real)) /\
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_div:real->real->real) (c:real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(q:num))
                 ((LENGTH:(real)list->num) (l:(real)list)))) /\
                 (!(x':real).
                      (real_le:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x':real) (x:real)))
                      ((real_div:real->real->real) (c:real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)(q:num))
                      ((LENGTH:(real)list->num) (l:(real)list))))
                      ==> ((poly:(real)list->real->real) (l:(real)list) diffl
                           (poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (l:(real)list))
                           (x':real))
                          (x':real) /\
                          (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (l:(real)list))
                          (x':real)))
                          ((real_div:real->real->real)
                           ((real_of_num:num->real)1)
                          (c:real)))
                 ==> (!(x':real).
                          (real_le:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real) (x':real)
                          (x:real)))
                          ((real_div:real->real->real) (c:real)
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)(q:num))
                          ((LENGTH:(real)list->num) (l:(real)list))))
                          ==> (real_lt:real->real->bool)
                              ((real_abs:real->real)
                              ((real_sub:real->real->real)
                               ((poly:(real)list->real->real)
                                (l:(real)list)
                               (x':real))
                              ((poly:(real)list->real->real)
                               (l:(real)list)
                              (x:real))))
                              ((real_mul:real->real->real)
                               ((real_div:real->real->real)
                                ((real_of_num:num->real)1)
                               (c:real))
                              ((real_div:real->real->real) (c:real)
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(q:num))
                              ((LENGTH:(real)list->num) (l:(real)list)))))))
                ==> (real_lt:real->real->bool)
                    ((real_abs:real->real)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     ((LENGTH:(real)list->num) (l:(real)list)))
                    ((poly:(real)list->real->real) (l:(real)list)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)(p:num))
                    ((real_of_num:num->real)(q:num))))))
                    ((real_of_num:num->real)1) [45]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_DIV; REAL_OF_NUM_LT; ARITH; LT_NZ; REAL_POW_LT]),5,4,3,10,9,13,17,19,44;
                (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(q:num))
                 ((LENGTH:(real)list->num) (l:(real)list)))
                ((poly:(real)list->real->real) (l:(real)list)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(p:num))
                ((real_of_num:num->real)(q:num))))))
                ((real_of_num:num->real)1) [46] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "poly l";
     parse_term "poly(poly_diff l)";
     parse_term "x:real";
     parse_term "c / &q pow (LENGTH(l:real list))";
     parse_term "&1 / c"] MVT_INEQ)),5,4,3,10,9,13,17,19,45;
                (integer:real->bool)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(q:num))
                 ((LENGTH:(real)list->num) (l:(real)list)))
                ((poly:(real)list->real->real) (l:(real)list)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(p:num))
                ((real_of_num:num->real)(q:num))))) /\
                (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(q:num))
                 ((LENGTH:(real)list->num) (l:(real)list)))
                ((poly:(real)list->real->real) (l:(real)list)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(p:num))
                ((real_of_num:num->real)(q:num))))))
                ((real_of_num:num->real)1) [47]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [POLY_MULTIPLE_INTEGER]),5,4,3,10,9,13,17,19,46;
                (real_mul:real->real->real)
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(q:num))
                ((LENGTH:(real)list->num) (l:(real)list)))
                ((poly:(real)list->real->real) (l:(real)list)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(p:num))
                ((real_of_num:num->real)(q:num)))) =
                (real_of_num:num->real)0 [48]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_INTEGER_EQ_0),5,4,3,10,9,13,17,19,47;
                (real_mul:real->real->real)
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(q:num))
                ((LENGTH:(real)list->num) (l:(real)list)))
                ((poly:(real)list->real->real) (l:(real)list)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(p:num))
                ((real_of_num:num->real)(q:num)))) =
                (real_of_num:num->real)0
                ==> (poly:(real)list->real->real) (l:(real)list)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)(p:num))
                    ((real_of_num:num->real)(q:num))) =
                    (real_of_num:num->real)0 [49]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_ENTIRE; REAL_POW_EQ_0; REAL_OF_NUM_EQ]),5,4,3,10,9,13,17,19;
                (poly:(real)list->real->real) (l:(real)list)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(p:num))
                ((real_of_num:num->real)(q:num))) =
                (real_of_num:num->real)0 [50]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "&q pow (LENGTH(l:real list)) * poly l (&p / &q) = &0") MP_TAC),5,4,3,10,9,13,17,19,48,49;
                ((real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)(p:num))
                  ((real_of_num:num->real)(q:num)))
                 (x:real))) /\
                 (real_le:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)(p:num))
                  ((real_of_num:num->real)(q:num)))
                 (x:real)))
                 (c:real)) /\
                (poly:(real)list->real->real) (l:(real)list)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(p:num))
                ((real_of_num:num->real)(q:num))) =
                (real_of_num:num->real)0 [51]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),5,4,3,10,9,13,17,19,20,29,50;
                ((real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)(p:num))
                  ((real_of_num:num->real)(q:num)))
                 (x:real))) /\
                 (real_le:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)(p:num))
                  ((real_of_num:num->real)(q:num)))
                 (x:real)))
                 (c:real)
                 ==> ~((poly:(real)list->real->real) (l:(real)list)
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)(p:num))
                       ((real_of_num:num->real)(q:num))) =
                       (real_of_num:num->real)0))
                ==> (F:bool) [52]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP]),5,4,3,10,9,13,17,19,51;
                (!(x':real).
                     (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real) (x':real) (x:real))) /\
                     (real_le:real->real->bool)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real) (x':real) (x:real)))
                     (c:real)
                     ==> ~((poly:(real)list->real->real) (l:(real)list)
                           (x':real) =
                           (real_of_num:num->real)0))
                ==> (F:bool) [53]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "&p / &q")))),5,4,3,10,9,13,17,19,52;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!x'. &0 < abs(x' - x) /\\ abs(x' - x) <= c ==> ~(poly l x' = &0)")),5,4,3,10,9,8,13,17,19,53;
              ~(real_le:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(p:num))
               ((real_of_num:num->real)(q:num)))))
               ((real_div:real->real->real) (c:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(q:num))
               ((LENGTH:(real)list->num) (l:(real)list)))) [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,10,9,8,13,17,18;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,13,17,54;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "&p / &q = x")),5,4,3,10,9,8,13,14,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,10,9,8,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_NOT_LE]),5,4,3,10,9,8,11;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,4,3,7;
    (?(c:real).
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real) /\
         (!(x':real).
              (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (x':real) (x:real)))
              (c:real)
              ==> (real_lt:real->real->bool)
                  ((real_abs:real->real)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (l:(real)list))
                  (x':real)))
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)1)
                  (c:real))) /\
         (!(x':real).
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (x':real) (x:real))) /\
              (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (x':real) (x:real)))
              (c:real)
              ==> ~((poly:(real)list->real->real) (l:(real)list)
                    (x':real) =
                    (real_of_num:num->real)0)))
    ==> (?(c:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (c:real) /\
             (!(p:num) (q:num).
                  ~((q:num) = 0)
                  ==> (real_div:real->real->real)
                      ((real_of_num:num->real)(p:num))
                      ((real_of_num:num->real)(q:num)) =
                      (x:real) \/
                      (real_lt:real->real->bool)
                      ((real_div:real->real->real) (c:real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)(q:num))
                      ((LENGTH:(real)list->num) (l:(real)list))))
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x:real)
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)(p:num))
                      ((real_of_num:num->real)(q:num))))))) [55]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),5,4,3,6;
    ((poly:(real)list->real->real) (l:(real)list) (x:real) =
     (real_of_num:num->real)0 /\
     ~((poly:(real)list->real->real) (l:(real)list) =
       (poly:(real)list->real->real) [])
     ==> (?(c:real).
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (c:real) /\
              (!(x':real).
                   (real_le:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x':real) (x:real)))
                   (c:real)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((poly:(real)list->real->real)
                        ((poly_diff:(real)list->(real)list)
                        (l:(real)list))
                       (x':real)))
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)1)
                       (c:real))) /\
              (!(x':real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x':real) (x:real))) /\
                   (real_le:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x':real) (x:real)))
                   (c:real)
                   ==> ~((poly:(real)list->real->real) (l:(real)list)
                         (x':real) =
                         (real_of_num:num->real)0))))
    ==> (?(c:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (c:real) /\
             (!(p:num) (q:num).
                  ~((q:num) = 0)
                  ==> (real_div:real->real->real)
                      ((real_of_num:num->real)(p:num))
                      ((real_of_num:num->real)(q:num)) =
                      (x:real) \/
                      (real_lt:real->real->bool)
                      ((real_div:real->real->real) (c:real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)(q:num))
                      ((LENGTH:(real)list->num) (l:(real)list))))
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x:real)
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)(p:num))
                      ((real_of_num:num->real)(q:num))))))) [56]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,55;
    ?(c:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real) /\
        (!(p:num) (q:num).
             ~((q:num) = 0)
             ==> (real_div:real->real->real)
                 ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num)) =
                 (x:real) \/
                 (real_lt:real->real->bool)
                 ((real_div:real->real->real) (c:real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(q:num))
                 ((LENGTH:(real)list->num) (l:(real)list))))
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num)))))) [57]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "l:real list"; parse_term "x:real"] LIOUVILLE_INTERVAL)),5,4,3,56;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "LENGTH(l:real list)")),5,4,3,57;
  (?(p:(real)list).
       (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
       (p:(real)list) /\
       ~((poly:(real)list->real->real) (p:(real)list) =
         (poly:(real)list->real->real) []) /\
       (poly:(real)list->real->real) (p:(real)list) (x:real) =
       (real_of_num:num->real)0)
  ==> (?(n:num) (c:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (c:real) /\
           (!(p:num) (q:num).
                ~((q:num) = 0)
                ==> (real_div:real->real->real)
                    ((real_of_num:num->real)(p:num))
                    ((real_of_num:num->real)(q:num)) =
                    (x:real) \/
                    (real_lt:real->real->bool)
                    ((real_div:real->real->real) (c:real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)(q:num))
                    (n:num)))
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x:real)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)(p:num))
                    ((real_of_num:num->real)(q:num))))))) [58]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "l:real list") STRIP_ASSUME_TAC)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [algebraic; real_gt]),58;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Corollary for algebraic irrationals.                                      *)
(* ------------------------------------------------------------------------- *)

let LIOUVILLE_IRRATIONAL = Miz3_inline.prove
 (`!x. algebraic x /\ ~rational x
       ==> ?n c. c > &0 /\ !p q. ~(q = 0) ==> abs(x - &p / &q) > c / &q pow n`,
  ("@binding:100/liouville.ml:234:4:LIOUVILLE_IRRATIONAL:0", {miz|!(x:real).
    (algebraic:real->bool) (x:real) /\ ~(rational:real->bool) (x:real)
    ==> (?(n:num) (c:real).
             (real_gt:real->real->bool) (c:real)
             ((real_of_num:num->real)0) /\
             (!(p:num) (q:num).
                  ~((q:num) = 0)
                  ==> (real_gt:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x:real)
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)(p:num))
                      ((real_of_num:num->real)(q:num)))))
                      ((real_div:real->real->real) (c:real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)(q:num))
                      (n:num))))) [1]
proof
  !(x:real).
      ~(?(p:num) (q:num).
            ~((q:num) = 0) /\
            (real_abs:real->real) (x:real) =
            (real_div:real->real->real)
            ((real_of_num:num->real)(p:num))
            ((real_of_num:num->real)(q:num)))
      ==> (algebraic:real->bool) (x:real)
      ==> (?(n:num) (c:real).
               (real_gt:real->real->bool) (c:real)
               ((real_of_num:num->real)0) /\
               (!(p:num) (q:num).
                    ~((q:num) = 0)
                    ==> (real_gt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)(p:num))
                        ((real_of_num:num->real)(q:num)))))
                        ((real_div:real->real->real) (c:real)
                        ((real_pow:real->num->real)
                         ((real_of_num:num->real)(q:num))
                        (n:num))))) [2]
  proof
    let x be real;
    assume ~(?(p:num) (q:num).
                 ~((q:num) = 0) /\
                 (real_abs:real->real) (x:real) =
                 (real_div:real->real->real)
                 ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num))) [3];
    assume (algebraic:real->bool) (x:real) [4];
    !(c:real) (n:num).
        (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0) /\
        (!(p:num) (q:num).
             ~((q:num) = 0)
             ==> (real_div:real->real->real)
                 ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num)) =
                 (x:real) \/
                 (real_gt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num)))))
                 ((real_div:real->real->real) (c:real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(q:num))
                 (n:num))))
        ==> (real_gt:real->real->bool) (c:real)
            ((real_of_num:num->real)0) /\
            (!(p:num) (q:num).
                 ~((q:num) = 0)
                 ==> (real_gt:real->real->bool)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real) (x:real)
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)(p:num))
                     ((real_of_num:num->real)(q:num)))))
                     ((real_div:real->real->real) (c:real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     (n:num)))) [5]
    proof
      let c be real;
      let n be num;
      !(p:num) (q:num).
          (~((q:num) = 0)
           ==> (real_div:real->real->real)
               ((real_of_num:num->real)(p:num))
               ((real_of_num:num->real)(q:num)) =
               (x:real) \/
               (real_gt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(p:num))
               ((real_of_num:num->real)(q:num)))))
               ((real_div:real->real->real) (c:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(q:num))
               (n:num))))
          ==> ~((q:num) = 0)
          ==> (real_gt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (x:real)
              ((real_div:real->real->real)
               ((real_of_num:num->real)(p:num))
              ((real_of_num:num->real)(q:num)))))
              ((real_div:real->real->real) (c:real)
              ((real_pow:real->num->real)
               ((real_of_num:num->real)(q:num))
              (n:num))) [6]
      proof
        let p q be num;
      qed
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [LIOUVILLE; REAL_ABS_DIV; REAL_ABS_NUM]),3;
      (!(p:num) (q:num).
           ~((q:num) = 0)
           ==> (real_div:real->real->real)
               ((real_of_num:num->real)(p:num))
               ((real_of_num:num->real)(q:num)) =
               (x:real) \/
               (real_gt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(p:num))
               ((real_of_num:num->real)(q:num)))))
               ((real_div:real->real->real) (c:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(q:num))
               (n:num))))
      ==> (!(p:num) (q:num).
               ~((q:num) = 0)
               ==> (real_gt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x:real)
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)(p:num))
                   ((real_of_num:num->real)(q:num)))))
                   ((real_div:real->real->real) (c:real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(q:num))
                   (n:num)))) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC)),3,6;
      ((real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
       ==> (real_gt:real->real->bool) (c:real)
           ((real_of_num:num->real)0)) /\
      ((!(p:num) (q:num).
            ~((q:num) = 0)
            ==> (real_div:real->real->real)
                ((real_of_num:num->real)(p:num))
                ((real_of_num:num->real)(q:num)) =
                (x:real) \/
                (real_gt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real) (x:real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(p:num))
                ((real_of_num:num->real)(q:num)))))
                ((real_div:real->real->real) (c:real)
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(q:num))
                (n:num))))
       ==> (!(p:num) (q:num).
                ~((q:num) = 0)
                ==> (real_gt:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x:real)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)(p:num))
                    ((real_of_num:num->real)(q:num)))))
                    ((real_div:real->real->real) (c:real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)(q:num))
                    (n:num))))) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),3,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_AND),3,8;
    (?(n:num) (c:real).
         (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0) /\
         (!(p:num) (q:num).
              ~((q:num) = 0)
              ==> (real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                  ((real_of_num:num->real)(q:num)) =
                  (x:real) \/
                  (real_gt:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x:real)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)(p:num))
                  ((real_of_num:num->real)(q:num)))))
                  ((real_div:real->real->real) (c:real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)(q:num))
                  (n:num)))))
    ==> (?(n:num) (c:real).
             (real_gt:real->real->bool) (c:real)
             ((real_of_num:num->real)0) /\
             (!(p:num) (q:num).
                  ~((q:num) = 0)
                  ==> (real_gt:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x:real)
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)(p:num))
                      ((real_of_num:num->real)(q:num)))))
                      ((real_div:real->real->real) (c:real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)(q:num))
                      (n:num))))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_EXISTS) GEN_TAC)),3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP LIOUVILLE))),4,3,9;
  !(x:real).
      (algebraic:real->bool) (x:real) /\
      ~(?(p:num) (q:num).
            ~((q:num) = 0) /\
            (real_abs:real->real) (x:real) =
            (real_div:real->real->real)
            ((real_of_num:num->real)(p:num))
            ((real_of_num:num->real)(q:num)))
      ==> (?(n:num) (c:real).
               (real_gt:real->real->bool) (c:real)
               ((real_of_num:num->real)0) /\
               (!(p:num) (q:num).
                    ~((q:num) = 0)
                    ==> (real_gt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)(p:num))
                        ((real_of_num:num->real)(q:num)))))
                        ((real_div:real->real->real) (c:real)
                        ((real_pow:real->num->real)
                         ((real_of_num:num->real)(q:num))
                        (n:num))))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RATIONAL_ALT]),10;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Liouville's constant.                                                     *)
(* ------------------------------------------------------------------------- *)

let liouville = new_definition
 `liouville = suminf (\n. &1 / &10 pow (FACT n))`;;

(* ------------------------------------------------------------------------- *)
(* Some bounds on the partial sums and hence convergence.                    *)
(* ------------------------------------------------------------------------- *)

let LIOUVILLE_SUM_BOUND = Miz3_inline.prove
 (`!d n. ~(n = 0)
         ==> sum(n..n+d) (\k. &1 / &10 pow FACT k) <= &2 / &10 pow (FACT n)`,
  ("@binding:100/liouville.ml:255:4:LIOUVILLE_SUM_BOUND:0", {miz|!(d:num) (n:num).
    ~((n:num) = 0)
    ==> (real_le:real->real->bool)
        ((sum:(num->bool)->(num->real)->real)
         ((n:num)..(n:num) + (d:num))
        (\(k:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) ((real_of_num:num->real)10)
             ((FACT:num->num) (k:num)))))
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) (n:num)))) [1]
proof
  !(n:num).
      ~((n:num) = 0)
      ==> (real_le:real->real->bool)
          ((sum:(num->bool)->(num->real)->real) ((n:num)..(n:num) + 0)
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num)))))
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (n:num)))) [2]
  proof
    let n be num;
    ~((n:num) = 0)
    ==> (real_le:real->real->bool)
        ((sum:(num->bool)->(num->real)->real) ((n:num)..(n:num) + 0)
        (\(k:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) ((real_of_num:num->real)10)
             ((FACT:num->num) (k:num)))))
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) (n:num)))) [3]
    proof
      assume ~((n:num) = 0) [4];
      (real_le:real->real->bool) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_inv:real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)10)
      ((FACT:num->num) (n:num)))) [5]
        by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [REAL_LE_INV_EQ; REAL_POW_LE; REAL_OF_NUM_LE; ARITH]),4;
      (real_le:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_inv:real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)10)
      ((FACT:num->num) (n:num)))))
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_inv:real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)10)
      ((FACT:num->num) (n:num))))) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LE_RMUL),4,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_CLAUSES; SUM_SING_NUMSEG; real_div]),4,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  !(d:num).
      (!(n:num).
           ~((n:num) = 0)
           ==> (real_le:real->real->bool)
               ((sum:(num->bool)->(num->real)->real)
                ((n:num)..(n:num) + (d:num))
               (\(k:num).
                    (real_div:real->real->real)
                    ((real_of_num:num->real)1)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)10)
                    ((FACT:num->num) (k:num)))))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (n:num)))))
      ==> (!(n:num).
               ~((n:num) = 0)
               ==> (real_le:real->real->bool)
                   ((sum:(num->bool)->(num->real)->real)
                    ((n:num)..(n:num) + (SUC:num->num) (d:num))
                   (\(k:num).
                        (real_div:real->real->real)
                        ((real_of_num:num->real)1)
                        ((real_pow:real->num->real)
                         ((real_of_num:num->real)10)
                        ((FACT:num->num) (k:num)))))
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)2)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)10)
                   ((FACT:num->num) (n:num))))) [7]
  proof
    let d be num;
    assume !(n:num).
               ~((n:num) = 0)
               ==> (real_le:real->real->bool)
                   ((sum:(num->bool)->(num->real)->real)
                    ((n:num)..(n:num) + (d:num))
                   (\(k:num).
                        (real_div:real->real->real)
                        ((real_of_num:num->real)1)
                        ((real_pow:real->num->real)
                         ((real_of_num:num->real)10)
                        ((FACT:num->num) (k:num)))))
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)2)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)10)
                   ((FACT:num->num) (n:num)))) [8];
    !(n:num).
        ~((n:num) = 0)
        ==> (real_le:real->real->bool)
            ((sum:(num->bool)->(num->real)->real)
             ((n:num)..(n:num) + (SUC:num->num) (d:num))
            (\(k:num).
                 (real_div:real->real->real) ((real_of_num:num->real)1)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)10)
                 ((FACT:num->num) (k:num)))))
            ((real_div:real->real->real) ((real_of_num:num->real)2)
            ((real_pow:real->num->real) ((real_of_num:num->real)10)
            ((FACT:num->num) (n:num)))) [9]
    proof
      let n be num;
      ~((n:num) = 0)
      ==> (real_le:real->real->bool)
          ((sum:(num->bool)->(num->real)->real)
           ((n:num)..(n:num) + (SUC:num->num) (d:num))
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num)))))
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (n:num)))) [10]
      proof
        assume ~((n:num) = 0) [11];
        (real_le:real->real->bool) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) ((real_of_num:num->real)10) 1) [12]
          by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RAT_REDUCE_CONV),11;
        1 <= (SUC:num->num) (n:num) \/ (FACT:num->num) (n:num) = 0 [13]
          by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),11;
        (1 <= (SUC:num->num) (n:num) \/ (FACT:num->num) (n:num) = 0) /\
        ~((FACT:num->num) (n:num) = 0) [14]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM LT_NZ; FACT_LT]),11,13;
        1 * (FACT:num->num) (n:num) <=
        (SUC:num->num) (n:num) * (FACT:num->num) (n:num) /\
        ~((n:num) * (FACT:num->num) (n:num) = 0) [15]
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [LE_MULT_RCANCEL; MULT_EQ_0]),11,14;
        1 <=
        (SUC:num->num) (n:num) * (FACT:num->num) (n:num) -
        (FACT:num->num) (n:num) [16]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term "1 * x <= SUC n * x /\\ ~(n * x = 0) ==> 1 <= SUC n * x - x"))),11,15;
        1 <= (FACT:num->num) ((n:num) + 1) - (FACT:num->num) (n:num) [17]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM ADD1; FACT]),11,16;
        (real_le:real->real->bool) ((real_of_num:num->real)1)
        ((real_of_num:num->real)10) /\
        1 <= (FACT:num->num) ((n:num) + 1) - (FACT:num->num) (n:num) [18]
          by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),11,17;
        (real_le:real->real->bool)
        ((real_pow:real->num->real) ((real_of_num:num->real)10) 1)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) ((n:num) + 1) - (FACT:num->num) (n:num))) [19]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_POW_MONO),11,18;
        (real_le:real->real->bool) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) ((real_of_num:num->real)10) 1) /\
        (real_le:real->real->bool)
        ((real_pow:real->num->real) ((real_of_num:num->real)10) 1)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) ((n:num) + 1) - (FACT:num->num) (n:num))) [20]
          by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),11,12,19;
        ?(y:real).
            (real_le:real->real->bool) ((real_of_num:num->real)2)
            (y:real) /\
            (real_le:real->real->bool) (y:real)
            ((real_pow:real->num->real) ((real_of_num:num->real)10)
            ((FACT:num->num) ((n:num) + 1) - (FACT:num->num) (n:num))) [21]
          by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "&10 pow 1")),11,20;
        (real_le:real->real->bool) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) ((n:num) + 1) - (FACT:num->num) (n:num))) [22]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LE_TRANS),11,21;
        (real_le:real->real->bool) ((real_of_num:num->real)2)
        ((real_div:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)10)
         ((FACT:num->num) ((n:num) + 1)))
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) (n:num)))) [23]
          by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [GSYM REAL_POW_SUB; REAL_OF_NUM_EQ; ARITH; FACT_MONO; LE_ADD]),11,22;
        (real_le:real->real->bool) ((real_of_num:num->real)2)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)10)
         ((FACT:num->num) ((n:num) + 1)))
        ((real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) (n:num))))) [24]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM real_div]),11,23;
        (real_le:real->real->bool) ((real_of_num:num->real)2)
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)10)
         ((FACT:num->num) (n:num))))
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) ((n:num) + 1)))) [25]
          by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),11,24;
        (real_le:real->real->bool)
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) ((n:num) + 1))))
        ((real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) (n:num)))) [26]
          by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [REAL_LE_LDIV_EQ; REAL_POW_LT; REAL_OF_NUM_LT; ARITH]),11,25;
        (real_le:real->real->bool)
        ((sum:(num->bool)->(num->real)->real)
         ((n:num) + 1..((n:num) + 1) + (d:num))
        (\(k:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) ((real_of_num:num->real)10)
             ((FACT:num->num) (k:num)))))
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) ((n:num) + 1))))
        ==> (real_le:real->real->bool)
            ((sum:(num->bool)->(num->real)->real)
             ((n:num) + 1..((n:num) + 1) + (d:num))
            (\(k:num).
                 (real_div:real->real->real) ((real_of_num:num->real)1)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)10)
                 ((FACT:num->num) (k:num)))))
            ((real_inv:real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)10)
            ((FACT:num->num) (n:num)))) [27]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "a <= b ==> x <= a ==> x <= b"))),11,26;
        (~((n:num) + 1 = 0)
         ==> (real_le:real->real->bool)
             ((sum:(num->bool)->(num->real)->real)
              ((n:num) + 1..((n:num) + 1) + (d:num))
             (\(k:num).
                  (real_div:real->real->real)
                  ((real_of_num:num->real)1)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)10)
                  ((FACT:num->num) (k:num)))))
             ((real_div:real->real->real) ((real_of_num:num->real)2)
             ((real_pow:real->num->real) ((real_of_num:num->real)10)
             ((FACT:num->num) ((n:num) + 1)))))
        ==> (real_le:real->real->bool)
            ((sum:(num->bool)->(num->real)->real)
             ((n:num) + 1..((n:num) + 1) + (d:num))
            (\(k:num).
                 (real_div:real->real->real) ((real_of_num:num->real)1)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)10)
                 ((FACT:num->num) (k:num)))))
            ((real_inv:real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)10)
            ((FACT:num->num) (n:num)))) [28]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_EQ_0; ARITH]),11,27;
        (real_le:real->real->bool)
        ((sum:(num->bool)->(num->real)->real)
         ((n:num) + 1..((n:num) + 1) + (d:num))
        (\(k:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) ((real_of_num:num->real)10)
             ((FACT:num->num) (k:num)))))
        ((real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) (n:num)))) [29]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n + 1")))),8,11,28;
        (real_le:real->real->bool)
        ((sum:(num->bool)->(num->real)->real)
         ((n:num) + 1..(n:num) + (SUC:num->num) (d:num))
        (\(k:num).
             (real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)10)
             ((FACT:num->num) (k:num))))))
        ((real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) (n:num)))) [30]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "n + SUC d = (n + 1) + d"); GSYM real_div]),8,11,29;
        (real_le:real->real->bool)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)1)
         ((real_inv:real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)10)
         ((FACT:num->num) (n:num)))))
        ((sum:(num->bool)->(num->real)->real)
         ((n:num) + 1..(n:num) + (SUC:num->num) (d:num))
        (\(k:num).
             (real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)10)
             ((FACT:num->num) (k:num)))))))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) (n:num))))) [31]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "y <= x ==> &1 * x + y <= &2 * x"))),8,11,30;
        (real_le:real->real->bool)
        ((real_add:real->real->real)
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) ((real_of_num:num->real)10)
         ((FACT:num->num) (n:num))))
        ((sum:(num->bool)->(num->real)->real)
         ((n:num) + 1..(n:num) + (SUC:num->num) (d:num))
        (\(k:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) ((real_of_num:num->real)10)
             ((FACT:num->num) (k:num))))))
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) (n:num)))) [32]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [real_div]),8,11,31;
        (real_le:real->real->bool)
        ((sum:(num->bool)->(num->real)->real)
         ((n:num)..(n:num) + (SUC:num->num) (d:num))
        (\(k:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) ((real_of_num:num->real)10)
             ((FACT:num->num) (k:num)))))
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) (n:num)))) [33]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [SUM_CLAUSES_LEFT; LE_ADD]),8,11,32;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),8,11,33;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),8,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),8,9;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,7;
|miz}));;

let LIOUVILLE_PSUM_BOUND = Miz3_inline.prove
 (`!n d. ~(n = 0)
         ==> sum(n,d) (\k. &1 / &10 pow FACT k) <= &2 / &10 pow (FACT n)`,
  ("@binding:100/liouville.ml:279:4:LIOUVILLE_PSUM_BOUND:0", {miz|!(n:num) (d:num).
    ~((n:num) = 0)
    ==> (real_le:real->real->bool)
        ((psum:num#num->(num->real)->real) ((n:num),(d:num))
        (\(k:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) ((real_of_num:num->real)10)
             ((FACT:num->num) (k:num)))))
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) (n:num)))) [1]
proof
  !(d:num) (n:num).
      ~((n:num) = 0)
      ==> (real_le:real->real->bool)
          ((psum:num#num->(num->real)->real) ((n:num),(d:num))
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num)))))
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (n:num)))) [2]
  proof
    let d n be num;
    assume ~((n:num) = 0) [3];
    (d:num) = 0
    ==> (real_le:real->real->bool)
        ((psum:num#num->(num->real)->real) ((n:num),(d:num))
        (\(k:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) ((real_of_num:num->real)10)
             ((FACT:num->num) (k:num)))))
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) (n:num)))) [4]
    proof
      assume (d:num) = 0 [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [sum; REAL_LE_DIV; REAL_POW_LE; REAL_POS]),3,5;
    ~((d:num) = 0)
    ==> (real_le:real->real->bool)
        ((psum:num#num->(num->real)->real) ((n:num),(d:num))
        (\(k:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) ((real_of_num:num->real)10)
             ((FACT:num->num) (k:num)))))
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) (n:num)))) [6]
    proof
      assume ~((d:num) = 0) [7];
      (real_le:real->real->bool)
      ((sum:(num->bool)->(num->real)->real)
       ((n:num)..(n:num) + (d:num) - 1)
      (\(k:num).
           (real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real) ((real_of_num:num->real)10)
           ((FACT:num->num) (k:num)))))
      ((real_div:real->real->real) ((real_of_num:num->real)2)
      ((real_pow:real->num->real) ((real_of_num:num->real)10)
      ((FACT:num->num) (n:num)))) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [LIOUVILLE_SUM_BOUND]),3,7;
      (real_le:real->real->bool)
      ((sum:(num->bool)->(num->real)->real)
       ((n:num)..((n:num) + (d:num)) - 1)
      (\(k:num).
           (real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real) ((real_of_num:num->real)10)
           ((FACT:num->num) (k:num)))))
      ((real_div:real->real->real) ((real_of_num:num->real)2)
      ((real_pow:real->num->real) ((real_of_num:num->real)10)
      ((FACT:num->num) (n:num)))) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "~(d = 0) ==> (n + d) - 1 = n + (d - 1)")]),3,7,8;
      (real_le:real->real->bool)
      ((psum:num#num->(num->real)->real) ((n:num),(d:num))
      (\(k:num).
           (real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real) ((real_of_num:num->real)10)
           ((FACT:num->num) (k:num)))))
      ((real_div:real->real->real) ((real_of_num:num->real)2)
      ((real_pow:real->num->real) ((real_of_num:num->real)10)
      ((FACT:num->num) (n:num)))) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [PSUM_SUM_NUMSEG]),3,7,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [sum; REAL_LE_DIV; REAL_POW_LE; REAL_POS]),3,7,10;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "d = 0")),3,4,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let LIOUVILLE_SUMS = Miz3_inline.prove
 (`(\k. &1 / &10 pow FACT k) sums liouville`,
  ("@binding:100/liouville.ml:288:4:LIOUVILLE_SUMS:0", {miz|(\(k:num).
     (real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) ((real_of_num:num->real)10)
     ((FACT:num->num) (k:num)))) sums
(liouville:real) [1]
proof
  !(e:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
      ==> (?(N:num).
               !(m:num) (n:num).
                   (m:num) >= (N:num)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((psum:num#num->(num->real)->real)
                        ((m:num),(n:num))
                       (\(k:num).
                            (real_div:real->real->real)
                            ((real_of_num:num->real)1)
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)10)
                            ((FACT:num->num) (k:num))))))
                       (e:real)) [2]
  proof
    let e be real;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (?(N:num).
             !(m:num) (n:num).
                 (m:num) >= (N:num)
                 ==> (real_lt:real->real->bool)
                     ((real_abs:real->real)
                     ((psum:num#num->(num->real)->real)
                      ((m:num),(n:num))
                     (\(k:num).
                          (real_div:real->real->real)
                          ((real_of_num:num->real)1)
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)10)
                          ((FACT:num->num) (k:num))))))
                     (e:real)) [3]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real) [4];
      !(N:num).
          (real_le:real->real->bool) ((real_inv:real->real) (e:real))
          ((real_of_num:num->real)(N:num))
          ==> (?(N:num).
                   !(m:num) (n:num).
                       (m:num) >= (N:num)
                       ==> (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((psum:num#num->(num->real)->real)
                            ((m:num),(n:num))
                           (\(k:num).
                                (real_div:real->real->real)
                                ((real_of_num:num->real)1)
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)10)
                                ((FACT:num->num) (k:num))))))
                           (e:real)) [5]
      proof
        let N be num;
        assume (real_le:real->real->bool)
               ((real_inv:real->real) (e:real))
               ((real_of_num:num->real)(N:num)) [6];
        !(m:num) (n:num).
            2 * (N:num) + 1 <= (m:num)
            ==> (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((psum:num#num->(num->real)->real) ((m:num),(n:num))
                (\(k:num).
                     (real_div:real->real->real)
                     ((real_of_num:num->real)1)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)10)
                     ((FACT:num->num) (k:num))))))
                (e:real) [7]
        proof
          let m n be num;
          assume 2 * (N:num) + 1 <= (m:num) [8];
          2 * (N:num) + 1 <= (m:num) ==> ~((m:num) = 0) [9]
            by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),4,6;
          ~((m:num) = 0) [10]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "2 * N + 1 <= m")),4,6,8,9;
          (real_le:real->real->bool)
          ((psum:num#num->(num->real)->real) ((m:num),(n:num))
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num)))))
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (m:num)))) [11]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LIOUVILLE_PSUM_BOUND),4,6,8,10;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((psum:num#num->(num->real)->real) ((m:num),(n:num))
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num))))) /\
          (real_le:real->real->bool)
          ((psum:num#num->(num->real)->real) ((m:num),(n:num))
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num)))))
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (m:num)))) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [SUM_POS; REAL_LE_DIV; REAL_POW_LE; REAL_POS]),4,6,8,11;
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((psum:num#num->(num->real)->real) ((m:num),(n:num))
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num))))))
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (m:num)))) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= x /\\ x <= a ==> abs x <= a"))),4,6,8,12;
          (real_le:real->real->bool) ((real_inv:real->real) (e:real))
          ((real_of_num:num->real)(N:num))
          ==> (real_lt:real->real->bool)
              ((real_inv:real->real) (e:real))
              ((real_add:real->real->real)
               ((real_of_num:num->real)(N:num))
              ((real_inv:real->real) ((real_of_num:num->real)2))) [14]
            by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,8;
          (real_lt:real->real->bool) ((real_inv:real->real) (e:real))
          ((real_add:real->real->real) ((real_of_num:num->real)(N:num))
          ((real_inv:real->real) ((real_of_num:num->real)2))) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "inv(e) <= &N")),4,6,8,14;
          (real_lt:real->real->bool) ((real_of_num:num->real)1)
          ((real_mul:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(N:num))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2)))
          (e:real)) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [GSYM REAL_LT_LDIV_EQ; real_div; REAL_MUL_LID]),4,6,8,15;
          (real_lt:real->real->bool) ((real_of_num:num->real)2)
          ((real_mul:real->real->real) (e:real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_of_num:num->real)(N:num)))
          ((real_of_num:num->real)1))) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "&1 < (n + &1 / &2) * e ==> &2 < e * (&2 * n + &1)"))),4,6,8,16;
          (real_lt:real->real->bool) ((real_of_num:num->real)2)
          ((real_mul:real->real->real) (e:real)
          ((real_of_num:num->real)(2 * (N:num) + 1))) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL]),4,6,8,17;
          (m:num) <= 10 EXP (m:num) [19]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMP_TAC [EXP_LE_REFL; ARITH]),4,6,8;
          (m:num) <= 10 EXP (m:num) /\
          10 EXP (m:num) <= 10 EXP (FACT:num->num) (m:num) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FACT_LE_REFL; LE_EXP; ARITH]),4,6,8,19;
          ?(n:num).
              (m:num) <= (n:num) /\
              (n:num) <= 10 EXP (FACT:num->num) (m:num) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "10 EXP m")),4,6,8,20;
          (m:num) <= 10 EXP (FACT:num->num) (m:num) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),4,6,8,21;
          2 * (N:num) + 1 <= (m:num) /\
          (m:num) <= 10 EXP (FACT:num->num) (m:num) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,6,8,22;
          ?(n:num).
              2 * (N:num) + 1 <= (n:num) /\
              (n:num) <= 10 EXP (FACT:num->num) (m:num) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "m:num")),4,6,8,23;
          2 * (N:num) + 1 <= 10 EXP (FACT:num->num) (m:num) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),4,6,8,24;
          (real_le:real->real->bool)
          ((real_of_num:num->real)(2 * (N:num) + 1))
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (m:num))) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_POW; REAL_OF_NUM_LE]),4,6,8,25;
          (real_le:real->real->bool)
          ((real_mul:real->real->real) (e:real)
          ((real_of_num:num->real)(2 * (N:num) + 1)))
          ((real_mul:real->real->real) (e:real)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (m:num)))) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_LMUL_EQ]),4,6,8,26;
          (real_lt:real->real->bool) ((real_of_num:num->real)2)
          ((real_mul:real->real->real) (e:real)
          ((real_of_num:num->real)(2 * (N:num) + 1))) /\
          (real_le:real->real->bool)
          ((real_mul:real->real->real) (e:real)
          ((real_of_num:num->real)(2 * (N:num) + 1)))
          ((real_mul:real->real->real) (e:real)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (m:num)))) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,6,8,18,27;
          ?(y:real).
              (real_lt:real->real->bool) ((real_of_num:num->real)2)
              (y:real) /\
              (real_le:real->real->bool) (y:real)
              ((real_mul:real->real->real) (e:real)
              ((real_pow:real->num->real) ((real_of_num:num->real)10)
              ((FACT:num->num) (m:num)))) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "e * &(2 * N + 1)")),4,6,8,28;
          (real_lt:real->real->bool) ((real_of_num:num->real)2)
          ((real_mul:real->real->real) (e:real)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (m:num)))) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LTE_TRANS),4,6,8,29;
          (real_lt:real->real->bool)
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (m:num))))
          (e:real) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [REAL_LT_LDIV_EQ; REAL_POW_LT; REAL_OF_NUM_LT; ARITH]),4,6,8,30;
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((psum:num#num->(num->real)->real) ((m:num),(n:num))
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num))))))
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (m:num)))) /\
          (real_lt:real->real->bool)
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (m:num))))
          (e:real) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,6,8,13,31;
          ?(y:real).
              (real_le:real->real->bool)
              ((real_abs:real->real)
              ((psum:num#num->(num->real)->real) ((m:num),(n:num))
              (\(k:num).
                   (real_div:real->real->real)
                   ((real_of_num:num->real)1)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)10)
                   ((FACT:num->num) (k:num))))))
              (y:real) /\
              (real_lt:real->real->bool) (y:real) (e:real) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 / &10 pow (FACT m)")),4,6,8,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),4,6,8,33;
        !(m:num) (n:num).
            (m:num) >= 2 * (N:num) + 1
            ==> (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((psum:num#num->(num->real)->real) ((m:num),(n:num))
                (\(k:num).
                     (real_div:real->real->real)
                     ((real_of_num:num->real)1)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)10)
                     ((FACT:num->num) (k:num))))))
                (e:real) [34]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GE]),4,6,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "2 * N + 1")),4,6,34;
      (?(n:num).
           (real_le:real->real->bool) ((real_inv:real->real) (e:real))
           ((real_of_num:num->real)(n:num)))
      ==> (?(N:num).
               !(m:num) (n:num).
                   (m:num) >= (N:num)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((psum:num#num->(num->real)->real)
                        ((m:num),(n:num))
                       (\(k:num).
                            (real_div:real->real->real)
                            ((real_of_num:num->real)1)
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)10)
                            ((FACT:num->num) (k:num))))))
                       (e:real)) [35]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "N:num"))),4,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "inv(e)") REAL_ARCH_SIMPLE)),4,35;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  (summable:(num->real)->bool)
  (\(k:num).
       (real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_pow:real->num->real) ((real_of_num:num->real)10)
       ((FACT:num->num) (k:num)))) [36]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SER_CAUCHY]),2;
  (\(k:num).
       (real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_pow:real->num->real) ((real_of_num:num->real)10)
       ((FACT:num->num) (k:num)))) sums
  (suminf:(num->real)->real)
  (\(n:num).
       (real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_pow:real->num->real) ((real_of_num:num->real)10)
       ((FACT:num->num) (n:num)))) [37]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SUMMABLE_SUM),36;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [liouville]),37;
|miz}));;

let LIOUVILLE_PSUM_LE = Miz3_inline.prove
 (`!n. sum(0,n) (\k. &1 / &10 pow FACT k) <= liouville`,
  ("@binding:100/liouville.ml:316:4:LIOUVILLE_PSUM_LE:0", {miz|!(n:num).
    (real_le:real->real->bool)
    ((psum:num#num->(num->real)->real) (0,(n:num))
    (\(k:num).
         (real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) ((real_of_num:num->real)10)
         ((FACT:num->num) (k:num)))))
    (liouville:real) [1]
proof
  let n be num;
  !(m:num).
      (m:num) >= (n:num)
      ==> (real_le:real->real->bool)
          ((psum:num#num->(num->real)->real) (0,(n:num))
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num)))))
          ((psum:num#num->(num->real)->real) (0,(m:num))
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num))))) [2]
  proof
    let m be num;
    !(d:num).
        (real_le:real->real->bool)
        ((psum:num#num->(num->real)->real) (0,(n:num))
        (\(k:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) ((real_of_num:num->real)10)
             ((FACT:num->num) (k:num)))))
        ((psum:num#num->(num->real)->real) (0,(n:num) + (d:num))
        (\(k:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) ((real_of_num:num->real)10)
             ((FACT:num->num) (k:num))))) [3]
    proof
      let d be num;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((psum:num#num->(num->real)->real) ((n:num),(d:num))
      (\(k:num).
           (real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real) ((real_of_num:num->real)10)
           ((FACT:num->num) (k:num))))) [4]
        by SIMP_TAC [SUM_POS; REAL_LE_DIV; REAL_POW_LE; REAL_POS];
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM SUM_SPLIT; ADD_CLAUSES; REAL_LE_ADDR]),4;
    (?(d:num). (m:num) = (n:num) + (d:num))
    ==> (real_le:real->real->bool)
        ((psum:num#num->(num->real)->real) (0,(n:num))
        (\(k:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) ((real_of_num:num->real)10)
             ((FACT:num->num) (k:num)))))
        ((psum:num#num->(num->real)->real) (0,(m:num))
        (\(k:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) ((real_of_num:num->real)10)
             ((FACT:num->num) (k:num))))) [5]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST_ALL_TAC)),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GE; LE_EXISTS]),5;
  !(n':num).
      (n':num) >= (n:num)
      ==> (real_le:real->real->bool)
          ((psum:num#num->(num->real)->real) (0,(n:num))
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num)))))
          ((psum:num#num->(num->real)->real) (0,(n':num))
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num))))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "m:num")),2;
  ?(N:num).
      !(n':num).
          (n':num) >= (N:num)
          ==> (real_le:real->real->bool)
              ((psum:num#num->(num->real)->real) (0,(n:num))
              (\(k:num).
                   (real_div:real->real->real)
                   ((real_of_num:num->real)1)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)10)
                   ((FACT:num->num) (k:num)))))
              ((psum:num#num->(num->real)->real) (0,(n':num))
              (\(k:num).
                   (real_div:real->real->real)
                   ((real_of_num:num->real)1)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)10)
                   ((FACT:num->num) (k:num))))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "n:num")),6;
  (\(j:num).
       (psum:num#num->(num->real)->real) (0,(n:num))
       (\(k:num).
            (real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_pow:real->num->real) ((real_of_num:num->real)10)
            ((FACT:num->num) (k:num))))) tends_num_real
  (psum:num#num->(num->real)->real) (0,(n:num))
  (\(k:num).
       (real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_pow:real->num->real) ((real_of_num:num->real)10)
       ((FACT:num->num) (k:num)))) /\
  (\(n:num).
       (psum:num#num->(num->real)->real) (0,(n:num))
       (\(k:num).
            (real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_pow:real->num->real) ((real_of_num:num->real)10)
            ((FACT:num->num) (k:num))))) tends_num_real
  (liouville:real) /\
  (?(N:num).
       !(n':num).
           (n':num) >= (N:num)
           ==> (real_le:real->real->bool)
               ((\(j:num).
                     (psum:num#num->(num->real)->real) (0,(n:num))
                     (\(k:num).
                          (real_div:real->real->real)
                          ((real_of_num:num->real)1)
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)10)
                          ((FACT:num->num) (k:num)))))
               (n':num))
               ((\(n:num).
                     (psum:num#num->(num->real)->real) (0,(n:num))
                     (\(k:num).
                          (real_div:real->real->real)
                          ((real_of_num:num->real)1)
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)10)
                          ((FACT:num->num) (k:num)))))
               (n':num))) [8]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SEQ_CONST; GSYM sums; LIOUVILLE_SUMS])),7;
  ?(g:num->real).
      (\(j:num).
           (psum:num#num->(num->real)->real) (0,(n:num))
           (\(k:num).
                (real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_pow:real->num->real) ((real_of_num:num->real)10)
                ((FACT:num->num) (k:num))))) tends_num_real
      (psum:num#num->(num->real)->real) (0,(n:num))
      (\(k:num).
           (real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real) ((real_of_num:num->real)10)
           ((FACT:num->num) (k:num)))) /\
      (g:num->real) tends_num_real (liouville:real) /\
      (?(N:num).
           !(n':num).
               (n':num) >= (N:num)
               ==> (real_le:real->real->bool)
                   ((\(j:num).
                         (psum:num#num->(num->real)->real) (0,(n:num))
                         (\(k:num).
                              (real_div:real->real->real)
                              ((real_of_num:num->real)1)
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)10)
                              ((FACT:num->num) (k:num)))))
                   (n':num))
                   ((g:num->real) (n':num))) [9]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\n:num. sum(0,n) (\\k. &1 / &10 pow FACT k)"))),8;
  ?(f:num->real) (g:num->real).
      (f:num->real) tends_num_real
      (psum:num#num->(num->real)->real) (0,(n:num))
      (\(k:num).
           (real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real) ((real_of_num:num->real)10)
           ((FACT:num->num) (k:num)))) /\
      (g:num->real) tends_num_real (liouville:real) /\
      (?(N:num).
           !(n:num).
               (n:num) >= (N:num)
               ==> (real_le:real->real->bool) ((f:num->real) (n:num))
                   ((g:num->real) (n:num))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\j:num. sum(0,n) (\\k. &1 / &10 pow FACT k)")),9;
  (real_le:real->real->bool)
  ((psum:num#num->(num->real)->real) (0,(n:num))
  (\(k:num).
       (real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_pow:real->num->real) ((real_of_num:num->real)10)
       ((FACT:num->num) (k:num)))))
  (liouville:real) [11]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SEQ_LE),10;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [suminf]),11;
|miz}));;

let LIOUVILLE_PSUM_LT = Miz3_inline.prove
 (`!n. sum(0,n) (\k. &1 / &10 pow FACT k) < liouville`,
  ("@binding:100/liouville.ml:327:4:LIOUVILLE_PSUM_LT:0", {miz|!(n:num).
    (real_lt:real->real->bool)
    ((psum:num#num->(num->real)->real) (0,(n:num))
    (\(k:num).
         (real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) ((real_of_num:num->real)10)
         ((FACT:num->num) (k:num)))))
    (liouville:real) [1]
proof
  let n be num;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_pow:real->num->real) ((real_of_num:num->real)10)
  ((FACT:num->num) (0 + (n:num))))) [2]
    by SIMP_TAC [REAL_LT_DIV; REAL_POW_LT; REAL_OF_NUM_LT; ARITH];
  (real_le:real->real->bool)
  ((real_add:real->real->real)
   ((psum:num#num->(num->real)->real) (0,(n:num))
   (\(k:num).
        (real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) (k:num)))))
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_pow:real->num->real) ((real_of_num:num->real)10)
  ((FACT:num->num) (0 + (n:num))))))
  (liouville:real)
  ==> (real_lt:real->real->bool)
      ((psum:num#num->(num->real)->real) (0,(n:num))
      (\(k:num).
           (real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real) ((real_of_num:num->real)10)
           ((FACT:num->num) (k:num)))))
      (liouville:real) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 < e ==> x + e <= y ==> x < y"))),2;
  (real_le:real->real->bool)
  ((psum:num#num->(num->real)->real) (0,(SUC:num->num) (n:num))
  (\(k:num).
       (real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_pow:real->num->real) ((real_of_num:num->real)10)
       ((FACT:num->num) (k:num)))))
  (liouville:real)
  ==> (real_lt:real->real->bool)
      ((psum:num#num->(num->real)->real) (0,(n:num))
      (\(k:num).
           (real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real) ((real_of_num:num->real)10)
           ((FACT:num->num) (k:num)))))
      (liouville:real) [4] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [sum]),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "SUC n") LIOUVILLE_PSUM_LE)),4;
|miz}));;

let LIOVILLE_PSUM_DIFF = Miz3_inline.prove
 (`!n. ~(n = 0)
       ==> liouville
             <= sum(0,n) (\k. &1 / &10 pow FACT k) + &2 / &10 pow (FACT n)`,
  ("@binding:100/liouville.ml:333:4:LIOVILLE_PSUM_DIFF:0", {miz|!(n:num).
    ~((n:num) = 0)
    ==> (real_le:real->real->bool) (liouville:real)
        ((real_add:real->real->real)
         ((psum:num#num->(num->real)->real) (0,(n:num))
         (\(k:num).
              (real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_pow:real->num->real) ((real_of_num:num->real)10)
              ((FACT:num->num) (k:num)))))
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) (n:num))))) [1]
proof
  let n be num;
  ~((n:num) = 0)
  ==> (real_le:real->real->bool) (liouville:real)
      ((real_add:real->real->real)
       ((psum:num#num->(num->real)->real) (0,(n:num))
       (\(k:num).
            (real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_pow:real->num->real) ((real_of_num:num->real)10)
            ((FACT:num->num) (k:num)))))
      ((real_div:real->real->real) ((real_of_num:num->real)2)
      ((real_pow:real->num->real) ((real_of_num:num->real)10)
      ((FACT:num->num) (n:num))))) [2]
  proof
    assume ~((n:num) = 0) [3];
    !(m:num).
        (m:num) >= (n:num)
        ==> (real_le:real->real->bool)
            ((psum:num#num->(num->real)->real) (0,(m:num))
            (\(k:num).
                 (real_div:real->real->real) ((real_of_num:num->real)1)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)10)
                 ((FACT:num->num) (k:num)))))
            ((real_add:real->real->real)
             ((psum:num#num->(num->real)->real) (0,(n:num))
             (\(k:num).
                  (real_div:real->real->real)
                  ((real_of_num:num->real)1)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)10)
                  ((FACT:num->num) (k:num)))))
            ((real_div:real->real->real) ((real_of_num:num->real)2)
            ((real_pow:real->num->real) ((real_of_num:num->real)10)
            ((FACT:num->num) (n:num))))) [4]
    proof
      let m be num;
      !(d:num).
          (real_le:real->real->bool)
          ((psum:num#num->(num->real)->real) (0,(n:num) + (d:num))
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num)))))
          ((real_add:real->real->real)
           ((psum:num#num->(num->real)->real) (0,(n:num))
           (\(k:num).
                (real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_pow:real->num->real) ((real_of_num:num->real)10)
                ((FACT:num->num) (k:num)))))
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (n:num))))) [5]
      proof
        let d be num;
        (real_le:real->real->bool)
        ((psum:num#num->(num->real)->real) (0 + (n:num),(d:num))
        (\(k:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) ((real_of_num:num->real)10)
             ((FACT:num->num) (k:num)))))
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) (n:num)))) [6]
          by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [ADD_CLAUSES; LIOUVILLE_PSUM_BOUND]),3;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM SUM_SPLIT; REAL_LE_LADD]),3,6;
      (?(d:num). (m:num) = (n:num) + (d:num))
      ==> (real_le:real->real->bool)
          ((psum:num#num->(num->real)->real) (0,(m:num))
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num)))))
          ((real_add:real->real->real)
           ((psum:num#num->(num->real)->real) (0,(n:num))
           (\(k:num).
                (real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_pow:real->num->real) ((real_of_num:num->real)10)
                ((FACT:num->num) (k:num)))))
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (n:num))))) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST_ALL_TAC)),3,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [GE; LE_EXISTS]),3,7;
    !(n':num).
        (n':num) >= (n:num)
        ==> (real_le:real->real->bool)
            ((psum:num#num->(num->real)->real) (0,(n':num))
            (\(k:num).
                 (real_div:real->real->real) ((real_of_num:num->real)1)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)10)
                 ((FACT:num->num) (k:num)))))
            ((real_add:real->real->real)
             ((psum:num#num->(num->real)->real) (0,(n:num))
             (\(k:num).
                  (real_div:real->real->real)
                  ((real_of_num:num->real)1)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)10)
                  ((FACT:num->num) (k:num)))))
            ((real_div:real->real->real) ((real_of_num:num->real)2)
            ((real_pow:real->num->real) ((real_of_num:num->real)10)
            ((FACT:num->num) (n:num))))) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "m:num")),3,4;
    ?(N:num).
        !(n':num).
            (n':num) >= (N:num)
            ==> (real_le:real->real->bool)
                ((psum:num#num->(num->real)->real) (0,(n':num))
                (\(k:num).
                     (real_div:real->real->real)
                     ((real_of_num:num->real)1)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)10)
                     ((FACT:num->num) (k:num)))))
                ((real_add:real->real->real)
                 ((psum:num#num->(num->real)->real) (0,(n:num))
                 (\(k:num).
                      (real_div:real->real->real)
                      ((real_of_num:num->real)1)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)10)
                      ((FACT:num->num) (k:num)))))
                ((real_div:real->real->real) ((real_of_num:num->real)2)
                ((real_pow:real->num->real) ((real_of_num:num->real)10)
                ((FACT:num->num) (n:num))))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "n:num")),3,8;
    (\(n:num).
         (psum:num#num->(num->real)->real) (0,(n:num))
         (\(k:num).
              (real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_pow:real->num->real) ((real_of_num:num->real)10)
              ((FACT:num->num) (k:num))))) tends_num_real
    (liouville:real) /\
    (\(j:num).
         (real_add:real->real->real)
         ((psum:num#num->(num->real)->real) (0,(n:num))
         (\(k:num).
              (real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_pow:real->num->real) ((real_of_num:num->real)10)
              ((FACT:num->num) (k:num)))))
         ((real_div:real->real->real) ((real_of_num:num->real)2)
         ((real_pow:real->num->real) ((real_of_num:num->real)10)
         ((FACT:num->num) (n:num))))) tends_num_real
    (real_add:real->real->real)
    ((psum:num#num->(num->real)->real) (0,(n:num))
    (\(k:num).
         (real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) ((real_of_num:num->real)10)
         ((FACT:num->num) (k:num)))))
    ((real_div:real->real->real) ((real_of_num:num->real)2)
    ((real_pow:real->num->real) ((real_of_num:num->real)10)
    ((FACT:num->num) (n:num)))) /\
    (?(N:num).
         !(n':num).
             (n':num) >= (N:num)
             ==> (real_le:real->real->bool)
                 ((\(n:num).
                       (psum:num#num->(num->real)->real) (0,(n:num))
                       (\(k:num).
                            (real_div:real->real->real)
                            ((real_of_num:num->real)1)
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)10)
                            ((FACT:num->num) (k:num)))))
                 (n':num))
                 ((\(j:num).
                       (real_add:real->real->real)
                       ((psum:num#num->(num->real)->real) (0,(n:num))
                       (\(k:num).
                            (real_div:real->real->real)
                            ((real_of_num:num->real)1)
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)10)
                            ((FACT:num->num) (k:num)))))
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)2)
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)10)
                       ((FACT:num->num) (n:num)))))
                 (n':num))) [10]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SEQ_CONST; GSYM sums; LIOUVILLE_SUMS])),3,9;
    ?(g:num->real).
        (\(n:num).
             (psum:num#num->(num->real)->real) (0,(n:num))
             (\(k:num).
                  (real_div:real->real->real)
                  ((real_of_num:num->real)1)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)10)
                  ((FACT:num->num) (k:num))))) tends_num_real
        (liouville:real) /\
        (g:num->real) tends_num_real
        (real_add:real->real->real)
        ((psum:num#num->(num->real)->real) (0,(n:num))
        (\(k:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) ((real_of_num:num->real)10)
             ((FACT:num->num) (k:num)))))
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) (n:num)))) /\
        (?(N:num).
             !(n:num).
                 (n:num) >= (N:num)
                 ==> (real_le:real->real->bool)
                     ((\(n:num).
                           (psum:num#num->(num->real)->real)
                           (0,(n:num))
                           (\(k:num).
                                (real_div:real->real->real)
                                ((real_of_num:num->real)1)
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)10)
                                ((FACT:num->num) (k:num)))))
                     (n:num))
                     ((g:num->real) (n:num))) [11]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term
     "\\j:num. sum (0,n) (\\k. &1 / &10 pow FACT k) + &2 / &10 pow FACT n"))),3,10;
    ?(f:num->real) (g:num->real).
        (f:num->real) tends_num_real (liouville:real) /\
        (g:num->real) tends_num_real
        (real_add:real->real->real)
        ((psum:num#num->(num->real)->real) (0,(n:num))
        (\(k:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) ((real_of_num:num->real)10)
             ((FACT:num->num) (k:num)))))
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) ((real_of_num:num->real)10)
        ((FACT:num->num) (n:num)))) /\
        (?(N:num).
             !(n:num).
                 (n:num) >= (N:num)
                 ==> (real_le:real->real->bool) ((f:num->real) (n:num))
                     ((g:num->real) (n:num))) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "\\n. sum(0,n) (\\k. &1 / &10 pow FACT k)")),3,11;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SEQ_LE),3,12;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Main proof.                                                               *)
(* ------------------------------------------------------------------------- *)

let TRANSCENDENTAL_LIOUVILLE = Miz3_inline.prove
 (`transcendental(liouville)`,
  ("@binding:100/liouville.ml:351:4:TRANSCENDENTAL_LIOUVILLE:0", {miz|(transcendental:real->bool) (liouville:real) [1]
proof
  !(c:real) (m:num).
      (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
      ==> (?(p:num) (q:num).
               ~((q:num) = 0) /\
               ~((real_div:real->real->real)
                 ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num)) =
                 (liouville:real) \/
                 (real_gt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (liouville:real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num)))))
                 ((real_div:real->real->real) (c:real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(q:num))
                 (m:num))))) [2]
  proof
    let c be real;
    let m be num;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
    ==> (?(p:num) (q:num).
             ~((q:num) = 0) /\
             ~((real_div:real->real->real)
               ((real_of_num:num->real)(p:num))
               ((real_of_num:num->real)(q:num)) =
               (liouville:real)) /\
             (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (liouville:real)
             ((real_div:real->real->real)
              ((real_of_num:num->real)(p:num))
             ((real_of_num:num->real)(q:num)))))
             ((real_div:real->real->real) (c:real)
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(q:num))
             (m:num)))) [3]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (c:real) [4];
      !(k:num).
          (real_lt:real->real->bool)
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          (c:real))
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          (k:num))
          ==> (?(p:num) (q:num).
                   ~((q:num) = 0) /\
                   ~((real_div:real->real->real)
                     ((real_of_num:num->real)(p:num))
                     ((real_of_num:num->real)(q:num)) =
                     (liouville:real)) /\
                   (real_le:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (liouville:real)
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)(p:num))
                   ((real_of_num:num->real)(q:num)))))
                   ((real_div:real->real->real) (c:real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(q:num))
                   (m:num)))) [5]
      proof
        let k be num;
        assume (real_lt:real->real->bool)
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               (c:real))
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               (k:num)) [6];
        !(n:num).
            (m:num) + (k:num) + 1 = (n:num)
            ==> (?(p:num) (q:num).
                     ~((q:num) = 0) /\
                     ~((real_div:real->real->real)
                       ((real_of_num:num->real)(p:num))
                       ((real_of_num:num->real)(q:num)) =
                       (liouville:real)) /\
                     (real_le:real->real->bool)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real) (liouville:real)
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)(p:num))
                     ((real_of_num:num->real)(q:num)))))
                     ((real_div:real->real->real) (c:real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(q:num))
                     (m:num)))) [7]
        proof
          let n be num;
          assume (m:num) + (k:num) + 1 = (n:num) [8];
          (sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
          (\(x:num).
               (real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_inv:real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)10)
                ((FACT:num->num) ((n:num) - 1))))
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) ((n:num) - 1))))
               ((real_inv:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (x:num))))) =
          (sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
          (\(k:num).
               (real_mul:real->real->real) ((real_of_num:num->real)1)
               ((real_inv:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num))))) [9]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMP_TAC [REAL_MUL_LINV; REAL_OF_NUM_EQ; REAL_POW_EQ_0; ARITH]),4,6,8;
          (sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
          (\(x:num).
               (real_mul:real->real->real)
               ((real_inv:real->real)
               ((real_of_num:num->real)(10 EXP
                                        (FACT:num->num) ((n:num) - 1))))
               ((real_of_num:num->real)(10 EXP
                                        ((FACT:num->num) ((n:num) - 1) -
                                         (FACT:num->num) (x:num))))) =
          (sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
          (\(k:num).
               (real_mul:real->real->real) ((real_of_num:num->real)1)
               ((real_inv:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num))))) [10] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC
  [GSYM REAL_OF_NUM_POW;
  REAL_POW_SUB;
  REAL_OF_NUM_EQ;
  ARITH;
  FACT_MONO;
  real_div;
  REAL_MUL_ASSOC]),4,6,8,9;
          (real_mul:real->real->real)
          ((real_inv:real->real)
          ((real_of_num:num->real)(10 EXP
                                   (FACT:num->num) ((n:num) - 1))))
          ((real_of_num:num->real)((nsum:(num->bool)->(num->num)->num)
                                   (0..(n:num) - 1)
                                  (\(i:num).
                                       10 EXP
                                       ((FACT:num->num) ((n:num) - 1) -
                                        (FACT:num->num) (i:num))))) =
          (sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
          (\(k:num).
               (real_mul:real->real->real) ((real_of_num:num->real)1)
               ((real_inv:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num))))) [11]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_SUM_NUMSEG; GSYM SUM_LMUL]),4,6,8,10;
          (real_mul:real->real->real)
          ((real_of_num:num->real)((nsum:(num->bool)->(num->num)->num)
                                   (0..(n:num) - 1)
                                  (\(i:num).
                                       10 EXP
                                       ((FACT:num->num) ((n:num) - 1) -
                                        (FACT:num->num) (i:num)))))
          ((real_inv:real->real)
          ((real_of_num:num->real)(10 EXP
                                   (FACT:num->num) ((n:num) - 1)))) =
          (sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
          (\(k:num).
               (real_mul:real->real->real) ((real_of_num:num->real)1)
               ((real_inv:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num))))) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM]),4,6,8,11;
          (real_div:real->real->real)
          ((real_of_num:num->real)((nsum:(num->bool)->(num->num)->num)
                                   (0..(n:num) - 1)
                                  (\(i:num).
                                       10 EXP
                                       ((FACT:num->num) ((n:num) - 1) -
                                        (FACT:num->num) (i:num)))))
          ((real_of_num:num->real)(10 EXP
                                   (FACT:num->num) ((n:num) - 1))) =
          (sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num)))) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [real_div]),4,6,8,12;
          ~((m:num) + (k:num) + 1 = 0) [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),4,6,8;
          ~((n:num) = 0) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXPAND_TAC "n"),4,6,8,14;
          (real_le:real->real->bool) (liouville:real)
          ((real_add:real->real->real)
           ((psum:num#num->(num->real)->real) (0,(n:num))
           (\(k:num).
                (real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_pow:real->num->real) ((real_of_num:num->real)10)
                ((FACT:num->num) (k:num)))))
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (n:num))))) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LIOVILLE_PSUM_DIFF),4,6,8,15;
          1 <= (FACT:num->num) ((m:num) + (k:num)) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [FACT_LT; ARITH_RULE (parse_term "1 <= x <=> 0 < x")]),4,6,8;
          (k:num) <= (k:num) + 1 /\
          1 <= (FACT:num->num) ((m:num) + (k:num)) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LE_ADD]),4,6,8,17;
          (k:num) * 1 <=
          ((k:num) + 1) * (FACT:num->num) ((m:num) + (k:num)) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_MULT2),4,6,8,18;
          (k:num) <=
          ((k:num) + 1) * (FACT:num->num) ((m:num) + (k:num)) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [ARITH_RULE (parse_term "k = k * 1")]),4,6,8,19;
          (k:num) + (FACT:num->num) ((m:num) + (k:num)) * (m:num) <=
          (SUC:num->num) ((m:num) + (k:num)) *
          (FACT:num->num) ((m:num) + (k:num)) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "k + f * m <= SUC(m + k) * f <=> k <= (k + 1) * f")]),4,6,8,20;
          (k:num) + (FACT:num->num) ((m:num) + (k:num)) * (m:num) <=
          (FACT:num->num) ((m:num) + (k:num) + 1) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [num_CONV (parse_term "1"); ADD_CLAUSES; FACT]),4,6,8,21;
          (k:num) +
          (FACT:num->num) (((m:num) + (k:num) + 1) - 1) * (m:num) <=
          (FACT:num->num) ((m:num) + (k:num) + 1) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "(m + k + 1) - 1 = m + k")]),4,6,8,22;
          (k:num) + (FACT:num->num) ((n:num) - 1) * (m:num) <=
          (FACT:num->num) (n:num) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXPAND_TAC "n"),4,6,8,23;
          10 EXP (k:num) *
          10 EXP ((FACT:num->num) ((n:num) - 1) * (m:num)) <=
          10 EXP (FACT:num->num) (n:num) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM EXP_ADD; LE_EXP; ARITH_EQ]),4,6,8,24;
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)10)
           (k:num))
          ((real_of_num:num->real)(10 EXP
                                   ((FACT:num->num) ((n:num) - 1) *
                                    (m:num)))))
          ((real_of_num:num->real)(10 EXP (FACT:num->num) (n:num))) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_LE]),4,6,8,25;
          (real_le:real->real->bool)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          (k:num))
          ((real_div:real->real->real)
           ((real_of_num:num->real)(10 EXP (FACT:num->num) (n:num)))
          ((real_of_num:num->real)(10 EXP
                                   ((FACT:num->num) ((n:num) - 1) *
                                    (m:num))))) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; LT_NZ; EXP_EQ_0; ARITH]),4,6,8,26;
          (real_le:real->real->bool)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          (k:num))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)(10 EXP (FACT:num->num) (n:num)))
          ((real_inv:real->real)
          ((real_of_num:num->real)(10 EXP
                                   ((FACT:num->num) ((n:num) - 1) *
                                    (m:num)))))) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM real_div]),4,6,8,27;
          (real_le:real->real->bool)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          (k:num))
          ((real_mul:real->real->real)
           ((real_inv:real->real)
           ((real_of_num:num->real)(10 EXP
                                    ((FACT:num->num) ((n:num) - 1) *
                                     (m:num)))))
          ((real_of_num:num->real)(10 EXP (FACT:num->num) (n:num)))) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),4,6,8,28;
          (real_le:real->real->bool)
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          (c:real))
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          (k:num)) /\
          (real_le:real->real->bool)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          (k:num))
          ((real_mul:real->real->real)
           ((real_inv:real->real)
           ((real_of_num:num->real)(10 EXP
                                    ((FACT:num->num) ((n:num) - 1) *
                                     (m:num)))))
          ((real_of_num:num->real)(10 EXP (FACT:num->num) (n:num)))) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_IMP_LE]),4,6,8,29;
          ?(y:real).
              (real_le:real->real->bool)
              ((real_div:real->real->real) ((real_of_num:num->real)2)
              (c:real))
              (y:real) /\
              (real_le:real->real->bool) (y:real)
              ((real_mul:real->real->real)
               ((real_inv:real->real)
               ((real_of_num:num->real)(10 EXP
                                        ((FACT:num->num) ((n:num) - 1) *
                                         (m:num)))))
              ((real_of_num:num->real)(10 EXP (FACT:num->num) (n:num)))) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "&10 pow k")),4,6,8,30;
          (real_le:real->real->bool)
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          (c:real))
          ((real_mul:real->real->real)
           ((real_inv:real->real)
           ((real_of_num:num->real)(10 EXP
                                    ((FACT:num->num) ((n:num) - 1) *
                                     (m:num)))))
          ((real_of_num:num->real)(10 EXP (FACT:num->num) (n:num)))) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),4,6,8,31;
          (real_le:real->real->bool) ((real_of_num:num->real)2)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_inv:real->real)
            ((real_of_num:num->real)(10 EXP
                                     ((FACT:num->num) ((n:num) - 1) *
                                      (m:num)))))
           ((real_of_num:num->real)(10 EXP (FACT:num->num) (n:num))))
          (c:real)) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [GSYM REAL_LE_LDIV_EQ]),4,6,8,32;
          (real_le:real->real->bool) ((real_of_num:num->real)2)
          ((real_mul:real->real->real) (c:real)
          ((real_mul:real->real->real)
           ((real_inv:real->real)
           ((real_of_num:num->real)(10 EXP
                                    ((FACT:num->num) ((n:num) - 1) *
                                     (m:num)))))
          ((real_of_num:num->real)(10 EXP (FACT:num->num) (n:num))))) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),4,6,8,33;
          (real_le:real->real->bool) ((real_of_num:num->real)2)
          ((real_mul:real->real->real)
           ((real_div:real->real->real) (c:real)
           ((real_of_num:num->real)(10 EXP
                                    ((FACT:num->num) ((n:num) - 1) *
                                     (m:num)))))
          ((real_of_num:num->real)(10 EXP (FACT:num->num) (n:num)))) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC]),4,6,8,34;
          (real_le:real->real->bool)
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_of_num:num->real)(10 EXP (FACT:num->num) (n:num))))
          ((real_div:real->real->real) (c:real)
          ((real_of_num:num->real)(10 EXP
                                   ((FACT:num->num) ((n:num) - 1) *
                                    (m:num))))) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LT_NZ; EXP_EQ_0; ARITH]),4,6,8,35;
          (real_le:real->real->bool)
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (n:num))))
          ((real_div:real->real->real) (c:real)
          ((real_pow:real->num->real)
           ((real_of_num:num->real)(10 EXP
                                    (FACT:num->num) ((n:num) - 1)))
          (m:num))) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_POW; GSYM EXP_MULT]),4,6,8,36;
          (real_le:real->real->bool) (liouville:real)
          ((real_add:real->real->real)
           ((psum:num#num->(num->real)->real) (0,(n:num))
           (\(k:num).
                (real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_pow:real->num->real) ((real_of_num:num->real)10)
                ((FACT:num->num) (k:num)))))
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (n:num))))) /\
          (real_le:real->real->bool)
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (n:num))))
          ((real_div:real->real->real) (c:real)
          ((real_pow:real->num->real)
           ((real_of_num:num->real)(10 EXP
                                    (FACT:num->num) ((n:num) - 1)))
          (m:num))) [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,6,8,16,37;
          (real_le:real->real->bool) (liouville:real)
          ((real_add:real->real->real)
           ((real_div:real->real->real) ((real_of_num:num->real)2)
           ((real_pow:real->num->real) ((real_of_num:num->real)10)
           ((FACT:num->num) (n:num))))
          ((psum:num#num->(num->real)->real) (0,(n:num))
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num)))))) /\
          (real_le:real->real->bool)
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (n:num))))
          ((real_div:real->real->real) (c:real)
          ((real_pow:real->num->real)
           ((real_of_num:num->real)(10 EXP
                                    (FACT:num->num) ((n:num) - 1)))
          (m:num))) [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ADD_SYM]),4,6,8,38;
          (real_le:real->real->bool)
          ((real_sub:real->real->real) (liouville:real)
          ((psum:num#num->(num->real)->real) (0,(n:num))
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num))))))
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (n:num)))) /\
          (real_le:real->real->bool)
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_of_num:num->real)10)
          ((FACT:num->num) (n:num))))
          ((real_div:real->real->real) (c:real)
          ((real_pow:real->num->real)
           ((real_of_num:num->real)(10 EXP
                                    (FACT:num->num) ((n:num) - 1)))
          (m:num))) [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_LE_SUB_RADD]),4,6,8,39;
          ?(y:real).
              (real_le:real->real->bool)
              ((real_sub:real->real->real) (liouville:real)
              ((psum:num#num->(num->real)->real) (0,(n:num))
              (\(k:num).
                   (real_div:real->real->real)
                   ((real_of_num:num->real)1)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)10)
                   ((FACT:num->num) (k:num))))))
              (y:real) /\
              (real_le:real->real->bool) (y:real)
              ((real_div:real->real->real) (c:real)
              ((real_pow:real->num->real)
               ((real_of_num:num->real)(10 EXP
                                        (FACT:num->num) ((n:num) - 1)))
              (m:num))) [41]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 / &10 pow (FACT n)")),4,6,8,40;
          (real_le:real->real->bool)
          ((real_sub:real->real->real) (liouville:real)
          ((psum:num#num->(num->real)->real) (0,(n:num))
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num))))))
          ((real_div:real->real->real) (c:real)
          ((real_pow:real->num->real)
           ((real_of_num:num->real)(10 EXP
                                    (FACT:num->num) ((n:num) - 1)))
          (m:num))) [42]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),4,6,8,41;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_sub:real->real->real) (liouville:real)
          ((psum:num#num->(num->real)->real) (0,(n:num))
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num)))))) /\
          (real_le:real->real->bool)
          ((real_sub:real->real->real) (liouville:real)
          ((psum:num#num->(num->real)->real) (0,(n:num))
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num))))))
          ((real_div:real->real->real) (c:real)
          ((real_pow:real->num->real)
           ((real_of_num:num->real)(10 EXP
                                    (FACT:num->num) ((n:num) - 1)))
          (m:num))) [43]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_SUB_LE; LIOUVILLE_PSUM_LE]),4,6,8,42;
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (liouville:real)
          ((psum:num#num->(num->real)->real) (0,(n:num))
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num)))))))
          ((real_div:real->real->real) (c:real)
          ((real_pow:real->num->real)
           ((real_of_num:num->real)(10 EXP
                                    (FACT:num->num) ((n:num) - 1)))
          (m:num))) [44]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= x /\\ x <= y ==> abs x <= y"))),4,6,8,43;
          ~((psum:num#num->(num->real)->real) (0,(n:num))
            (\(k:num).
                 (real_div:real->real->real) ((real_of_num:num->real)1)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)10)
                 ((FACT:num->num) (k:num)))) =
            (liouville:real)) /\
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (liouville:real)
          ((psum:num#num->(num->real)->real) (0,(n:num))
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num)))))))
          ((real_div:real->real->real) (c:real)
          ((real_pow:real->num->real)
           ((real_of_num:num->real)(10 EXP
                                    (FACT:num->num) ((n:num) - 1)))
          (m:num))) [45]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [LIOUVILLE_PSUM_LT; REAL_LT_IMP_NE]),4,6,8,44;
          (!(f:num->real).
               (psum:num#num->(num->real)->real) (0,(n:num))
               (f:num->real) =
               (sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
               (f:num->real))
          ==> ~((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
                (\(k:num).
                     (real_div:real->real->real)
                     ((real_of_num:num->real)1)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)10)
                     ((FACT:num->num) (k:num)))) =
                (liouville:real)) /\
              (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (liouville:real)
              ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
              (\(k:num).
                   (real_div:real->real->real)
                   ((real_of_num:num->real)1)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)10)
                   ((FACT:num->num) (k:num)))))))
              ((real_div:real->real->real) (c:real)
              ((real_pow:real->num->real)
               ((real_of_num:num->real)(10 EXP
                                        (FACT:num->num) ((n:num) - 1)))
              (m:num))) [46]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (fun th -> REWRITE_TAC [GSYM th])),4,6,8,45;
          (!(f:num->real).
               (psum:num#num->(num->real)->real)
               (0,(m:num) + (k:num) + 1)
               (f:num->real) =
               (sum:(num->bool)->(num->real)->real)
               (0..((m:num) + (k:num) + 1) - 1)
               (f:num->real))
          ==> ~((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
                (\(k:num).
                     (real_div:real->real->real)
                     ((real_of_num:num->real)1)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)10)
                     ((FACT:num->num) (k:num)))) =
                (liouville:real)) /\
              (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (liouville:real)
              ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
              (\(k:num).
                   (real_div:real->real->real)
                   ((real_of_num:num->real)1)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)10)
                   ((FACT:num->num) (k:num)))))))
              ((real_div:real->real->real) (c:real)
              ((real_pow:real->num->real)
               ((real_of_num:num->real)(10 EXP
                                        (FACT:num->num) ((n:num) - 1)))
              (m:num))) [47]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,6,8,46;
          (!(f:num->real).
               ~(0 = 0 /\ (m:num) + (k:num) + 1 = 0)
               ==> (psum:num#num->(num->real)->real)
                   (0,(m:num) + (k:num) + 1)
                   (f:num->real) =
                   (sum:(num->bool)->(num->real)->real)
                   (0..(0 + (m:num) + (k:num) + 1) - 1)
                   (f:num->real))
          ==> ~((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
                (\(k:num).
                     (real_div:real->real->real)
                     ((real_of_num:num->real)1)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)10)
                     ((FACT:num->num) (k:num)))) =
                (liouville:real)) /\
              (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (liouville:real)
              ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
              (\(k:num).
                   (real_div:real->real->real)
                   ((real_of_num:num->real)1)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)10)
                   ((FACT:num->num) (k:num)))))))
              ((real_div:real->real->real) (c:real)
              ((real_pow:real->num->real)
               ((real_of_num:num->real)(10 EXP
                                        (FACT:num->num) ((n:num) - 1)))
              (m:num))) [48]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD_EQ_0; ARITH; ADD_CLAUSES]),4,6,8,47;
          ~((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
            (\(k:num).
                 (real_div:real->real->real) ((real_of_num:num->real)1)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)10)
                 ((FACT:num->num) (k:num)))) =
            (liouville:real)) /\
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (liouville:real)
          ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
          (\(k:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) ((real_of_num:num->real)10)
               ((FACT:num->num) (k:num)))))))
          ((real_div:real->real->real) (c:real)
          ((real_pow:real->num->real)
           ((real_of_num:num->real)(10 EXP
                                    (FACT:num->num) ((n:num) - 1)))
          (m:num))) [49] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (GEN (parse_term "f:num->real")
     (SPECL
        [parse_term "f:num->real"; parse_term "0"; parse_term "m + k + 1"]
        PSUM_SUM_NUMSEG))),4,6,8,48;
          ~((real_div:real->real->real)
            ((real_of_num:num->real)((nsum:(num->bool)->(num->num)->num)
                                     (0..(n:num) - 1)
                                    (\(i:num).
                                         10 EXP
                                         ((FACT:num->num) ((n:num) - 1) -
                                          (FACT:num->num) (i:num)))))
            ((real_of_num:num->real)(10 EXP
                                     (FACT:num->num) ((n:num) - 1))) =
            (liouville:real)) /\
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (liouville:real)
          ((real_div:real->real->real)
           ((real_of_num:num->real)((nsum:(num->bool)->(num->num)->num)
                                    (0..(n:num) - 1)
                                   (\(i:num).
                                        10 EXP
                                        ((FACT:num->num) ((n:num) - 1) -
                                         (FACT:num->num) (i:num)))))
          ((real_of_num:num->real)(10 EXP
                                   (FACT:num->num) ((n:num) - 1))))))
          ((real_div:real->real->real) (c:real)
          ((real_pow:real->num->real)
           ((real_of_num:num->real)(10 EXP
                                    (FACT:num->num) ((n:num) - 1)))
          (m:num))) [50] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "&(nsum(0..n-1) (\\i. 10 EXP (FACT(n-1) - FACT i))) / &(10 EXP (FACT(n-1))) =\n    sum(0..n-1) (\\k. &1 / &10 pow (FACT k))")
  SUBST1_TAC),4,6,8,13,49;
          ~(10 EXP (FACT:num->num) ((n:num) - 1) = 0) /\
          ~((real_div:real->real->real)
            ((real_of_num:num->real)((nsum:(num->bool)->(num->num)->num)
                                     (0..(n:num) - 1)
                                    (\(i:num).
                                         10 EXP
                                         ((FACT:num->num) ((n:num) - 1) -
                                          (FACT:num->num) (i:num)))))
            ((real_of_num:num->real)(10 EXP
                                     (FACT:num->num) ((n:num) - 1))) =
            (liouville:real)) /\
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (liouville:real)
          ((real_div:real->real->real)
           ((real_of_num:num->real)((nsum:(num->bool)->(num->num)->num)
                                    (0..(n:num) - 1)
                                   (\(i:num).
                                        10 EXP
                                        ((FACT:num->num) ((n:num) - 1) -
                                         (FACT:num->num) (i:num)))))
          ((real_of_num:num->real)(10 EXP
                                   (FACT:num->num) ((n:num) - 1))))))
          ((real_div:real->real->real) (c:real)
          ((real_pow:real->num->real)
           ((real_of_num:num->real)(10 EXP
                                    (FACT:num->num) ((n:num) - 1)))
          (m:num))) [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXP_EQ_0; ARITH]),4,6,8,50;
          ?(q:num).
              ~((q:num) = 0) /\
              ~((real_div:real->real->real)
                ((real_of_num:num->real)((nsum:(num->bool)->(num->num)->num)
                                         (0..(n:num) - 1)
                                        (\(i:num).
                                             10 EXP
                                             ((FACT:num->num)
                                              ((n:num) - 1) -
                                              (FACT:num->num) (i:num)))))
                ((real_of_num:num->real)(q:num)) =
                (liouville:real)) /\
              (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (liouville:real)
              ((real_div:real->real->real)
               ((real_of_num:num->real)((nsum:(num->bool)->(num->num)->num)
                                        (0..(n:num) - 1)
                                       (\(i:num).
                                            10 EXP
                                            ((FACT:num->num)
                                             ((n:num) - 1) -
                                             (FACT:num->num) (i:num)))))
              ((real_of_num:num->real)(q:num)))))
              ((real_div:real->real->real) (c:real)
              ((real_pow:real->num->real)
               ((real_of_num:num->real)(q:num))
              (m:num))) [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "10 EXP (FACT(n-1))")),4,6,8,51;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "nsum(0..n-1) (\\i. 10 EXP (FACT(n-1) - FACT i))")),4,6,8,52;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ABBREV_TAC (parse_term "n = m + k + 1")),4,6,7;
      (?(n:num).
           (real_lt:real->real->bool)
           ((real_div:real->real->real) ((real_of_num:num->real)2)
           (c:real))
           ((real_pow:real->num->real) ((real_of_num:num->real)10)
           (n:num)))
      ==> (?(p:num) (q:num).
               ~((q:num) = 0) /\
               ~((real_div:real->real->real)
                 ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num)) =
                 (liouville:real)) /\
               (real_le:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (liouville:real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(p:num))
               ((real_of_num:num->real)(q:num)))))
               ((real_div:real->real->real) (c:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(q:num))
               (m:num)))) [53]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "k:num"))),4,5;
      ((real_lt:real->real->bool) ((real_of_num:num->real)1)
       ((real_of_num:num->real)10)
       ==> (?(n:num).
                (real_lt:real->real->bool)
                ((real_div:real->real->real) ((real_of_num:num->real)2)
                (c:real))
                ((real_pow:real->num->real) ((real_of_num:num->real)10)
                (n:num))))
      ==> (?(p:num) (q:num).
               ~((q:num) = 0) /\
               ~((real_div:real->real->real)
                 ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num)) =
                 (liouville:real)) /\
               (real_le:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (liouville:real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(p:num))
               ((real_of_num:num->real)(q:num)))))
               ((real_div:real->real->real) (c:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(q:num))
               (m:num)))) [54]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),4,53;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "&10"; parse_term "&2 / c"] REAL_ARCH_POW)),4,54;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DE_MORGAN_THM; real_gt; REAL_NOT_LT]),3;
  !(n:num) (c:real).
      (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
      ==> (?(p:num) (q:num).
               ~((q:num) = 0) /\
               ~((real_div:real->real->real)
                 ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num)) =
                 (liouville:real) \/
                 (real_gt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (liouville:real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                 ((real_of_num:num->real)(q:num)))))
                 ((real_div:real->real->real) (c:real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(q:num))
                 (n:num))))) [55]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "m:num"; parse_term "c:real"]),2;
  !(n:num) (c:real).
      (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
      ==> ~(!(p:num) (q:num).
                ~((q:num) = 0)
                ==> (real_div:real->real->real)
                    ((real_of_num:num->real)(p:num))
                    ((real_of_num:num->real)(q:num)) =
                    (liouville:real) \/
                    (real_gt:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (liouville:real)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)(p:num))
                    ((real_of_num:num->real)(q:num)))))
                    ((real_div:real->real->real) (c:real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)(q:num))
                    (n:num)))) [56]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_FORALL_THM; NOT_IMP]),55;
  (?(n:num) (c:real).
       (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0) /\
       (!(p:num) (q:num).
            ~((q:num) = 0)
            ==> (real_div:real->real->real)
                ((real_of_num:num->real)(p:num))
                ((real_of_num:num->real)(q:num)) =
                (liouville:real) \/
                (real_gt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real) (liouville:real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(p:num))
                ((real_of_num:num->real)(q:num)))))
                ((real_div:real->real->real) (c:real)
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(q:num))
                (n:num)))))
  ==> (F:bool) [57]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_EXISTS_THM; TAUT (parse_term "~(a /\\ b) <=> a ==> ~b")]),56;
  ~(algebraic:real->bool) (liouville:real) [58]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP LIOUVILLE))),57;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [transcendental]),58;
|miz}));;

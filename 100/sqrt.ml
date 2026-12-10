(* ========================================================================= *)
(* Irrationality of sqrt(2) and more general results.                        *)
(* ========================================================================= *)

needs "Library/prime.ml";;              (* For number-theoretic lemmas       *)
needs "Library/floor.ml";;              (* For definition of rationals       *)

(* ------------------------------------------------------------------------- *)
(* Most general irrationality of square root result.                         *)
(* ------------------------------------------------------------------------- *)

let IRRATIONAL_SQRT_NONSQUARE = Miz3_inline.prove
 (`!n. rational(sqrt(&n)) ==> ?m. n = m EXP 2`,
  ("@binding:100/sqrt.ml:12:4:IRRATIONAL_SQRT_NONSQUARE:0", {miz|!(n:num).
    (rational:real->bool)
    ((sqrt:real->real) ((real_of_num:num->real)(n:num)))
    ==> (?(m:num). (n:num) = (m:num) EXP 2) [1]
proof
  !(n':real) (m:real) (n:num).
      (sqrt:real->real) ((real_of_num:num->real)(n:num)) =
      (real_div:real->real->real) (m:real) (n':real)
      ==> ~((n':real) = (real_of_num:num->real)0)
      ==> (integer:real->bool) (n':real)
      ==> (integer:real->bool) (m:real)
      ==> (?(m:num). (n:num) = (m:num) EXP 2) [2]
  proof
    let n' m be real;
    let n be num;
    assume (sqrt:real->real) ((real_of_num:num->real)(n:num)) =
           (real_div:real->real->real) (m:real) (n':real) [3];
    assume ~((n':real) = (real_of_num:num->real)0) [4];
    assume (integer:real->bool) (n':real) [5];
    assume (integer:real->bool) (m:real) [6];
    !(n''':num) (n'':num).
        (real_abs:real->real) (m:real) =
        (real_of_num:num->real)(n''':num)
        ==> (real_abs:real->real) (n':real) =
            (real_of_num:num->real)(n'':num)
        ==> (real_of_num:num->real)(n:num) =
            (real_pow:real->num->real)
            ((real_abs:real->real)
            ((real_div:real->real->real) (m:real) (n':real)))
            2
        ==> (?(m:num). (n:num) = (m:num) EXP 2) [7]
    proof
      let n''' n'' be num;
      assume (real_abs:real->real) (m:real) =
             (real_of_num:num->real)(n''':num) [8];
      assume (real_abs:real->real) (n':real) =
             (real_of_num:num->real)(n'':num) [9];
      ~((real_of_num:num->real)(n'':num) = (real_of_num:num->real)0) [10]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [REAL_ABS_ZERO]),4,3,9,8;
      (n'':num) EXP 2 * (n:num) = (n''':num) EXP 2
      ==> (?(m:num). (n:num) = (m:num) EXP 2) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [EXP_MULT_EXISTS; REAL_ABS_ZERO; REAL_OF_NUM_EQ]),4,3,9,8;
      (real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)(n'':num)) 2)
      ((real_of_num:num->real)(n:num)) =
      (real_pow:real->num->real) ((real_of_num:num->real)(n''':num)) 2
      ==> (?(m:num). (n:num) = (m:num) EXP 2) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_EQ]),4,3,9,8,11;
      (~((real_of_num:num->real)(n'':num) = (real_of_num:num->real)0)
       ==> (real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_of_num:num->real)(n'':num))
           2)
           ((real_of_num:num->real)(n:num)) =
           (real_pow:real->num->real)
           ((real_of_num:num->real)(n''':num))
           2)
      ==> (?(m:num). (n:num) = (m:num) EXP 2) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),4,3,9,8,10,12;
      (real_of_num:num->real)(n:num) =
      (real_pow:real->num->real)
      ((real_div:real->real->real) ((real_of_num:num->real)(n''':num))
      ((real_of_num:num->real)(n'':num)))
      2
      ==> (?(m:num). (n:num) = (m:num) EXP 2) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (REAL_FIELD
           (parse_term
              "p = (n / m) pow 2 ==> ~(m = &0) ==> m pow 2 * p = n pow 2"))))),4,3,9,8,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ABS_DIV]),4,3,9,8,14;
    (real_of_num:num->real)(n:num) =
    (real_pow:real->num->real)
    ((real_abs:real->real)
    ((real_div:real->real->real) (m:real) (n':real)))
    2
    ==> (?(m:num). (n:num) = (m:num) EXP 2) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [integer])))),6,5,4,3,7;
    (real_of_num:num->real)(n:num) =
    (real_pow:real->num->real)
    ((real_div:real->real->real) (m:real) (n':real))
    2
    ==> (?(m:num). (n:num) = (m:num) EXP 2) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM REAL_POW2_ABS]),6,5,4,3,15;
    (\(x:real). (real_pow:real->num->real) (x:real) 2)
    ((sqrt:real->real) ((real_of_num:num->real)(n:num))) =
    (\(x:real). (real_pow:real->num->real) (x:real) 2)
    ((real_div:real->real->real) (m:real) (n':real))
    ==> (?(m:num). (n:num) = (m:num) EXP 2) [17]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [SQRT_POW_2; REAL_POS])),6,5,4,3,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (AP_TERM (parse_term "\\x:real. x pow 2")))),6,5,4,3,17;
  !(n:num).
      (?(m:real) (n':real).
           (integer:real->bool) (m:real) /\
           (integer:real->bool) (n':real) /\
           ~((n':real) = (real_of_num:num->real)0) /\
           (sqrt:real->real) ((real_of_num:num->real)(n:num)) =
           (real_div:real->real->real) (m:real) (n':real))
      ==> (?(m:num). (n:num) = (m:num) EXP 2) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [rational]),18;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* In particular, prime numbers.                                             *)
(* ------------------------------------------------------------------------- *)

let IRRATIONAL_SQRT_PRIME = Miz3_inline.prove
 (`!p. prime p ==> ~rational(sqrt(&p))`,
  ("@binding:100/sqrt.ml:29:4:IRRATIONAL_SQRT_PRIME:0", {miz|!(p:num).
    (prime:num->bool) (p:num)
    ==> ~(rational:real->bool)
         ((sqrt:real->real) ((real_of_num:num->real)(p:num))) [1]
proof
  let p be num;
  !(m:num). ~(prime:num->bool) ((m:num) EXP 2) [2]
  proof
    let m be num;
  qed by REWRITE_TAC [PRIME_EXP; ARITH_EQ];
  (rational:real->bool)
  ((sqrt:real->real) ((real_of_num:num->real)(p:num)))
  ==> ~(prime:num->bool) (p:num) [3] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) (CHOOSE_THEN SUBST1_TAC) (MATCH_MP IRRATIONAL_SQRT_NONSQUARE))),2;
  ~ ~(rational:real->bool)
     ((sqrt:real->real) ((real_of_num:num->real)(p:num)))
  ==> ~(prime:num->bool) (p:num) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),3;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* In particular, sqrt(2) is irrational.                                     *)
(* ------------------------------------------------------------------------- *)

let IRRATIONAL_SQRT_2 = Miz3_inline.prove
 (`~rational(sqrt(&2))`,
  ("@binding:100/sqrt.ml:39:4:IRRATIONAL_SQRT_2:0", {miz|~(rational:real->bool) ((sqrt:real->real) ((real_of_num:num->real)2)) [1] by SIMP_TAC [IRRATIONAL_SQRT_PRIME; PRIME_2];
|miz}));;

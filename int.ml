(* ========================================================================= *)
(* Theory of integers.                                                       *)
(*                                                                           *)
(* The integers are carved out of the real numbers; hence all the            *)
(* universal theorems can be derived trivially from the real analog.         *)
(*                                                                           *)
(*       John Harrison, University of Cambridge Computer Laboratory          *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(* ========================================================================= *)

needs "calc_rat.ml";;

(* ------------------------------------------------------------------------- *)
(* Representing predicate. The "is_int" variant is useful for backwards      *)
(* compatibility with former definition of "is_int" constant, now removed.   *)
(* ------------------------------------------------------------------------- *)

let integer = new_definition
  `integer(x) <=> ?n. abs(x) = &n`;;

let is_int = Miz3_inline.prove
 (`integer(x) <=> ?n. x = &n \/ x = -- &n`,
  ("@binding:int.ml:23:4:is_int:0", {miz|parameter x be real;
(integer:real->bool) (x:real) =
(?(n:num).
     (x:real) = (real_of_num:num->real)(n:num) \/
     (x:real) = (real_neg:real->real) ((real_of_num:num->real)(n:num))) [1]
proof
  !(n:num).
      ((real_abs:real->real) (x:real) = (real_of_num:num->real)(n:num)) =
      ((x:real) = (real_of_num:num->real)(n:num) \/
       (x:real) =
       (real_neg:real->real) ((real_of_num:num->real)(n:num))) [2]
  proof
    let n be num;
  qed by REAL_ARITH_TAC;
  (\(n:num).
       (real_abs:real->real) (x:real) = (real_of_num:num->real)(n:num)) =
  (\(n:num).
       (x:real) = (real_of_num:num->real)(n:num) \/
       (x:real) =
       (real_neg:real->real) ((real_of_num:num->real)(n:num))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ABS_TAC),2;
  (?(n:num).
       (real_abs:real->real) (x:real) = (real_of_num:num->real)(n:num)) =
  (?(n:num).
       (x:real) = (real_of_num:num->real)(n:num) \/
       (x:real) =
       (real_neg:real->real) ((real_of_num:num->real)(n:num))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [integer]),4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Type of integers.                                                         *)
(* ------------------------------------------------------------------------- *)

let int_tybij = new_type_definition "int" ("int_of_real","real_of_int")
 (prove(`?x. integer x`,
       EXISTS_TAC `&0` THEN
       REWRITE_TAC[is_int; REAL_OF_NUM_EQ; EXISTS_OR_THM; GSYM EXISTS_REFL]));;

let int_abstr,int_rep =
  ((Miz3_inline.theorem "@binding:int.ml:36:4:int_abstr:0" {miz|parameter a be int;
(int_of_real:real->int) ((real_of_int:int->real) (a:int)) = (a:int) [1] by exec_tactic "ACCEPT_TAC (SPEC_ALL (CONJUNCT1 int_tybij))";
|miz}),(Miz3_inline.theorem "@binding:int.ml:36:14:int_rep:0" {miz|parameter r be real;
(integer:real->bool) (r:real) =
(real_of_int:int->real) ((int_of_real:real->int) (r:real)) =
(r:real) [1] by exec_tactic "ACCEPT_TAC (SPEC_ALL (CONJUNCT2 int_tybij))";
|miz}));;

let dest_int_rep = Miz3_inline.prove
 (`!i. ?n. (real_of_int i = &n) \/ (real_of_int i = --(&n))`,
  ("@binding:int.ml:39:4:dest_int_rep:0", {miz|!(i:int).
    ?(n:num).
        (real_of_int:int->real) (i:int) =
        (real_of_num:num->real)(n:num) \/
        (real_of_int:int->real) (i:int) =
        (real_neg:real->real) ((real_of_num:num->real)(n:num)) [1] by REWRITE_TAC [GSYM is_int; int_rep; int_abstr];
|miz}));;

let INTEGER_REAL_OF_INT = Miz3_inline.prove
 (`!x. integer(real_of_int x)`,
  ("@binding:int.ml:43:4:INTEGER_REAL_OF_INT:0", {miz|!(x:int). (integer:real->bool) ((real_of_int:int->real) (x:int)) [1] by MESON_TAC [int_tybij];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* We want the following too.                                                *)
(* ------------------------------------------------------------------------- *)

let int_eq = Miz3_inline.prove
 (`!x y. (x = y) <=> (real_of_int x = real_of_int y)`,
  ("@binding:int.ml:51:4:int_eq:0", {miz|!(x:int) (y:int).
    ((x:int) = (y:int)) =
    (real_of_int:int->real) (x:int) =
    (real_of_int:int->real) (y:int) [1]
proof
  let x y be int;
  (x:int) = (y:int)
  ==> (real_of_int:int->real) (x:int) = (real_of_int:int->real) (y:int) [2]
  proof
    assume (x:int) = (y:int) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  (real_of_int:int->real) (x:int) = (real_of_int:int->real) (y:int)
  ==> (x:int) = (y:int) [4]
  proof
    assume (real_of_int:int->real) (x:int) =
           (real_of_int:int->real) (y:int) [5];
    (int_of_real:real->int) ((real_of_int:int->real) (x:int)) =
    (int_of_real:real->int) ((real_of_int:int->real) (y:int))
    ==> (x:int) = (y:int) [6] by REWRITE_TAC [int_abstr];
    (x:int) = (y:int) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) MP_TAC (AP_TERM (parse_term "int_of_real")))),5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),5,7;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Set up interface map.                                                     *)
(* ------------------------------------------------------------------------- *)

do_list overload_interface
 ["+",`int_add:int->int->int`; "-",`int_sub:int->int->int`;
  "*",`int_mul:int->int->int`; "<",`int_lt:int->int->bool`;
  "<=",`int_le:int->int->bool`; ">",`int_gt:int->int->bool`;
  ">=",`int_ge:int->int->bool`; "--",`int_neg:int->int`;
  "pow",`int_pow:int->num->int`; "abs",`int_abs:int->int`;
  "max",`int_max:int->int->int`; "min",`int_min:int->int->int`;
  "&",`int_of_num:num->int`];;

let prioritize_int() = prioritize_overload(mk_type("int",[]));;

(* ------------------------------------------------------------------------- *)
(* Definitions and closure derivations of all operations but "inv" and "/".  *)
(* ------------------------------------------------------------------------- *)

let int_le = new_definition
  `x <= y <=> (real_of_int x) <= (real_of_int y)`;;

let int_lt = new_definition
  `x < y <=> (real_of_int x) < (real_of_int y)`;;

let int_ge = new_definition
  `x >= y <=> (real_of_int x) >= (real_of_int y)`;;

let int_gt = new_definition
  `x > y <=> (real_of_int x) > (real_of_int y)`;;

let int_of_num = new_definition
  `&n = int_of_real(real_of_num n)`;;

let int_of_num_th = Miz3_inline.prove
 (`!n. real_of_int(int_of_num n) = real_of_num n`,
  ("@binding:int.ml:91:4:int_of_num_th:0", {miz|!(n:num).
    (real_of_int:int->real) ((int_of_num:num->int)(n:num)) =
    (real_of_num:num->real)(n:num) [1]
proof
  !(n:num).
      ?(n':num).
          (real_of_num:num->real)(n:num) =
          (real_of_num:num->real)(n':num) \/
          (real_of_num:num->real)(n:num) =
          (real_neg:real->real) ((real_of_num:num->real)(n':num)) [2]
    by REWRITE_TAC [REAL_OF_NUM_EQ; EXISTS_OR_THM; GSYM EXISTS_REFL];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_of_num; GSYM int_rep; is_int]),2;
|miz}));;

let int_neg = new_definition
 `--i = int_of_real(--(real_of_int i))`;;

let int_neg_th = Miz3_inline.prove
 (`!x. real_of_int(int_neg x) = --(real_of_int x)`,
  ("@binding:int.ml:99:4:int_neg_th:0", {miz|!(x:int).
    (real_of_int:int->real) ((int_neg:int->int) (x:int)) =
    (real_neg:real->real) ((real_of_int:int->real) (x:int)) [1]
proof
  !(x:int).
      ?(n:num).
          (real_neg:real->real) ((real_of_int:int->real) (x:int)) =
          (real_of_num:num->real)(n:num) \/
          (real_neg:real->real) ((real_of_int:int->real) (x:int)) =
          (real_neg:real->real) ((real_of_num:num->real)(n:num)) [2]
  proof
    let x be int;
    !(n:num).
        (real_of_int:int->real) (x:int) =
        (real_of_num:num->real)(n:num)
        ==> (?(n':num).
                 (real_neg:real->real)
                 ((real_of_int:int->real) (x:int)) =
                 (real_of_num:num->real)(n':num) \/
                 (real_neg:real->real)
                 ((real_of_int:int->real) (x:int)) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [3]
    proof
      let n be num;
      assume (real_of_int:int->real) (x:int) =
             (real_of_num:num->real)(n:num) [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [REAL_NEG_NEG;
  EXISTS_OR_THM;
  REAL_EQ_NEG2;
  REAL_OF_NUM_EQ;
  GSYM EXISTS_REFL]),4;
    !(n:num).
        (real_of_int:int->real) (x:int) =
        (real_neg:real->real) ((real_of_num:num->real)(n:num))
        ==> (?(n':num).
                 (real_neg:real->real)
                 ((real_of_int:int->real) (x:int)) =
                 (real_of_num:num->real)(n':num) \/
                 (real_neg:real->real)
                 ((real_of_int:int->real) (x:int)) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [5]
    proof
      let n be num;
      assume (real_of_int:int->real) (x:int) =
             (real_neg:real->real) ((real_of_num:num->real)(n:num)) [6];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [REAL_NEG_NEG;
  EXISTS_OR_THM;
  REAL_EQ_NEG2;
  REAL_OF_NUM_EQ;
  GSYM EXISTS_REFL]),6;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (STRIP_ASSUME_TAC (SPEC (parse_term "x:int") dest_int_rep)),3,5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_neg; GSYM int_rep; is_int]),2;
|miz}));;

let int_add = new_definition
 `x + y = int_of_real((real_of_int x) + (real_of_int y))`;;

let int_add_th = Miz3_inline.prove
 (`!x y. real_of_int(x + y) = (real_of_int x) + (real_of_int y)`,
  ("@binding:int.ml:109:4:int_add_th:0", {miz|!(x:int) (y:int).
    (real_of_int:int->real) ((int_add:int->int->int) (x:int) (y:int)) =
    (real_add:real->real->real) ((real_of_int:int->real) (x:int))
    ((real_of_int:int->real) (y:int)) [1]
proof
  !(x:int) (y:int).
      ?(n:num).
          (real_add:real->real->real) ((real_of_int:int->real) (x:int))
          ((real_of_int:int->real) (y:int)) =
          (real_of_num:num->real)(n:num) \/
          (real_add:real->real->real) ((real_of_int:int->real) (x:int))
          ((real_of_int:int->real) (y:int)) =
          (real_neg:real->real) ((real_of_num:num->real)(n:num)) [2]
  proof
    let x y be int;
    !(m:num).
        (real_of_int:int->real) (x:int) =
        (real_of_num:num->real)(m:num)
        ==> (?(n:num).
                 (real_add:real->real->real)
                 ((real_of_int:int->real) (x:int))
                 ((real_of_int:int->real) (y:int)) =
                 (real_of_num:num->real)(n:num) \/
                 (real_add:real->real->real)
                 ((real_of_int:int->real) (x:int))
                 ((real_of_int:int->real) (y:int)) =
                 (real_neg:real->real) ((real_of_num:num->real)(n:num))) [3]
    proof
      let m be num;
      assume (real_of_int:int->real) (x:int) =
             (real_of_num:num->real)(m:num) [4];
      !(n:num).
          (real_of_int:int->real) (y:int) =
          (real_of_num:num->real)(n:num)
          ==> (?(n':num).
                   (real_add:real->real->real)
                   ((real_of_int:int->real) (x:int))
                   ((real_of_int:int->real) (y:int)) =
                   (real_of_num:num->real)(n':num) \/
                   (real_add:real->real->real)
                   ((real_of_int:int->real) (x:int))
                   ((real_of_int:int->real) (y:int)) =
                   (real_neg:real->real)
                   ((real_of_num:num->real)(n':num))) [5]
      proof
        let n be num;
        assume (real_of_int:int->real) (y:int) =
               (real_of_num:num->real)(n:num) [6];
        (?(n':num). (m:num) + (n:num) = (n':num)) \/
        (?(n':num).
             (real_of_num:num->real)((m:num) + (n:num)) =
             (real_neg:real->real) ((real_of_num:num->real)(n':num))) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [GSYM EXISTS_REFL]),4,6;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ; EXISTS_OR_THM]),4,6,7;
      !(n:num).
          (real_of_int:int->real) (y:int) =
          (real_neg:real->real) ((real_of_num:num->real)(n:num))
          ==> (?(n':num).
                   (real_add:real->real->real)
                   ((real_of_int:int->real) (x:int))
                   ((real_of_int:int->real) (y:int)) =
                   (real_of_num:num->real)(n':num) \/
                   (real_add:real->real->real)
                   ((real_of_int:int->real) (x:int))
                   ((real_of_int:int->real) (y:int)) =
                   (real_neg:real->real)
                   ((real_of_num:num->real)(n':num))) [8]
      proof
        let n be num;
        assume (real_of_int:int->real) (y:int) =
               (real_neg:real->real) ((real_of_num:num->real)(n:num)) [9];
        !(d:num).
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_of_num:num->real)(m:num))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)((m:num) + (d:num)))) =
                 (real_of_num:num->real)(n':num)) \/
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_of_num:num->real)(m:num))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)((m:num) + (d:num)))) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [10]
        proof
          let d be num;
          ?(n':num).
              (real_add:real->real->real)
              ((real_of_num:num->real)(m:num))
              ((real_add:real->real->real)
               ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
              ((real_neg:real->real) ((real_of_num:num->real)(d:num)))) =
              (real_of_num:num->real)(n':num) \/
              (real_add:real->real->real)
              ((real_of_num:num->real)(m:num))
              ((real_add:real->real->real)
               ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
              ((real_neg:real->real) ((real_of_num:num->real)(d:num)))) =
              (real_neg:real->real) ((real_of_num:num->real)(n':num)) [11]
            by MIZ3_HOL_CONTEXT [""; ""] (TRY (then_ (EXISTS_TAC (parse_term "d:num")) REAL_ARITH_TAC)),4,9;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; OR_EXISTS_THM; REAL_NEG_ADD]),4,9,11;
        (?(d:num). (n:num) = (m:num) + (d:num))
        ==> (?(n':num).
                 (real_add:real->real->real)
                 ((real_of_num:num->real)(m:num))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n:num))) =
                 (real_of_num:num->real)(n':num)) \/
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_of_num:num->real)(m:num))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n:num))) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),4,9,10;
        (m:num) <= (n:num)
        ==> (?(n':num).
                 (real_add:real->real->real)
                 ((real_of_num:num->real)(m:num))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n:num))) =
                 (real_of_num:num->real)(n':num)) \/
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_of_num:num->real)(m:num))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n:num))) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_EXISTS]),4,9,12;
        !(d:num).
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_of_num:num->real)((n:num) + (d:num)))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n:num))) =
                 (real_of_num:num->real)(n':num)) \/
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_of_num:num->real)((n:num) + (d:num)))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n:num))) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [14]
        proof
          let d be num;
          ?(n':num).
              (real_add:real->real->real)
              ((real_add:real->real->real)
               ((real_of_num:num->real)(n:num))
              ((real_of_num:num->real)(d:num)))
              ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
              (real_of_num:num->real)(n':num) \/
              (real_add:real->real->real)
              ((real_add:real->real->real)
               ((real_of_num:num->real)(n:num))
              ((real_of_num:num->real)(d:num)))
              ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
              (real_neg:real->real) ((real_of_num:num->real)(n':num)) [15]
            by MIZ3_HOL_CONTEXT [""; ""] (TRY (then_ (EXISTS_TAC (parse_term "d:num")) REAL_ARITH_TAC)),4,9;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; OR_EXISTS_THM; REAL_NEG_ADD]),4,9,15;
        (?(d:num). (m:num) = (n:num) + (d:num))
        ==> (?(n':num).
                 (real_add:real->real->real)
                 ((real_of_num:num->real)(m:num))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n:num))) =
                 (real_of_num:num->real)(n':num)) \/
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_of_num:num->real)(m:num))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n:num))) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),4,9,14;
        (n:num) <= (m:num)
        ==> (?(n':num).
                 (real_add:real->real->real)
                 ((real_of_num:num->real)(m:num))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n:num))) =
                 (real_of_num:num->real)(n':num)) \/
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_of_num:num->real)(m:num))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n:num))) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_EXISTS]),4,9,16;
        (?(n':num).
             (real_add:real->real->real)
             ((real_of_num:num->real)(m:num))
             ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
             (real_of_num:num->real)(n':num)) \/
        (?(n':num).
             (real_add:real->real->real)
             ((real_of_num:num->real)(m:num))
             ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
             (real_neg:real->real) ((real_of_num:num->real)(n':num))) [18] by MIZ3_HOL_BRANCHES [""; ""] 2 (DISJ_CASES_THEN MP_TAC
  (SPECL [parse_term "m:num"; parse_term "n:num"] LE_CASES)),4,9,13,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ; EXISTS_OR_THM]),4,9,18;
    qed by MIZ3_HOL_BRANCHES [""] 2 (X_CHOOSE_THEN (parse_term "n:num") DISJ_CASES_TAC
  (SPEC (parse_term "y:int") dest_int_rep)),4,5,8;
    !(m:num).
        (real_of_int:int->real) (x:int) =
        (real_neg:real->real) ((real_of_num:num->real)(m:num))
        ==> (?(n:num).
                 (real_add:real->real->real)
                 ((real_of_int:int->real) (x:int))
                 ((real_of_int:int->real) (y:int)) =
                 (real_of_num:num->real)(n:num) \/
                 (real_add:real->real->real)
                 ((real_of_int:int->real) (x:int))
                 ((real_of_int:int->real) (y:int)) =
                 (real_neg:real->real) ((real_of_num:num->real)(n:num))) [19]
    proof
      let m be num;
      assume (real_of_int:int->real) (x:int) =
             (real_neg:real->real) ((real_of_num:num->real)(m:num)) [20];
      !(n:num).
          (real_of_int:int->real) (y:int) =
          (real_of_num:num->real)(n:num)
          ==> (?(n':num).
                   (real_add:real->real->real)
                   ((real_of_int:int->real) (x:int))
                   ((real_of_int:int->real) (y:int)) =
                   (real_of_num:num->real)(n':num) \/
                   (real_add:real->real->real)
                   ((real_of_int:int->real) (x:int))
                   ((real_of_int:int->real) (y:int)) =
                   (real_neg:real->real)
                   ((real_of_num:num->real)(n':num))) [21]
      proof
        let n be num;
        assume (real_of_int:int->real) (y:int) =
               (real_of_num:num->real)(n:num) [22];
        !(d:num).
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                 ((real_of_num:num->real)((m:num) + (d:num))) =
                 (real_of_num:num->real)(n':num)) \/
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                 ((real_of_num:num->real)((m:num) + (d:num))) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [23]
        proof
          let d be num;
          ?(n':num).
              (real_add:real->real->real)
              ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
              ((real_add:real->real->real)
               ((real_of_num:num->real)(m:num))
              ((real_of_num:num->real)(d:num))) =
              (real_of_num:num->real)(n':num) \/
              (real_add:real->real->real)
              ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
              ((real_add:real->real->real)
               ((real_of_num:num->real)(m:num))
              ((real_of_num:num->real)(d:num))) =
              (real_neg:real->real) ((real_of_num:num->real)(n':num)) [24]
            by MIZ3_HOL_CONTEXT [""; ""] (TRY (then_ (EXISTS_TAC (parse_term "d:num")) REAL_ARITH_TAC)),20,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; OR_EXISTS_THM; REAL_NEG_ADD]),20,22,24;
        (?(d:num). (n:num) = (m:num) + (d:num))
        ==> (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                 ((real_of_num:num->real)(n:num)) =
                 (real_of_num:num->real)(n':num)) \/
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                 ((real_of_num:num->real)(n:num)) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [25]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),20,22,23;
        (m:num) <= (n:num)
        ==> (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                 ((real_of_num:num->real)(n:num)) =
                 (real_of_num:num->real)(n':num)) \/
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                 ((real_of_num:num->real)(n:num)) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [26]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_EXISTS]),20,22,25;
        !(d:num).
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)((n:num) + (d:num))))
                 ((real_of_num:num->real)(n:num)) =
                 (real_of_num:num->real)(n':num)) \/
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)((n:num) + (d:num))))
                 ((real_of_num:num->real)(n:num)) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [27]
        proof
          let d be num;
          ?(n':num).
              (real_add:real->real->real)
              ((real_add:real->real->real)
               ((real_neg:real->real) ((real_of_num:num->real)(n:num)))
              ((real_neg:real->real) ((real_of_num:num->real)(d:num))))
              ((real_of_num:num->real)(n:num)) =
              (real_of_num:num->real)(n':num) \/
              (real_add:real->real->real)
              ((real_add:real->real->real)
               ((real_neg:real->real) ((real_of_num:num->real)(n:num)))
              ((real_neg:real->real) ((real_of_num:num->real)(d:num))))
              ((real_of_num:num->real)(n:num)) =
              (real_neg:real->real) ((real_of_num:num->real)(n':num)) [28]
            by MIZ3_HOL_CONTEXT [""; ""] (TRY (then_ (EXISTS_TAC (parse_term "d:num")) REAL_ARITH_TAC)),20,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; OR_EXISTS_THM; REAL_NEG_ADD]),20,22,28;
        (?(d:num). (m:num) = (n:num) + (d:num))
        ==> (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                 ((real_of_num:num->real)(n:num)) =
                 (real_of_num:num->real)(n':num)) \/
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                 ((real_of_num:num->real)(n:num)) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [29]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),20,22,27;
        (n:num) <= (m:num)
        ==> (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                 ((real_of_num:num->real)(n:num)) =
                 (real_of_num:num->real)(n':num)) \/
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                 ((real_of_num:num->real)(n:num)) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [30]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_EXISTS]),20,22,29;
        (?(n':num).
             (real_add:real->real->real)
             ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
             ((real_of_num:num->real)(n:num)) =
             (real_of_num:num->real)(n':num)) \/
        (?(n':num).
             (real_add:real->real->real)
             ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
             ((real_of_num:num->real)(n:num)) =
             (real_neg:real->real) ((real_of_num:num->real)(n':num))) [31] by MIZ3_HOL_BRANCHES [""; ""] 2 (DISJ_CASES_THEN MP_TAC
  (SPECL [parse_term "m:num"; parse_term "n:num"] LE_CASES)),20,22,26,30;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ; EXISTS_OR_THM]),20,22,31;
      !(n:num).
          (real_of_int:int->real) (y:int) =
          (real_neg:real->real) ((real_of_num:num->real)(n:num))
          ==> (?(n':num).
                   (real_add:real->real->real)
                   ((real_of_int:int->real) (x:int))
                   ((real_of_int:int->real) (y:int)) =
                   (real_of_num:num->real)(n':num) \/
                   (real_add:real->real->real)
                   ((real_of_int:int->real) (x:int))
                   ((real_of_int:int->real) (y:int)) =
                   (real_neg:real->real)
                   ((real_of_num:num->real)(n':num))) [32]
      proof
        let n be num;
        assume (real_of_int:int->real) (y:int) =
               (real_neg:real->real) ((real_of_num:num->real)(n:num)) [33];
        !(d:num).
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)((m:num) + (d:num)))) =
                 (real_of_num:num->real)(n':num)) \/
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)((m:num) + (d:num)))) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [34]
        proof
          let d be num;
          ?(n':num).
              (real_add:real->real->real)
              ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
              ((real_add:real->real->real)
               ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
              ((real_neg:real->real) ((real_of_num:num->real)(d:num)))) =
              (real_of_num:num->real)(n':num) \/
              (real_add:real->real->real)
              ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
              ((real_add:real->real->real)
               ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
              ((real_neg:real->real) ((real_of_num:num->real)(d:num)))) =
              (real_neg:real->real) ((real_of_num:num->real)(n':num)) [35] by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC
  [EXISTS_OR_THM;
  GSYM REAL_NEG_ADD;
  REAL_EQ_NEG2;
  REAL_OF_NUM_ADD;
  REAL_OF_NUM_EQ;
  GSYM EXISTS_REFL]),20,33;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; OR_EXISTS_THM; REAL_NEG_ADD]),20,33,35;
        (?(d:num). (n:num) = (m:num) + (d:num))
        ==> (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n:num))) =
                 (real_of_num:num->real)(n':num)) \/
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n:num))) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [36]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),20,33,34;
        (m:num) <= (n:num)
        ==> (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n:num))) =
                 (real_of_num:num->real)(n':num)) \/
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n:num))) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [37]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_EXISTS]),20,33,36;
        !(d:num).
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)((n:num) + (d:num))))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n:num))) =
                 (real_of_num:num->real)(n':num)) \/
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)((n:num) + (d:num))))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n:num))) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [38]
        proof
          let d be num;
          ?(n':num).
              (real_add:real->real->real)
              ((real_add:real->real->real)
               ((real_neg:real->real) ((real_of_num:num->real)(n:num)))
              ((real_neg:real->real) ((real_of_num:num->real)(d:num))))
              ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
              (real_of_num:num->real)(n':num) \/
              (real_add:real->real->real)
              ((real_add:real->real->real)
               ((real_neg:real->real) ((real_of_num:num->real)(n:num)))
              ((real_neg:real->real) ((real_of_num:num->real)(d:num))))
              ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
              (real_neg:real->real) ((real_of_num:num->real)(n':num)) [39] by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC
  [EXISTS_OR_THM;
  GSYM REAL_NEG_ADD;
  REAL_EQ_NEG2;
  REAL_OF_NUM_ADD;
  REAL_OF_NUM_EQ;
  GSYM EXISTS_REFL]),20,33;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; OR_EXISTS_THM; REAL_NEG_ADD]),20,33,39;
        (?(d:num). (m:num) = (n:num) + (d:num))
        ==> (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n:num))) =
                 (real_of_num:num->real)(n':num)) \/
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n:num))) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [40]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),20,33,38;
        (n:num) <= (m:num)
        ==> (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n:num))) =
                 (real_of_num:num->real)(n':num)) \/
            (?(n':num).
                 (real_add:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n:num))) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [41]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_EXISTS]),20,33,40;
        (?(n':num).
             (real_add:real->real->real)
             ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
             ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
             (real_of_num:num->real)(n':num)) \/
        (?(n':num).
             (real_add:real->real->real)
             ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
             ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
             (real_neg:real->real) ((real_of_num:num->real)(n':num))) [42] by MIZ3_HOL_BRANCHES [""; ""] 2 (DISJ_CASES_THEN MP_TAC
  (SPECL [parse_term "m:num"; parse_term "n:num"] LE_CASES)),20,33,37,41;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ; EXISTS_OR_THM]),20,33,42;
    qed by MIZ3_HOL_BRANCHES [""] 2 (X_CHOOSE_THEN (parse_term "n:num") DISJ_CASES_TAC
  (SPEC (parse_term "y:int") dest_int_rep)),20,21,32;
  qed by MIZ3_HOL_BRANCHES [] 2 (X_CHOOSE_THEN (parse_term "m:num") DISJ_CASES_TAC
  (SPEC (parse_term "x:int") dest_int_rep)),3,19;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_add; GSYM int_rep; is_int]),2;
|miz}));;

let int_sub = new_definition
  `x - y = int_of_real(real_of_int x - real_of_int y)`;;

let int_sub_th = Miz3_inline.prove
 (`!x y. real_of_int(x - y) = (real_of_int x) - (real_of_int y)`,
  ("@binding:int.ml:126:4:int_sub_th:0", {miz|!(x:int) (y:int).
    (real_of_int:int->real) ((int_sub:int->int->int) (x:int) (y:int)) =
    (real_sub:real->real->real) ((real_of_int:int->real) (x:int))
    ((real_of_int:int->real) (y:int)) [1]
proof
  !(x:int) (y:int).
      (real_of_int:int->real)
      ((int_of_real:real->int)
      ((real_of_int:int->real)
      ((int_add:int->int->int) (x:int) ((int_neg:int->int) (y:int))))) =
      (real_of_int:int->real)
      ((int_add:int->int->int) (x:int) ((int_neg:int->int) (y:int))) [2]
    by REWRITE_TAC [int_abstr];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_sub; real_sub; GSYM int_neg_th; GSYM int_add_th]),2;
|miz}));;

let int_mul = new_definition
  `x * y = int_of_real ((real_of_int x) * (real_of_int y))`;;

let int_mul_th = Miz3_inline.prove
 (`!x y. real_of_int(x * y) = (real_of_int x) * (real_of_int y)`,
  ("@binding:int.ml:134:4:int_mul_th:0", {miz|!(x:int) (y:int).
    (real_of_int:int->real) ((int_mul:int->int->int) (x:int) (y:int)) =
    (real_mul:real->real->real) ((real_of_int:int->real) (x:int))
    ((real_of_int:int->real) (y:int)) [1]
proof
  let x y be int;
  !(m:num).
      (real_of_int:int->real) (x:int) = (real_of_num:num->real)(m:num)
      ==> (?(n:num).
               (real_mul:real->real->real)
               ((real_of_int:int->real) (x:int))
               ((real_of_int:int->real) (y:int)) =
               (real_of_num:num->real)(n:num) \/
               (real_mul:real->real->real)
               ((real_of_int:int->real) (x:int))
               ((real_of_int:int->real) (y:int)) =
               (real_neg:real->real) ((real_of_num:num->real)(n:num))) [2]
  proof
    let m be num;
    assume (real_of_int:int->real) (x:int) =
           (real_of_num:num->real)(m:num) [3];
    !(n:num).
        (real_of_int:int->real) (y:int) =
        (real_of_num:num->real)(n:num)
        ==> (?(n':num).
                 (real_mul:real->real->real)
                 ((real_of_int:int->real) (x:int))
                 ((real_of_int:int->real) (y:int)) =
                 (real_of_num:num->real)(n':num) \/
                 (real_mul:real->real->real)
                 ((real_of_int:int->real) (x:int))
                 ((real_of_int:int->real) (y:int)) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [4]
    proof
      let n be num;
      assume (real_of_int:int->real) (y:int) =
             (real_of_num:num->real)(n:num) [5];
      (?(n':num).
           (real_of_num:num->real)((m:num) * (n:num)) =
           (real_of_num:num->real)(n':num)) \/
      (?(n':num).
           (real_of_num:num->real)((m:num) * (n:num)) =
           (real_neg:real->real) ((real_of_num:num->real)(n':num))) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REAL_EQ_NEG2; REAL_OF_NUM_EQ; GSYM EXISTS_REFL]),3,5;
      (?(n':num).
           (real_mul:real->real->real) ((real_of_num:num->real)(m:num))
           ((real_of_num:num->real)(n:num)) =
           (real_of_num:num->real)(n':num)) \/
      (?(n':num).
           (real_mul:real->real->real) ((real_of_num:num->real)(m:num))
           ((real_of_num:num->real)(n:num)) =
           (real_neg:real->real) ((real_of_num:num->real)(n':num))) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG; REAL_OF_NUM_MUL]),3,5,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ; EXISTS_OR_THM]),3,5,7;
    !(n:num).
        (real_of_int:int->real) (y:int) =
        (real_neg:real->real) ((real_of_num:num->real)(n:num))
        ==> (?(n':num).
                 (real_mul:real->real->real)
                 ((real_of_int:int->real) (x:int))
                 ((real_of_int:int->real) (y:int)) =
                 (real_of_num:num->real)(n':num) \/
                 (real_mul:real->real->real)
                 ((real_of_int:int->real) (x:int))
                 ((real_of_int:int->real) (y:int)) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [8]
    proof
      let n be num;
      assume (real_of_int:int->real) (y:int) =
             (real_neg:real->real) ((real_of_num:num->real)(n:num)) [9];
      (?(n':num).
           (real_neg:real->real)
           ((real_of_num:num->real)((m:num) * (n:num))) =
           (real_of_num:num->real)(n':num)) \/
      (?(n':num).
           (real_neg:real->real)
           ((real_of_num:num->real)((m:num) * (n:num))) =
           (real_neg:real->real) ((real_of_num:num->real)(n':num))) [10]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REAL_EQ_NEG2; REAL_OF_NUM_EQ; GSYM EXISTS_REFL]),3,9;
      (?(n':num).
           (real_mul:real->real->real) ((real_of_num:num->real)(m:num))
           ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
           (real_of_num:num->real)(n':num)) \/
      (?(n':num).
           (real_mul:real->real->real) ((real_of_num:num->real)(m:num))
           ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
           (real_neg:real->real) ((real_of_num:num->real)(n':num))) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG; REAL_OF_NUM_MUL]),3,9,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ; EXISTS_OR_THM]),3,9,11;
  qed by MIZ3_HOL_BRANCHES [""] 2 (X_CHOOSE_THEN (parse_term "n:num") DISJ_CASES_TAC
  (SPEC (parse_term "y:int") dest_int_rep)),3,4,8;
  !(m:num).
      (real_of_int:int->real) (x:int) =
      (real_neg:real->real) ((real_of_num:num->real)(m:num))
      ==> (?(n:num).
               (real_mul:real->real->real)
               ((real_of_int:int->real) (x:int))
               ((real_of_int:int->real) (y:int)) =
               (real_of_num:num->real)(n:num) \/
               (real_mul:real->real->real)
               ((real_of_int:int->real) (x:int))
               ((real_of_int:int->real) (y:int)) =
               (real_neg:real->real) ((real_of_num:num->real)(n:num))) [12]
  proof
    let m be num;
    assume (real_of_int:int->real) (x:int) =
           (real_neg:real->real) ((real_of_num:num->real)(m:num)) [13];
    !(n:num).
        (real_of_int:int->real) (y:int) =
        (real_of_num:num->real)(n:num)
        ==> (?(n':num).
                 (real_mul:real->real->real)
                 ((real_of_int:int->real) (x:int))
                 ((real_of_int:int->real) (y:int)) =
                 (real_of_num:num->real)(n':num) \/
                 (real_mul:real->real->real)
                 ((real_of_int:int->real) (x:int))
                 ((real_of_int:int->real) (y:int)) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [14]
    proof
      let n be num;
      assume (real_of_int:int->real) (y:int) =
             (real_of_num:num->real)(n:num) [15];
      (?(n':num).
           (real_neg:real->real)
           ((real_of_num:num->real)((m:num) * (n:num))) =
           (real_of_num:num->real)(n':num)) \/
      (?(n':num).
           (real_neg:real->real)
           ((real_of_num:num->real)((m:num) * (n:num))) =
           (real_neg:real->real) ((real_of_num:num->real)(n':num))) [16]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REAL_EQ_NEG2; REAL_OF_NUM_EQ; GSYM EXISTS_REFL]),13,15;
      (?(n':num).
           (real_mul:real->real->real)
           ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
           ((real_of_num:num->real)(n:num)) =
           (real_of_num:num->real)(n':num)) \/
      (?(n':num).
           (real_mul:real->real->real)
           ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
           ((real_of_num:num->real)(n:num)) =
           (real_neg:real->real) ((real_of_num:num->real)(n':num))) [17]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG; REAL_OF_NUM_MUL]),13,15,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ; EXISTS_OR_THM]),13,15,17;
    !(n:num).
        (real_of_int:int->real) (y:int) =
        (real_neg:real->real) ((real_of_num:num->real)(n:num))
        ==> (?(n':num).
                 (real_mul:real->real->real)
                 ((real_of_int:int->real) (x:int))
                 ((real_of_int:int->real) (y:int)) =
                 (real_of_num:num->real)(n':num) \/
                 (real_mul:real->real->real)
                 ((real_of_int:int->real) (x:int))
                 ((real_of_int:int->real) (y:int)) =
                 (real_neg:real->real)
                 ((real_of_num:num->real)(n':num))) [18]
    proof
      let n be num;
      assume (real_of_int:int->real) (y:int) =
             (real_neg:real->real) ((real_of_num:num->real)(n:num)) [19];
      (?(n':num).
           (real_of_num:num->real)((m:num) * (n:num)) =
           (real_of_num:num->real)(n':num)) \/
      (?(n':num).
           (real_of_num:num->real)((m:num) * (n:num)) =
           (real_neg:real->real) ((real_of_num:num->real)(n':num))) [20]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REAL_EQ_NEG2; REAL_OF_NUM_EQ; GSYM EXISTS_REFL]),13,19;
      (?(n':num).
           (real_mul:real->real->real)
           ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
           ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
           (real_of_num:num->real)(n':num)) \/
      (?(n':num).
           (real_mul:real->real->real)
           ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
           ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
           (real_neg:real->real) ((real_of_num:num->real)(n':num))) [21]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG; REAL_OF_NUM_MUL]),13,19,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ; EXISTS_OR_THM]),13,19,21;
  qed by MIZ3_HOL_BRANCHES [""] 2 (X_CHOOSE_THEN (parse_term "n:num") DISJ_CASES_TAC
  (SPEC (parse_term "y:int") dest_int_rep)),13,14,18;
  ?(n:num).
      (real_mul:real->real->real) ((real_of_int:int->real) (x:int))
      ((real_of_int:int->real) (y:int)) =
      (real_of_num:num->real)(n:num) \/
      (real_mul:real->real->real) ((real_of_int:int->real) (x:int))
      ((real_of_int:int->real) (y:int)) =
      (real_neg:real->real) ((real_of_num:num->real)(n:num)) [22] by MIZ3_HOL_BRANCHES [] 2 (X_CHOOSE_THEN (parse_term "m:num") DISJ_CASES_TAC
  (SPEC (parse_term "x:int") dest_int_rep)),2,12;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_mul; GSYM int_rep; is_int]),22;
|miz}));;

let int_abs = new_definition
  `abs x = int_of_real(abs(real_of_int x))`;;

let int_abs_th = Miz3_inline.prove
 (`!x. real_of_int(abs x) = abs(real_of_int x)`,
  ("@binding:int.ml:146:4:int_abs_th:0", {miz|!(x:int).
    (real_of_int:int->real) ((int_abs:int->int) (x:int)) =
    (real_abs:real->real) ((real_of_int:int->real) (x:int)) [1]
proof
  let x be int;
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_of_int:int->real) (x:int))
  ==> (real_of_int:int->real)
      ((int_of_real:real->int) ((real_of_int:int->real) (x:int))) =
      (real_of_int:int->real) (x:int) [2]
  proof
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           ((real_of_int:int->real) (x:int)) [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [GSYM int_neg; int_neg_th; int_abstr]),3;
  ~(real_le:real->real->bool) ((real_of_num:num->real)0)
   ((real_of_int:int->real) (x:int))
  ==> (real_of_int:int->real)
      ((int_of_real:real->int)
      ((real_neg:real->real) ((real_of_int:int->real) (x:int)))) =
      (real_neg:real->real) ((real_of_int:int->real) (x:int)) [4]
  proof
    assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_of_int:int->real) (x:int)) [5];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [GSYM int_neg; int_neg_th; int_abstr]),5;
  (real_of_int:int->real)
  ((int_of_real:real->int)
  (if (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_of_int:int->real) (x:int))
   then (real_of_int:int->real) (x:int)
   else (real_neg:real->real) ((real_of_int:int->real) (x:int)))) =
  (if (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_of_int:int->real) (x:int))
   then (real_of_int:int->real) (x:int)
   else (real_neg:real->real) ((real_of_int:int->real) (x:int))) [6]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_abs; real_abs]),6;
|miz}));;

let int_sgn = new_definition
  `int_sgn x = int_of_real(real_sgn(real_of_int x))`;;

let int_sgn_th = Miz3_inline.prove
 (`!x. real_of_int(int_sgn x) = real_sgn(real_of_int x)`,
  ("@binding:int.ml:154:4:int_sgn_th:0", {miz|!(x:int).
    (real_of_int:int->real) ((int_sgn:int->int) (x:int)) =
    (real_sgn:real->real) ((real_of_int:int->real) (x:int)) [1]
proof
  let x be int;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_of_int:int->real) (x:int))
  ==> (integer:real->bool) ((real_of_num:num->real)1) [2]
  proof
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_of_int:int->real) (x:int)) [3];
  qed by MIZ3_HOL_CONTEXT [""] (MESON_TAC [is_int]),3;
  (real_lt:real->real->bool) ((real_of_int:int->real) (x:int))
  ((real_of_num:num->real)0)
  ==> ~(real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_of_int:int->real) (x:int))
  ==> (integer:real->bool)
      ((real_neg:real->real) ((real_of_num:num->real)1)) [4]
  proof
    assume (real_lt:real->real->bool) ((real_of_int:int->real) (x:int))
           ((real_of_num:num->real)0) [5];
    assume ~(real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_of_int:int->real) (x:int)) [6];
  qed by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [is_int]),6,5;
  ~(real_lt:real->real->bool) ((real_of_int:int->real) (x:int))
   ((real_of_num:num->real)0)
  ==> ~(real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_of_int:int->real) (x:int))
  ==> (integer:real->bool) ((real_of_num:num->real)0) [7]
  proof
    assume ~(real_lt:real->real->bool)
            ((real_of_int:int->real) (x:int))
            ((real_of_num:num->real)0) [8];
    assume ~(real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_of_int:int->real) (x:int)) [9];
  qed by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [is_int]),9,8;
  (integer:real->bool)
  (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_of_int:int->real) (x:int))
   then (real_of_num:num->real)1
   else if (real_lt:real->real->bool) ((real_of_int:int->real) (x:int))
           ((real_of_num:num->real)0)
        then (real_neg:real->real) ((real_of_num:num->real)1)
        else (real_of_num:num->real)0) [10]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),2,4,7;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_sgn; real_sgn; GSYM int_rep]),10;
|miz}));;

let int_max = new_definition
  `int_max x y = int_of_real(max (real_of_int x) (real_of_int y))`;;

let int_max_th = Miz3_inline.prove
 (`!x y. real_of_int(max x y) = max (real_of_int x) (real_of_int y)`,
  ("@binding:int.ml:163:4:int_max_th:0", {miz|!(x:int) (y:int).
    (real_of_int:int->real) ((int_max:int->int->int) (x:int) (y:int)) =
    (real_max:real->real->real) ((real_of_int:int->real) (x:int))
    ((real_of_int:int->real) (y:int)) [1]
proof
  let x y be int;
  (real_le:real->real->bool) ((real_of_int:int->real) (x:int))
  ((real_of_int:int->real) (y:int))
  ==> (real_of_int:int->real)
      ((int_of_real:real->int) ((real_of_int:int->real) (y:int))) =
      (real_of_int:int->real) (y:int) [2]
  proof
    assume (real_le:real->real->bool) ((real_of_int:int->real) (x:int))
           ((real_of_int:int->real) (y:int)) [3];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [int_abstr]),3;
  ~(real_le:real->real->bool) ((real_of_int:int->real) (x:int))
   ((real_of_int:int->real) (y:int))
  ==> (real_of_int:int->real)
      ((int_of_real:real->int) ((real_of_int:int->real) (x:int))) =
      (real_of_int:int->real) (x:int) [4]
  proof
    assume ~(real_le:real->real->bool)
            ((real_of_int:int->real) (x:int))
            ((real_of_int:int->real) (y:int)) [5];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [int_abstr]),5;
  (real_of_int:int->real)
  ((int_of_real:real->int)
  (if (real_le:real->real->bool) ((real_of_int:int->real) (x:int))
      ((real_of_int:int->real) (y:int))
   then (real_of_int:int->real) (y:int)
   else (real_of_int:int->real) (x:int))) =
  (if (real_le:real->real->bool) ((real_of_int:int->real) (x:int))
      ((real_of_int:int->real) (y:int))
   then (real_of_int:int->real) (y:int)
   else (real_of_int:int->real) (x:int)) [6]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_max; real_max]),6;
|miz}));;

let int_min = new_definition
  `int_min x y = int_of_real(min (real_of_int x) (real_of_int y))`;;

let int_min_th = Miz3_inline.prove
 (`!x y. real_of_int(min x y) = min (real_of_int x) (real_of_int y)`,
  ("@binding:int.ml:171:4:int_min_th:0", {miz|!(x:int) (y:int).
    (real_of_int:int->real) ((int_min:int->int->int) (x:int) (y:int)) =
    (real_min:real->real->real) ((real_of_int:int->real) (x:int))
    ((real_of_int:int->real) (y:int)) [1]
proof
  let x y be int;
  (real_le:real->real->bool) ((real_of_int:int->real) (x:int))
  ((real_of_int:int->real) (y:int))
  ==> (real_of_int:int->real)
      ((int_of_real:real->int) ((real_of_int:int->real) (x:int))) =
      (real_of_int:int->real) (x:int) [2]
  proof
    assume (real_le:real->real->bool) ((real_of_int:int->real) (x:int))
           ((real_of_int:int->real) (y:int)) [3];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [int_abstr]),3;
  ~(real_le:real->real->bool) ((real_of_int:int->real) (x:int))
   ((real_of_int:int->real) (y:int))
  ==> (real_of_int:int->real)
      ((int_of_real:real->int) ((real_of_int:int->real) (y:int))) =
      (real_of_int:int->real) (y:int) [4]
  proof
    assume ~(real_le:real->real->bool)
            ((real_of_int:int->real) (x:int))
            ((real_of_int:int->real) (y:int)) [5];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [int_abstr]),5;
  (real_of_int:int->real)
  ((int_of_real:real->int)
  (if (real_le:real->real->bool) ((real_of_int:int->real) (x:int))
      ((real_of_int:int->real) (y:int))
   then (real_of_int:int->real) (x:int)
   else (real_of_int:int->real) (y:int))) =
  (if (real_le:real->real->bool) ((real_of_int:int->real) (x:int))
      ((real_of_int:int->real) (y:int))
   then (real_of_int:int->real) (x:int)
   else (real_of_int:int->real) (y:int)) [6]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_min; real_min]),6;
|miz}));;

let int_pow = new_definition
  `x pow n = int_of_real((real_of_int x) pow n)`;;

let int_pow_th = Miz3_inline.prove
 (`!x n. real_of_int(x pow n) = (real_of_int x) pow n`,
  ("@binding:int.ml:179:4:int_pow_th:0", {miz|!(x:int) (n:num).
    (real_of_int:int->real) ((int_pow:int->num->int) (x:int) (n:num)) =
    (real_pow:real->num->real) ((real_of_int:int->real) (x:int))
    (n:num) [1]
proof
  let x be int;
  (real_of_int:int->real)
  ((int_of_real:real->int) ((real_of_num:num->real)1)) =
  (real_of_num:num->real)1 [2]
    by REWRITE_TAC [GSYM int_of_num; int_of_num_th];
  (real_of_int:int->real)
  ((int_of_real:real->int)
  ((real_pow:real->num->real) ((real_of_int:int->real) (x:int)) 0)) =
  (real_pow:real->num->real) ((real_of_int:int->real) (x:int)) 0 [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_pow]),2;
  !(n:num).
      (real_of_int:int->real)
      ((int_of_real:real->int)
      ((real_pow:real->num->real) ((real_of_int:int->real) (x:int))
      (n:num))) =
      (real_pow:real->num->real) ((real_of_int:int->real) (x:int))
      (n:num)
      ==> (real_of_int:int->real)
          ((int_of_real:real->int)
          ((real_pow:real->num->real) ((real_of_int:int->real) (x:int))
          ((SUC:num->num) (n:num)))) =
          (real_pow:real->num->real) ((real_of_int:int->real) (x:int))
          ((SUC:num->num) (n:num)) [4]
  proof
    let n be num;
    assume (real_of_int:int->real)
           ((int_of_real:real->int)
           ((real_pow:real->num->real)
            ((real_of_int:int->real) (x:int))
           (n:num))) =
           (real_pow:real->num->real) ((real_of_int:int->real) (x:int))
           (n:num) [5];
    (real_of_int:int->real)
    ((int_of_real:real->int)
    ((real_mul:real->real->real) ((real_of_int:int->real) (x:int))
    ((real_of_int:int->real)
    ((int_of_real:real->int)
    ((real_pow:real->num->real) ((real_of_int:int->real) (x:int))
    (n:num)))))) =
    (real_mul:real->real->real) ((real_of_int:int->real) (x:int))
    ((real_of_int:int->real)
    ((int_of_real:real->int)
    ((real_pow:real->num->real) ((real_of_int:int->real) (x:int))
    (n:num)))) [6] by ASM_REWRITE_TAC [GSYM int_mul; int_mul_th];
    (real_of_int:int->real)
    ((int_of_real:real->int)
    ((real_mul:real->real->real) ((real_of_int:int->real) (x:int))
    ((real_pow:real->num->real) ((real_of_int:int->real) (x:int))
    (n:num)))) =
    (real_mul:real->real->real) ((real_of_int:int->real) (x:int))
    ((real_pow:real->num->real) ((real_of_int:int->real) (x:int))
    (n:num)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) SUBST1_TAC SYM)),5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_pow]),5,7;
  !(n:num).
      (real_of_int:int->real)
      ((int_of_real:real->int)
      ((real_pow:real->num->real) ((real_of_int:int->real) (x:int))
      (n:num))) =
      (real_pow:real->num->real) ((real_of_int:int->real) (x:int))
      (n:num) [8] by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_pow]),8;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* All collected into a single rewrite                                       *)
(* ------------------------------------------------------------------------- *)

let REAL_OF_INT_CLAUSES = Miz3_inline.prove
 (`(!x y. real_of_int x = real_of_int y <=> x = y) /\
   (!x y. real_of_int x >= real_of_int y <=> x >= y) /\
   (!x y. real_of_int x > real_of_int y <=> x > y) /\
   (!x y. real_of_int x <= real_of_int y <=> x <= y) /\
   (!x y. real_of_int x < real_of_int y <=> x < y) /\
   (!x y. max (real_of_int x) (real_of_int y) = real_of_int(max x y)) /\
   (!x y. min (real_of_int x) (real_of_int y) = real_of_int(min x y)) /\
   (!n. &n = real_of_int(&n)) /\
   (!x. --real_of_int x = real_of_int(--x)) /\
   (!x. abs(real_of_int x) = real_of_int(abs x)) /\
   (!x y. max (real_of_int x) (real_of_int y) = real_of_int(max x y)) /\
   (!x y. min (real_of_int x) (real_of_int y) = real_of_int(min x y)) /\
   (!x. real_sgn (real_of_int x) = real_of_int(int_sgn x)) /\
   (!x y. real_of_int x + real_of_int y = real_of_int(x + y)) /\
   (!x y. real_of_int x - real_of_int y = real_of_int(x - y)) /\
   (!x y. real_of_int x * real_of_int y = real_of_int(x * y)) /\
   (!x n. real_of_int x pow n = real_of_int(x pow n))`,
  ("@binding:int.ml:191:4:REAL_OF_INT_CLAUSES:0", {miz|(!(x:int) (y:int).
     ((real_of_int:int->real) (x:int) =
      (real_of_int:int->real) (y:int)) =
     (x:int) =
     (y:int)) /\
(!(x:int) (y:int).
     (real_ge:real->real->bool) ((real_of_int:int->real) (x:int))
     ((real_of_int:int->real) (y:int)) =
     (int_ge:int->int->bool) (x:int) (y:int)) /\
(!(x:int) (y:int).
     (real_gt:real->real->bool) ((real_of_int:int->real) (x:int))
     ((real_of_int:int->real) (y:int)) =
     (int_gt:int->int->bool) (x:int) (y:int)) /\
(!(x:int) (y:int).
     (real_le:real->real->bool) ((real_of_int:int->real) (x:int))
     ((real_of_int:int->real) (y:int)) =
     (int_le:int->int->bool) (x:int) (y:int)) /\
(!(x:int) (y:int).
     (real_lt:real->real->bool) ((real_of_int:int->real) (x:int))
     ((real_of_int:int->real) (y:int)) =
     (int_lt:int->int->bool) (x:int) (y:int)) /\
(!(x:int) (y:int).
     (real_max:real->real->real) ((real_of_int:int->real) (x:int))
     ((real_of_int:int->real) (y:int)) =
     (real_of_int:int->real) ((int_max:int->int->int) (x:int) (y:int))) /\
(!(x:int) (y:int).
     (real_min:real->real->real) ((real_of_int:int->real) (x:int))
     ((real_of_int:int->real) (y:int)) =
     (real_of_int:int->real) ((int_min:int->int->int) (x:int) (y:int))) /\
(!(n:num).
     (real_of_num:num->real)(n:num) =
     (real_of_int:int->real) ((int_of_num:num->int)(n:num))) /\
(!(x:int).
     (real_neg:real->real) ((real_of_int:int->real) (x:int)) =
     (real_of_int:int->real) ((int_neg:int->int) (x:int))) /\
(!(x:int).
     (real_abs:real->real) ((real_of_int:int->real) (x:int)) =
     (real_of_int:int->real) ((int_abs:int->int) (x:int))) /\
(!(x:int) (y:int).
     (real_max:real->real->real) ((real_of_int:int->real) (x:int))
     ((real_of_int:int->real) (y:int)) =
     (real_of_int:int->real) ((int_max:int->int->int) (x:int) (y:int))) /\
(!(x:int) (y:int).
     (real_min:real->real->real) ((real_of_int:int->real) (x:int))
     ((real_of_int:int->real) (y:int)) =
     (real_of_int:int->real) ((int_min:int->int->int) (x:int) (y:int))) /\
(!(x:int).
     (real_sgn:real->real) ((real_of_int:int->real) (x:int)) =
     (real_of_int:int->real) ((int_sgn:int->int) (x:int))) /\
(!(x:int) (y:int).
     (real_add:real->real->real) ((real_of_int:int->real) (x:int))
     ((real_of_int:int->real) (y:int)) =
     (real_of_int:int->real) ((int_add:int->int->int) (x:int) (y:int))) /\
(!(x:int) (y:int).
     (real_sub:real->real->real) ((real_of_int:int->real) (x:int))
     ((real_of_int:int->real) (y:int)) =
     (real_of_int:int->real) ((int_sub:int->int->int) (x:int) (y:int))) /\
(!(x:int) (y:int).
     (real_mul:real->real->real) ((real_of_int:int->real) (x:int))
     ((real_of_int:int->real) (y:int)) =
     (real_of_int:int->real) ((int_mul:int->int->int) (x:int) (y:int))) /\
(!(x:int) (n:num).
     (real_pow:real->num->real) ((real_of_int:int->real) (x:int))
     (n:num) =
     (real_of_int:int->real) ((int_pow:int->num->int) (x:int) (n:num))) [1] by REWRITE_TAC
  [int_eq;
  int_ge;
  int_gt;
  int_le;
  int_lt;
  int_max_th;
  int_min_th;
  int_of_num_th;
  int_neg_th;
  int_abs_th;
  int_max_th;
  int_min_th;
  int_sgn_th;
  int_add_th;
  int_sub_th;
  int_mul_th;
  int_pow_th];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A few convenient theorems about the integer type.                         *)
(* ------------------------------------------------------------------------- *)

let INT_IMAGE = Miz3_inline.prove
 (`!x. (?n. x = &n) \/ (?n. x = --(&n))`,
  ("@binding:int.ml:217:4:INT_IMAGE:0", {miz|!(x:int).
    (?(n:num). (x:int) = (int_of_num:num->int)(n:num)) \/
    (?(n:num).
         (x:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num))) [1]
proof
  let x be int;
  !(n:num).
      (real_of_int:int->real) (x:int) = (real_of_num:num->real)(n:num)
      ==> (?(n':num). (x:int) = (int_of_num:num->int)(n':num)) \/
          (?(n':num).
               (x:int) =
               (int_neg:int->int) ((int_of_num:num->int)(n':num))) [2]
  proof
    let n be num;
    assume (real_of_int:int->real) (x:int) =
           (real_of_num:num->real)(n:num) [3];
    (int_of_real:real->int) ((real_of_num:num->real)(n:num)) =
    (int_of_real:real->int) ((real_of_num:num->real)(n:num)) [4]
      by REWRITE_TAC [int_abstr];
    ?(n':num).
        (int_of_real:real->int) ((real_of_num:num->real)(n:num)) =
        (int_of_real:real->int) ((real_of_num:num->real)(n':num)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "n:num")),4;
    (?(n':num).
         (int_of_real:real->int) ((real_of_num:num->real)(n:num)) =
         (int_of_real:real->int) ((real_of_num:num->real)(n':num))) \/
    (?(n':num).
         (int_of_real:real->int) ((real_of_num:num->real)(n:num)) =
         (int_of_real:real->int)
         ((real_neg:real->real)
         ((real_of_int:int->real)
         ((int_of_real:real->int) ((real_of_num:num->real)(n':num)))))) [6]
      by MIZ3_HOL_BRANCHES [] 1 (DISJ1_TAC),5;
    (?(n':num).
         (int_of_real:real->int) ((real_of_num:num->real)(n:num)) =
         (int_of_num:num->int)(n':num)) \/
    (?(n':num).
         (int_of_real:real->int) ((real_of_num:num->real)(n:num)) =
         (int_neg:int->int) ((int_of_num:num->int)(n':num))) [7]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_of_num; int_neg]),6;
    (x:int) = (int_of_real:real->int) ((real_of_num:num->real)(n:num))
    ==> (?(n':num). (x:int) = (int_of_num:num->int)(n':num)) \/
        (?(n':num).
             (x:int) =
             (int_neg:int->int) ((int_of_num:num->int)(n':num))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN SUBST1_TAC),7;
    (int_of_real:real->int) ((real_of_int:int->real) (x:int)) =
    (int_of_real:real->int) ((real_of_num:num->real)(n:num))
    ==> (?(n':num). (x:int) = (int_of_num:num->int)(n':num)) \/
        (?(n':num).
             (x:int) =
             (int_neg:int->int) ((int_of_num:num->int)(n':num))) [9]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_abstr]),8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) MP_TAC (AP_TERM (parse_term "int_of_real")))),3,9;
  !(n:num).
      (real_of_int:int->real) (x:int) =
      (real_neg:real->real) ((real_of_num:num->real)(n:num))
      ==> (?(n':num). (x:int) = (int_of_num:num->int)(n':num)) \/
          (?(n':num).
               (x:int) =
               (int_neg:int->int) ((int_of_num:num->int)(n':num))) [10]
  proof
    let n be num;
    assume (real_of_int:int->real) (x:int) =
           (real_neg:real->real) ((real_of_num:num->real)(n:num)) [11];
    (int_of_real:real->int)
    ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
    (int_of_real:real->int)
    ((real_neg:real->real)
    ((real_of_int:int->real)
    ((int_of_real:real->int) ((real_of_num:num->real)(n:num))))) [12]
      by REWRITE_TAC [GSYM int_of_num; int_of_num_th];
    ?(n':num).
        (int_of_real:real->int)
        ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
        (int_of_real:real->int)
        ((real_neg:real->real)
        ((real_of_int:int->real)
        ((int_of_real:real->int) ((real_of_num:num->real)(n':num))))) [13]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "n:num")),12;
    (?(n':num).
         (int_of_real:real->int)
         ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
         (int_of_real:real->int) ((real_of_num:num->real)(n':num))) \/
    (?(n':num).
         (int_of_real:real->int)
         ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
         (int_of_real:real->int)
         ((real_neg:real->real)
         ((real_of_int:int->real)
         ((int_of_real:real->int) ((real_of_num:num->real)(n':num)))))) [14]
      by MIZ3_HOL_BRANCHES [] 1 (DISJ2_TAC),13;
    (?(n':num).
         (int_of_real:real->int)
         ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
         (int_of_num:num->int)(n':num)) \/
    (?(n':num).
         (int_of_real:real->int)
         ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
         (int_neg:int->int) ((int_of_num:num->int)(n':num))) [15]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_of_num; int_neg]),14;
    (x:int) =
    (int_of_real:real->int)
    ((real_neg:real->real) ((real_of_num:num->real)(n:num)))
    ==> (?(n':num). (x:int) = (int_of_num:num->int)(n':num)) \/
        (?(n':num).
             (x:int) =
             (int_neg:int->int) ((int_of_num:num->int)(n':num))) [16]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN SUBST1_TAC),15;
    (int_of_real:real->int) ((real_of_int:int->real) (x:int)) =
    (int_of_real:real->int)
    ((real_neg:real->real) ((real_of_num:num->real)(n:num)))
    ==> (?(n':num). (x:int) = (int_of_num:num->int)(n':num)) \/
        (?(n':num).
             (x:int) =
             (int_neg:int->int) ((int_of_num:num->int)(n':num))) [17]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_abstr]),16;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) MP_TAC (AP_TERM (parse_term "int_of_real")))),11,17;
qed by MIZ3_HOL_BRANCHES [] 2 (X_CHOOSE_THEN (parse_term "n:num") DISJ_CASES_TAC
  (SPEC (parse_term "x:int") dest_int_rep)),2,10;
|miz}));;

let FORALL_INT_CASES = Miz3_inline.prove
 (`!P:int->bool. (!x. P x) <=> (!n. P(&n)) /\ (!n. P(-- &n))`,
  ("@binding:int.ml:227:4:FORALL_INT_CASES:0", {miz|!(P:int->bool).
    (!(x:int). (P:int->bool) (x:int)) =
    ((!(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) /\
     (!(n:num).
          (P:int->bool)
          ((int_neg:int->int) ((int_of_num:num->int)(n:num))))) [1] by MESON_TAC [INT_IMAGE];
|miz}));;

let EXISTS_INT_CASES = Miz3_inline.prove
 (`!P:int->bool. (?x. P x) <=> (?n. P(&n)) \/ (?n. P(-- &n))`,
  ("@binding:int.ml:231:4:EXISTS_INT_CASES:0", {miz|!(P:int->bool).
    (?(x:int). (P:int->bool) (x:int)) =
    ((?(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) \/
     (?(n:num).
          (P:int->bool)
          ((int_neg:int->int) ((int_of_num:num->int)(n:num))))) [1] by MESON_TAC [INT_IMAGE];
|miz}));;

let INT_LT_DISCRETE = Miz3_inline.prove
 (`!x y. x < y <=> (x + &1) <= y`,
  ("@binding:int.ml:235:4:INT_LT_DISCRETE:0", {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) (x:int) (y:int) =
    (int_le:int->int->bool)
    ((int_add:int->int->int) (x:int) ((int_of_num:num->int)1))
    (y:int) [1]
proof
  let x y be int;
  !(m:num).
      (real_lt:real->real->bool)
      ((real_of_int:int->real) ((int_of_num:num->int)(m:num)))
      ((real_of_int:int->real) (y:int)) =
      (real_le:real->real->bool)
      ((real_add:real->real->real)
       ((real_of_int:int->real) ((int_of_num:num->int)(m:num)))
      ((real_of_int:int->real) ((int_of_num:num->int)1)))
      ((real_of_int:int->real) (y:int)) [2]
  proof
    let m be num;
    !(n:num).
        (real_lt:real->real->bool)
        ((real_of_int:int->real) ((int_of_num:num->int)(m:num)))
        ((real_of_int:int->real) ((int_of_num:num->int)(n:num))) =
        (real_le:real->real->bool)
        ((real_add:real->real->real)
         ((real_of_int:int->real) ((int_of_num:num->int)(m:num)))
        ((real_of_int:int->real) ((int_of_num:num->int)1)))
        ((real_of_int:int->real) ((int_of_num:num->int)(n:num))) [3]
    proof
      let n be num;
      ((m:num) < (n:num)) = ((SUC:num->num) (m:num) <= (n:num)) [4]
        by REWRITE_TAC [ADD_CLAUSES; LE_SUC_LT; LT_SUC_LE];
      ((m:num) < (n:num)) = (1 + (m:num) <= (n:num)) [5]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ADD1; ONCE_REWRITE_RULE [ADD_SYM] (GSYM ADD1)]),4;
      (real_lt:real->real->bool) ((real_of_num:num->real)(m:num))
      ((real_of_num:num->real)(n:num)) =
      (real_le:real->real->bool)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(m:num)))
      ((real_of_num:num->real)(n:num)) [6]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_OF_NUM_LE; REAL_OF_NUM_LT; REAL_OF_NUM_ADD]),5;
      (real_lt:real->real->bool) ((real_of_num:num->real)(m:num))
      ((real_of_num:num->real)(n:num)) =
      (real_le:real->real->bool)
      ((real_add:real->real->real) ((real_of_num:num->real)(m:num))
      ((real_of_num:num->real)1))
      ((real_of_num:num->real)(n:num)) [7]
        by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [REAL_ADD_SYM]),6;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_neg_th; int_of_num_th]),7;
    !(n:num).
        (real_lt:real->real->bool)
        ((real_of_int:int->real) ((int_of_num:num->int)(m:num)))
        ((real_of_int:int->real)
        ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) =
        (real_le:real->real->bool)
        ((real_add:real->real->real)
         ((real_of_int:int->real) ((int_of_num:num->int)(m:num)))
        ((real_of_int:int->real) ((int_of_num:num->int)1)))
        ((real_of_int:int->real)
        ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) [8]
    proof
      let n be num;
      ((n:num) + (m:num) < 0) = ((SUC:num->num) (n:num) + (m:num) <= 0) [9]
        by REWRITE_TAC [ADD_CLAUSES; LE_SUC_LT; LT_SUC_LE];
      ((n:num) + (m:num) < 0) = ((1 + (n:num)) + (m:num) <= 0) [10]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ADD1; ONCE_REWRITE_RULE [ADD_SYM] (GSYM ADD1)]),9;
      (real_lt:real->real->bool)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)(m:num)))
      ((real_of_num:num->real)0) =
      (real_le:real->real->bool)
      ((real_add:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)(n:num)))
      ((real_of_num:num->real)(m:num)))
      ((real_of_num:num->real)0) [11]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_OF_NUM_LE; REAL_OF_NUM_LT; REAL_OF_NUM_ADD]),10;
      (real_lt:real->real->bool)
      ((real_add:real->real->real) ((real_of_num:num->real)(m:num))
      ((real_of_num:num->real)(n:num)))
      ((real_of_num:num->real)0) =
      (real_le:real->real->bool)
      ((real_add:real->real->real) ((real_of_num:num->real)(m:num))
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(n:num))))
      ((real_of_num:num->real)0) [12]
        by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [REAL_ADD_SYM]),11;
      (real_lt:real->real->bool)
      ((real_add:real->real->real) ((real_of_num:num->real)(m:num))
      ((real_of_num:num->real)(n:num)))
      ((real_of_num:num->real)0) =
      (real_le:real->real->bool)
      ((real_add:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(m:num))
       ((real_of_num:num->real)1))
      ((real_of_num:num->real)(n:num)))
      ((real_of_num:num->real)0) [13]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_ADD_ASSOC]),12;
      (real_lt:real->real->bool) ((real_of_num:num->real)(m:num))
      ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
      (real_le:real->real->bool)
      ((real_add:real->real->real) ((real_of_num:num->real)(m:num))
      ((real_of_num:num->real)1))
      ((real_neg:real->real) ((real_of_num:num->real)(n:num))) [14]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_LE_LNEG; REAL_LT_LNEG; REAL_LE_RNEG; REAL_LT_RNEG]),13;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_neg_th; int_of_num_th]),14;
  qed by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_THEN (X_CHOOSE_THEN (parse_term "n:num") SUBST1_TAC)
  (SPEC (parse_term "y:int") INT_IMAGE)),3,8;
  !(m:num).
      (real_lt:real->real->bool)
      ((real_of_int:int->real)
      ((int_neg:int->int) ((int_of_num:num->int)(m:num))))
      ((real_of_int:int->real) (y:int)) =
      (real_le:real->real->bool)
      ((real_add:real->real->real)
       ((real_of_int:int->real)
       ((int_neg:int->int) ((int_of_num:num->int)(m:num))))
      ((real_of_int:int->real) ((int_of_num:num->int)1)))
      ((real_of_int:int->real) (y:int)) [15]
  proof
    let m be num;
    !(n:num).
        (real_lt:real->real->bool)
        ((real_of_int:int->real)
        ((int_neg:int->int) ((int_of_num:num->int)(m:num))))
        ((real_of_int:int->real) ((int_of_num:num->int)(n:num))) =
        (real_le:real->real->bool)
        ((real_add:real->real->real)
         ((real_of_int:int->real)
         ((int_neg:int->int) ((int_of_num:num->int)(m:num))))
        ((real_of_int:int->real) ((int_of_num:num->int)1)))
        ((real_of_int:int->real) ((int_of_num:num->int)(n:num))) [16]
    proof
      let n be num;
      (0 < (n:num) + (m:num)) = ((SUC:num->num) 0 <= (n:num) + (m:num)) [17]
        by REWRITE_TAC [ADD_CLAUSES; LE_SUC_LT; LT_SUC_LE];
      (0 < (n:num) + (m:num)) = (1 <= (n:num) + (m:num)) [18]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SYM (REWRITE_CONV [ARITH_SUC] (parse_term "SUC 0"))]),17;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)(m:num))) =
      (real_le:real->real->bool) ((real_of_num:num->real)1)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)(m:num))) [19]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_OF_NUM_LE; REAL_OF_NUM_LT; REAL_OF_NUM_ADD]),18;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)(m:num))) =
      (real_le:real->real->bool)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_neg:real->real) ((real_of_num:num->real)(m:num))))
      ((real_of_num:num->real)(n:num)) [20]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM real_sub; REAL_LE_SUB_RADD]),19;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_add:real->real->real) ((real_of_num:num->real)(m:num))
      ((real_of_num:num->real)(n:num))) =
      (real_le:real->real->bool)
      ((real_add:real->real->real)
       ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
      ((real_of_num:num->real)1))
      ((real_of_num:num->real)(n:num)) [21]
        by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [REAL_ADD_SYM]),20;
      (real_lt:real->real->bool)
      ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
      ((real_of_num:num->real)(n:num)) =
      (real_le:real->real->bool)
      ((real_add:real->real->real)
       ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
      ((real_of_num:num->real)1))
      ((real_of_num:num->real)(n:num)) [22]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_LE_LNEG; REAL_LT_LNEG; REAL_LE_RNEG; REAL_LT_RNEG]),21;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_neg_th; int_of_num_th]),22;
    !(n:num).
        (real_lt:real->real->bool)
        ((real_of_int:int->real)
        ((int_neg:int->int) ((int_of_num:num->int)(m:num))))
        ((real_of_int:int->real)
        ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) =
        (real_le:real->real->bool)
        ((real_add:real->real->real)
         ((real_of_int:int->real)
         ((int_neg:int->int) ((int_of_num:num->int)(m:num))))
        ((real_of_int:int->real) ((int_of_num:num->int)1)))
        ((real_of_int:int->real)
        ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) [23]
    proof
      let n be num;
      ((n:num) < (m:num)) = ((SUC:num->num) (n:num) <= 0 + (m:num)) [24]
        by REWRITE_TAC [ADD_CLAUSES; LE_SUC_LT; LT_SUC_LE];
      ((n:num) < (m:num)) = (1 + (n:num) <= 0 + (m:num)) [25]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ADD1; ONCE_REWRITE_RULE [ADD_SYM] (GSYM ADD1)]),24;
      (real_lt:real->real->bool) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)(m:num)) =
      (real_le:real->real->bool)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(n:num)))
      ((real_add:real->real->real) ((real_of_num:num->real)0)
      ((real_of_num:num->real)(m:num))) [26]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_OF_NUM_LE; REAL_OF_NUM_LT; REAL_OF_NUM_ADD]),25;
      (real_lt:real->real->bool) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)(m:num)) =
      (real_le:real->real->bool)
      ((real_add:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)(n:num)))
      ((real_neg:real->real) ((real_of_num:num->real)(m:num))))
      ((real_of_num:num->real)0) [27]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM real_sub; REAL_LE_SUB_RADD]),26;
      (real_lt:real->real->bool) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)(m:num)) =
      (real_le:real->real->bool)
      ((real_add:real->real->real)
       ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(n:num))))
      ((real_of_num:num->real)0) [28]
        by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [REAL_ADD_SYM]),27;
      (real_lt:real->real->bool) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)(m:num)) =
      (real_le:real->real->bool)
      ((real_add:real->real->real)
       ((real_add:real->real->real)
        ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
       ((real_of_num:num->real)1))
      ((real_of_num:num->real)(n:num)))
      ((real_of_num:num->real)0) [29]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_ADD_ASSOC]),28;
      (real_lt:real->real->bool) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)(m:num)) =
      (real_le:real->real->bool)
      ((real_add:real->real->real)
       ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
      ((real_of_num:num->real)1))
      ((real_neg:real->real) ((real_of_num:num->real)(n:num))) [30]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_LE_LNEG; REAL_LT_LNEG; REAL_LE_RNEG; REAL_LT_RNEG]),29;
      (real_lt:real->real->bool)
      ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
      ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
      (real_le:real->real->bool)
      ((real_add:real->real->real)
       ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
      ((real_of_num:num->real)1))
      ((real_neg:real->real) ((real_of_num:num->real)(n:num))) [31]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_LE_NEG2; REAL_LT_NEG2]),30;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_neg_th; int_of_num_th]),31;
  qed by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_THEN (X_CHOOSE_THEN (parse_term "n:num") SUBST1_TAC)
  (SPEC (parse_term "y:int") INT_IMAGE)),16,23;
  (real_lt:real->real->bool) ((real_of_int:int->real) (x:int))
  ((real_of_int:int->real) (y:int)) =
  (real_le:real->real->bool)
  ((real_add:real->real->real) ((real_of_int:int->real) (x:int))
  ((real_of_int:int->real) ((int_of_num:num->int)1)))
  ((real_of_int:int->real) (y:int)) [32] by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_THEN (X_CHOOSE_THEN (parse_term "m:num") SUBST1_TAC)
  (SPEC (parse_term "x:int") INT_IMAGE)),2,15;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_le; int_lt; int_add_th]),32;
|miz}));;

let INT_GT_DISCRETE = Miz3_inline.prove
 (`!x y. x > y <=> x >= (y + &1)`,
  ("@binding:int.ml:254:4:INT_GT_DISCRETE:0", {miz|!(x:int) (y:int).
    (int_gt:int->int->bool) (x:int) (y:int) =
    (int_ge:int->int->bool) (x:int)
    ((int_add:int->int->int) (y:int) ((int_of_num:num->int)1)) [1]
proof
  !(x:int) (y:int).
      (int_lt:int->int->bool) (y:int) (x:int) =
      (int_le:int->int->bool)
      ((int_add:int->int->int) (y:int) ((int_of_num:num->int)1))
      (x:int) [2] by MATCH_ACCEPT_TAC INT_LT_DISCRETE;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_gt; int_ge; real_ge; real_gt; GSYM int_le; GSYM int_lt]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Conversions of integer constants to and from OCaml numbers.               *)
(* ------------------------------------------------------------------------- *)

let is_intconst tm =
  match tm with
    Comb(Const("int_of_num",_),n) -> is_numeral n
  | Comb(Const("int_neg",_),Comb(Const("int_of_num",_),n)) ->
      is_numeral n && not(dest_numeral n =/ num_0)
  | _ -> false;;

let dest_intconst tm =
  match tm with
    Comb(Const("int_of_num",_),n) -> dest_numeral n
  | Comb(Const("int_neg",_),Comb(Const("int_of_num",_),n)) ->
        let nn = dest_numeral n in
        if nn <>/ num_0 then minus_num(dest_numeral n)
        else failwith "dest_intconst"
  | _ -> failwith "dest_intconst";;

let mk_intconst =
  let cast_tm = `int_of_num` and neg_tm = `int_neg` in
  let mk_numconst n = mk_comb(cast_tm,mk_numeral n) in
  fun x -> if x </ num_0 then mk_comb(neg_tm,mk_numconst(minus_num x))
           else mk_numconst x;;

(* ------------------------------------------------------------------------- *)
(* A simple procedure to lift most universal real theorems to integers.      *)
(* For a more complete procedure, give required term to INT_ARITH (below).   *)
(* ------------------------------------------------------------------------- *)

let INT_OF_REAL_THM =
  let dest = `real_of_int`
  and real_ty = `:real`
  and int_ty = `:int`
  and cond_th = Miz3_inline.prove
   (`real_of_int(if b then x else y) =
       if b then real_of_int x else real_of_int y`,
    ("@binding:int.ml:294:16:__miz3_local_12823:0", {miz|parameter b be bool;
parameter x y be int;
(real_of_int:int->real) (if (b:bool) then (x:int) else (y:int)) =
(if (b:bool)
 then (real_of_int:int->real) (x:int)
 else (real_of_int:int->real) (y:int)) [1]
proof
  (b:bool)
  ==> (real_of_int:int->real) (x:int) =
      (if (T:bool)
       then (real_of_int:int->real) (x:int)
       else (real_of_int:int->real) (y:int)) [2]
  proof
    assume (b:bool) [3];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC []),3;
  ~(b:bool)
  ==> (real_of_int:int->real) (y:int) =
      (if (F:bool)
       then (real_of_int:int->real) (x:int)
       else (real_of_int:int->real) (y:int)) [4]
  proof
    assume ~(b:bool) [5];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC []),5;
qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
|miz})) in
  let thlist = map GSYM
   [int_eq; int_le; int_lt; int_ge; int_gt;
    int_of_num_th; int_neg_th; int_add_th; int_mul_th; int_sgn_th;
    int_sub_th; int_abs_th; int_max_th; int_min_th; int_pow_th; cond_th] in
  let REW_RULE = GEN_REWRITE_RULE DEPTH_CONV thlist in
  let int_tm_of_real_var v =
    let s,ty = dest_var v in
    if ty = real_ty then mk_comb(dest,mk_var(s,int_ty)) else v in
  let int_of_real_var v =
    let s,ty = dest_var v in
    if ty = real_ty then mk_var(s,int_ty) else v in
  let INT_OF_REAL_THM1 th =
    let newavs = subtract (frees (concl th)) (freesl (hyp th)) in
    let avs,bod = strip_forall(concl th) in
    let allavs = newavs@avs in
    let avs' = map int_tm_of_real_var allavs in
    let avs'' = map int_of_real_var avs in
    GENL avs'' (REW_RULE(SPECL avs' (GENL newavs th))) in
  let rec INT_OF_REAL_THM th =
    if is_conj(concl th) then CONJ (INT_OF_REAL_THM (CONJUNCT1 th))
                                   (INT_OF_REAL_THM (CONJUNCT2 th))
    else INT_OF_REAL_THM1 th in
  INT_OF_REAL_THM;;

(* ------------------------------------------------------------------------- *)
(* Collect together all the theorems derived automatically.                  *)
(* ------------------------------------------------------------------------- *)

let INT_ABS_0 = (Miz3_inline.theorem "@binding:int.ml:326:4:INT_ABS_0:0" {miz|(int_abs:int->int) ((int_of_num:num->int)0) = (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_0);
|miz});;
let INT_ABS_1 = (Miz3_inline.theorem "@binding:int.ml:327:4:INT_ABS_1:0" {miz|(int_abs:int->int) ((int_of_num:num->int)1) = (int_of_num:num->int)1 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_1);
|miz});;
let INT_ABS_ABS = (Miz3_inline.theorem "@binding:int.ml:328:4:INT_ABS_ABS:0" {miz|!(x:int).
    (int_abs:int->int) ((int_abs:int->int) (x:int)) =
    (int_abs:int->int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_ABS);
|miz});;
let INT_ABS_BETWEEN = (Miz3_inline.theorem "@binding:int.ml:329:4:INT_ABS_BETWEEN:0" {miz|!(x:int) (y:int) (d:int).
    ((int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int) /\
     (int_lt:int->int->bool) ((int_sub:int->int->int) (x:int) (d:int))
     (y:int) /\
     (int_lt:int->int->bool) (y:int)
     ((int_add:int->int->int) (x:int) (d:int))) =
    (int_lt:int->int->bool)
    ((int_abs:int->int) ((int_sub:int->int->int) (y:int) (x:int)))
    (d:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_BETWEEN);
|miz});;
let INT_ABS_BETWEEN1 = (Miz3_inline.theorem "@binding:int.ml:330:4:INT_ABS_BETWEEN1:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (x:int) (z:int) /\
    (int_lt:int->int->bool)
    ((int_abs:int->int) ((int_sub:int->int->int) (y:int) (x:int)))
    ((int_sub:int->int->int) (z:int) (x:int))
    ==> (int_lt:int->int->bool) (y:int) (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_BETWEEN1);
|miz});;
let INT_ABS_BETWEEN2 = (Miz3_inline.theorem "@binding:int.ml:331:4:INT_ABS_BETWEEN2:0" {miz|!(x0:int) (x:int) (y0:int) (y:int).
    (int_lt:int->int->bool) (x0:int) (y0:int) /\
    (int_lt:int->int->bool)
    ((int_mul:int->int->int) ((int_of_num:num->int)2)
    ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (x0:int))))
    ((int_sub:int->int->int) (y0:int) (x0:int)) /\
    (int_lt:int->int->bool)
    ((int_mul:int->int->int) ((int_of_num:num->int)2)
    ((int_abs:int->int) ((int_sub:int->int->int) (y:int) (y0:int))))
    ((int_sub:int->int->int) (y0:int) (x0:int))
    ==> (int_lt:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_BETWEEN2);
|miz});;
let INT_ABS_BOUND = (Miz3_inline.theorem "@binding:int.ml:332:4:INT_ABS_BOUND:0" {miz|!(x:int) (y:int) (d:int).
    (int_lt:int->int->bool)
    ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int)))
    (d:int)
    ==> (int_lt:int->int->bool) (y:int)
        ((int_add:int->int->int) (x:int) (d:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_BOUND);
|miz});;
let INT_ABS_BOUNDS = (Miz3_inline.theorem "@binding:int.ml:333:4:INT_ABS_BOUNDS:0" {miz|!(x:int) (k:int).
    (int_le:int->int->bool) ((int_abs:int->int) (x:int)) (k:int) =
    ((int_le:int->int->bool) ((int_neg:int->int) (k:int)) (x:int) /\
     (int_le:int->int->bool) (x:int) (k:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_BOUNDS);
|miz});;
let INT_ABS_CASES = (Miz3_inline.theorem "@binding:int.ml:334:4:INT_ABS_CASES:0" {miz|!(x:int).
    (x:int) = (int_of_num:num->int)0 \/
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_abs:int->int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_CASES);
|miz});;
let INT_ABS_CIRCLE = (Miz3_inline.theorem "@binding:int.ml:335:4:INT_ABS_CIRCLE:0" {miz|!(x:int) (y:int) (h:int).
    (int_lt:int->int->bool) ((int_abs:int->int) (h:int))
    ((int_sub:int->int->int) ((int_abs:int->int) (y:int))
    ((int_abs:int->int) (x:int)))
    ==> (int_lt:int->int->bool)
        ((int_abs:int->int) ((int_add:int->int->int) (x:int) (h:int)))
        ((int_abs:int->int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_CIRCLE);
|miz});;
let INT_ABS_LE = (Miz3_inline.theorem "@binding:int.ml:336:4:INT_ABS_LE:0" {miz|!(x:int). (int_le:int->int->bool) (x:int) ((int_abs:int->int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_LE);
|miz});;
let INT_ABS_MUL = (Miz3_inline.theorem "@binding:int.ml:337:4:INT_ABS_MUL:0" {miz|!(x:int) (y:int).
    (int_abs:int->int) ((int_mul:int->int->int) (x:int) (y:int)) =
    (int_mul:int->int->int) ((int_abs:int->int) (x:int))
    ((int_abs:int->int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_MUL);
|miz});;
let INT_ABS_NEG = (Miz3_inline.theorem "@binding:int.ml:338:4:INT_ABS_NEG:0" {miz|!(x:int).
    (int_abs:int->int) ((int_neg:int->int) (x:int)) =
    (int_abs:int->int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_NEG);
|miz});;
let INT_ABS_NUM = (Miz3_inline.theorem "@binding:int.ml:339:4:INT_ABS_NUM:0" {miz|!(n:num).
    (int_abs:int->int) ((int_of_num:num->int)(n:num)) =
    (int_of_num:num->int)(n:num) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_NUM);
|miz});;
let INT_ABS_NZ = (Miz3_inline.theorem "@binding:int.ml:340:4:INT_ABS_NZ:0" {miz|!(x:int).
    ~((x:int) = (int_of_num:num->int)0) =
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_abs:int->int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_NZ);
|miz});;
let INT_ABS_POS = (Miz3_inline.theorem "@binding:int.ml:341:4:INT_ABS_POS:0" {miz|!(x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_abs:int->int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_POS);
|miz});;
let INT_ABS_POW = (Miz3_inline.theorem "@binding:int.ml:342:4:INT_ABS_POW:0" {miz|!(x:int) (n:num).
    (int_abs:int->int) ((int_pow:int->num->int) (x:int) (n:num)) =
    (int_pow:int->num->int) ((int_abs:int->int) (x:int)) (n:num) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_POW);
|miz});;
let INT_ABS_REFL = (Miz3_inline.theorem "@binding:int.ml:343:4:INT_ABS_REFL:0" {miz|!(x:int).
    ((int_abs:int->int) (x:int) = (x:int)) =
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_REFL);
|miz});;
let INT_ABS_SGN = (Miz3_inline.theorem "@binding:int.ml:344:4:INT_ABS_SGN:0" {miz|!(x:int).
    (int_abs:int->int) ((int_sgn:int->int) (x:int)) =
    (int_sgn:int->int) ((int_abs:int->int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_SGN);
|miz});;
let INT_ABS_SIGN = (Miz3_inline.theorem "@binding:int.ml:345:4:INT_ABS_SIGN:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool)
    ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int)))
    (y:int)
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_SIGN);
|miz});;
let INT_ABS_SIGN2 = (Miz3_inline.theorem "@binding:int.ml:346:4:INT_ABS_SIGN2:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool)
    ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int)))
    ((int_neg:int->int) (y:int))
    ==> (int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_SIGN2);
|miz});;
let INT_ABS_STILLNZ = (Miz3_inline.theorem "@binding:int.ml:347:4:INT_ABS_STILLNZ:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool)
    ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int)))
    ((int_abs:int->int) (y:int))
    ==> ~((x:int) = (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_STILLNZ);
|miz});;
let INT_ABS_SUB = (Miz3_inline.theorem "@binding:int.ml:348:4:INT_ABS_SUB:0" {miz|!(x:int) (y:int).
    (int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int)) =
    (int_abs:int->int) ((int_sub:int->int->int) (y:int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_SUB);
|miz});;
let INT_ABS_SUB_ABS = (Miz3_inline.theorem "@binding:int.ml:349:4:INT_ABS_SUB_ABS:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool)
    ((int_abs:int->int)
    ((int_sub:int->int->int) ((int_abs:int->int) (x:int))
    ((int_abs:int->int) (y:int))))
    ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_SUB_ABS);
|miz});;
let INT_ABS_TRIANGLE = (Miz3_inline.theorem "@binding:int.ml:350:4:INT_ABS_TRIANGLE:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool)
    ((int_abs:int->int) ((int_add:int->int->int) (x:int) (y:int)))
    ((int_add:int->int->int) ((int_abs:int->int) (x:int))
    ((int_abs:int->int) (y:int))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_TRIANGLE);
|miz});;
let INT_ABS_ZERO = (Miz3_inline.theorem "@binding:int.ml:351:4:INT_ABS_ZERO:0" {miz|!(x:int).
    ((int_abs:int->int) (x:int) = (int_of_num:num->int)0) =
    (x:int) =
    (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_ZERO);
|miz});;
let INT_ADD2_SUB2 = (Miz3_inline.theorem "@binding:int.ml:352:4:INT_ADD2_SUB2:0" {miz|!(a:int) (b:int) (c:int) (d:int).
    (int_sub:int->int->int) ((int_add:int->int->int) (a:int) (b:int))
    ((int_add:int->int->int) (c:int) (d:int)) =
    (int_add:int->int->int) ((int_sub:int->int->int) (a:int) (c:int))
    ((int_sub:int->int->int) (b:int) (d:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD2_SUB2);
|miz});;
let INT_ADD_AC = (Miz3_inline.theorem "@binding:int.ml:353:4:INT_ADD_AC:0" {miz|parameter n m p be int;
(int_add:int->int->int) (m:int) (n:int) =
(int_add:int->int->int) (n:int) (m:int) /\
(int_add:int->int->int) ((int_add:int->int->int) (m:int) (n:int))
(p:int) =
(int_add:int->int->int) (m:int)
((int_add:int->int->int) (n:int) (p:int)) /\
(int_add:int->int->int) (m:int)
((int_add:int->int->int) (n:int) (p:int)) =
(int_add:int->int->int) (n:int)
((int_add:int->int->int) (m:int) (p:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_AC);
|miz});;
let INT_ADD_ASSOC = (Miz3_inline.theorem "@binding:int.ml:354:4:INT_ADD_ASSOC:0" {miz|!(x:int) (y:int) (z:int).
    (int_add:int->int->int) (x:int)
    ((int_add:int->int->int) (y:int) (z:int)) =
    (int_add:int->int->int) ((int_add:int->int->int) (x:int) (y:int))
    (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_ASSOC);
|miz});;
let INT_ADD_LDISTRIB = (Miz3_inline.theorem "@binding:int.ml:355:4:INT_ADD_LDISTRIB:0" {miz|!(x:int) (y:int) (z:int).
    (int_mul:int->int->int) (x:int)
    ((int_add:int->int->int) (y:int) (z:int)) =
    (int_add:int->int->int) ((int_mul:int->int->int) (x:int) (y:int))
    ((int_mul:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_LDISTRIB);
|miz});;
let INT_ADD_LID = (Miz3_inline.theorem "@binding:int.ml:356:4:INT_ADD_LID:0" {miz|!(x:int).
    (int_add:int->int->int) ((int_of_num:num->int)0) (x:int) = (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_LID);
|miz});;
let INT_ADD_LINV = (Miz3_inline.theorem "@binding:int.ml:357:4:INT_ADD_LINV:0" {miz|!(x:int).
    (int_add:int->int->int) ((int_neg:int->int) (x:int)) (x:int) =
    (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_LINV);
|miz});;
let INT_ADD_RDISTRIB = (Miz3_inline.theorem "@binding:int.ml:358:4:INT_ADD_RDISTRIB:0" {miz|!(x:int) (y:int) (z:int).
    (int_mul:int->int->int) ((int_add:int->int->int) (x:int) (y:int))
    (z:int) =
    (int_add:int->int->int) ((int_mul:int->int->int) (x:int) (z:int))
    ((int_mul:int->int->int) (y:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_RDISTRIB);
|miz});;
let INT_ADD_RID = (Miz3_inline.theorem "@binding:int.ml:359:4:INT_ADD_RID:0" {miz|!(x:int).
    (int_add:int->int->int) (x:int) ((int_of_num:num->int)0) = (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_RID);
|miz});;
let INT_ADD_RINV = (Miz3_inline.theorem "@binding:int.ml:360:4:INT_ADD_RINV:0" {miz|!(x:int).
    (int_add:int->int->int) (x:int) ((int_neg:int->int) (x:int)) =
    (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_RINV);
|miz});;
let INT_ADD_SUB = (Miz3_inline.theorem "@binding:int.ml:361:4:INT_ADD_SUB:0" {miz|!(x:int) (y:int).
    (int_sub:int->int->int) ((int_add:int->int->int) (x:int) (y:int))
    (x:int) =
    (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_SUB);
|miz});;
let INT_ADD_SUB2 = (Miz3_inline.theorem "@binding:int.ml:362:4:INT_ADD_SUB2:0" {miz|!(x:int) (y:int).
    (int_sub:int->int->int) (x:int)
    ((int_add:int->int->int) (x:int) (y:int)) =
    (int_neg:int->int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_SUB2);
|miz});;
let INT_ADD_SYM = (Miz3_inline.theorem "@binding:int.ml:363:4:INT_ADD_SYM:0" {miz|!(x:int) (y:int).
    (int_add:int->int->int) (x:int) (y:int) =
    (int_add:int->int->int) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_SYM);
|miz});;
let INT_BOUNDS_LE = (Miz3_inline.theorem "@binding:int.ml:364:4:INT_BOUNDS_LE:0" {miz|!(x:int) (k:int).
    ((int_le:int->int->bool) ((int_neg:int->int) (k:int)) (x:int) /\
     (int_le:int->int->bool) (x:int) (k:int)) =
    (int_le:int->int->bool) ((int_abs:int->int) (x:int)) (k:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_BOUNDS_LE);
|miz});;
let INT_BOUNDS_LT = (Miz3_inline.theorem "@binding:int.ml:365:4:INT_BOUNDS_LT:0" {miz|!(x:int) (k:int).
    ((int_lt:int->int->bool) ((int_neg:int->int) (k:int)) (x:int) /\
     (int_lt:int->int->bool) (x:int) (k:int)) =
    (int_lt:int->int->bool) ((int_abs:int->int) (x:int)) (k:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_BOUNDS_LT);
|miz});;
let INT_DIFFSQ = (Miz3_inline.theorem "@binding:int.ml:366:4:INT_DIFFSQ:0" {miz|!(x:int) (y:int).
    (int_mul:int->int->int) ((int_add:int->int->int) (x:int) (y:int))
    ((int_sub:int->int->int) (x:int) (y:int)) =
    (int_sub:int->int->int) ((int_mul:int->int->int) (x:int) (x:int))
    ((int_mul:int->int->int) (y:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_DIFFSQ);
|miz});;
let INT_ENTIRE = (Miz3_inline.theorem "@binding:int.ml:367:4:INT_ENTIRE:0" {miz|!(x:int) (y:int).
    ((int_mul:int->int->int) (x:int) (y:int) = (int_of_num:num->int)0) =
    ((x:int) = (int_of_num:num->int)0 \/
     (y:int) = (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ENTIRE);
|miz});;
let INT_EQ_ADD_LCANCEL = (Miz3_inline.theorem "@binding:int.ml:368:4:INT_EQ_ADD_LCANCEL:0" {miz|!(x:int) (y:int) (z:int).
    ((int_add:int->int->int) (x:int) (y:int) =
     (int_add:int->int->int) (x:int) (z:int)) =
    (y:int) =
    (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_ADD_LCANCEL);
|miz});;
let INT_EQ_ADD_LCANCEL_0 = (Miz3_inline.theorem "@binding:int.ml:369:4:INT_EQ_ADD_LCANCEL_0:0" {miz|!(x:int) (y:int).
    ((int_add:int->int->int) (x:int) (y:int) = (x:int)) =
    (y:int) =
    (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_ADD_LCANCEL_0);
|miz});;
let INT_EQ_ADD_RCANCEL = (Miz3_inline.theorem "@binding:int.ml:370:4:INT_EQ_ADD_RCANCEL:0" {miz|!(x:int) (y:int) (z:int).
    ((int_add:int->int->int) (x:int) (z:int) =
     (int_add:int->int->int) (y:int) (z:int)) =
    (x:int) =
    (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_ADD_RCANCEL);
|miz});;
let INT_EQ_ADD_RCANCEL_0 = (Miz3_inline.theorem "@binding:int.ml:371:4:INT_EQ_ADD_RCANCEL_0:0" {miz|!(x:int) (y:int).
    ((int_add:int->int->int) (x:int) (y:int) = (y:int)) =
    (x:int) =
    (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_ADD_RCANCEL_0);
|miz});;
let INT_EQ_IMP_LE = (Miz3_inline.theorem "@binding:int.ml:372:4:INT_EQ_IMP_LE:0" {miz|!(x:int) (y:int).
    (x:int) = (y:int) ==> (int_le:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_IMP_LE);
|miz});;
let INT_EQ_LCANCEL_IMP = (Miz3_inline.theorem "@binding:int.ml:373:4:INT_EQ_LCANCEL_IMP:0" {miz|!(x:int) (y:int) (z:int).
    ~((z:int) = (int_of_num:num->int)0) /\
    (int_mul:int->int->int) (z:int) (x:int) =
    (int_mul:int->int->int) (z:int) (y:int)
    ==> (x:int) = (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_LCANCEL_IMP);
|miz});;
let INT_EQ_MUL_LCANCEL = (Miz3_inline.theorem "@binding:int.ml:374:4:INT_EQ_MUL_LCANCEL:0" {miz|!(x:int) (y:int) (z:int).
    ((int_mul:int->int->int) (x:int) (y:int) =
     (int_mul:int->int->int) (x:int) (z:int)) =
    ((x:int) = (int_of_num:num->int)0 \/ (y:int) = (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_MUL_LCANCEL);
|miz});;
let INT_EQ_MUL_RCANCEL = (Miz3_inline.theorem "@binding:int.ml:375:4:INT_EQ_MUL_RCANCEL:0" {miz|!(x:int) (y:int) (z:int).
    ((int_mul:int->int->int) (x:int) (z:int) =
     (int_mul:int->int->int) (y:int) (z:int)) =
    ((x:int) = (y:int) \/ (z:int) = (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_MUL_RCANCEL);
|miz});;
let INT_EQ_NEG2 = (Miz3_inline.theorem "@binding:int.ml:376:4:INT_EQ_NEG2:0" {miz|!(x:int) (y:int).
    ((int_neg:int->int) (x:int) = (int_neg:int->int) (y:int)) =
    (x:int) =
    (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_NEG2);
|miz});;
let INT_EQ_RCANCEL_IMP = (Miz3_inline.theorem "@binding:int.ml:377:4:INT_EQ_RCANCEL_IMP:0" {miz|!(x:int) (y:int) (z:int).
    ~((z:int) = (int_of_num:num->int)0) /\
    (int_mul:int->int->int) (x:int) (z:int) =
    (int_mul:int->int->int) (y:int) (z:int)
    ==> (x:int) = (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_RCANCEL_IMP);
|miz});;
let INT_EQ_SGN_ABS = (Miz3_inline.theorem "@binding:int.ml:378:4:INT_EQ_SGN_ABS:0" {miz|!(x:int) (y:int).
    ((x:int) = (y:int)) =
    ((int_sgn:int->int) (x:int) = (int_sgn:int->int) (y:int) /\
     (int_abs:int->int) (x:int) = (int_abs:int->int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_SGN_ABS);
|miz});;
let INT_EQ_SQUARE_ABS = (Miz3_inline.theorem "@binding:int.ml:379:4:INT_EQ_SQUARE_ABS:0" {miz|!(x:int) (y:int).
    ((int_abs:int->int) (x:int) = (int_abs:int->int) (y:int)) =
    (int_pow:int->num->int) (x:int) 2 =
    (int_pow:int->num->int) (y:int) 2 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_SQUARE_ABS);
|miz});;
let INT_EQ_SUB_LADD = (Miz3_inline.theorem "@binding:int.ml:380:4:INT_EQ_SUB_LADD:0" {miz|!(x:int) (y:int) (z:int).
    ((x:int) = (int_sub:int->int->int) (y:int) (z:int)) =
    (int_add:int->int->int) (x:int) (z:int) =
    (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_SUB_LADD);
|miz});;
let INT_EQ_SUB_RADD = (Miz3_inline.theorem "@binding:int.ml:381:4:INT_EQ_SUB_RADD:0" {miz|!(x:int) (y:int) (z:int).
    ((int_sub:int->int->int) (x:int) (y:int) = (z:int)) =
    (x:int) =
    (int_add:int->int->int) (z:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_SUB_RADD);
|miz});;
let INT_EVENPOW_ABS = (Miz3_inline.theorem "@binding:int.ml:382:4:INT_EVENPOW_ABS:0" {miz|!(x:int) (n:num).
    (EVEN:num->bool) (n:num)
    ==> (int_pow:int->num->int) ((int_abs:int->int) (x:int)) (n:num) =
        (int_pow:int->num->int) (x:int) (n:num) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EVENPOW_ABS);
|miz});;
let INT_LET_ADD = (Miz3_inline.theorem "@binding:int.ml:383:4:INT_LET_ADD:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (y:int)
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_add:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LET_ADD);
|miz});;
let INT_LET_ADD2 = (Miz3_inline.theorem "@binding:int.ml:384:4:INT_LET_ADD2:0" {miz|!(w:int) (x:int) (y:int) (z:int).
    (int_le:int->int->bool) (w:int) (x:int) /\
    (int_lt:int->int->bool) (y:int) (z:int)
    ==> (int_lt:int->int->bool)
        ((int_add:int->int->int) (w:int) (y:int))
        ((int_add:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LET_ADD2);
|miz});;
let INT_LET_ANTISYM = (Miz3_inline.theorem "@binding:int.ml:385:4:INT_LET_ANTISYM:0" {miz|!(x:int) (y:int).
    ~((int_le:int->int->bool) (x:int) (y:int) /\
      (int_lt:int->int->bool) (y:int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LET_ANTISYM);
|miz});;
let INT_LET_TOTAL = (Miz3_inline.theorem "@binding:int.ml:386:4:INT_LET_TOTAL:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) (x:int) (y:int) \/
    (int_lt:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LET_TOTAL);
|miz});;
let INT_LET_TRANS = (Miz3_inline.theorem "@binding:int.ml:387:4:INT_LET_TRANS:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) (x:int) (y:int) /\
    (int_lt:int->int->bool) (y:int) (z:int)
    ==> (int_lt:int->int->bool) (x:int) (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LET_TRANS);
|miz});;
let INT_LE_01 = (Miz3_inline.theorem "@binding:int.ml:388:4:INT_LE_01:0" {miz|(int_le:int->int->bool) ((int_of_num:num->int)0)
((int_of_num:num->int)1) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_01);
|miz});;
let INT_LE_ADD = (Miz3_inline.theorem "@binding:int.ml:389:4:INT_LE_ADD:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int)
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_add:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_ADD);
|miz});;
let INT_LE_ADD2 = (Miz3_inline.theorem "@binding:int.ml:390:4:INT_LE_ADD2:0" {miz|!(w:int) (x:int) (y:int) (z:int).
    (int_le:int->int->bool) (w:int) (x:int) /\
    (int_le:int->int->bool) (y:int) (z:int)
    ==> (int_le:int->int->bool)
        ((int_add:int->int->int) (w:int) (y:int))
        ((int_add:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_ADD2);
|miz});;
let INT_LE_ADDL = (Miz3_inline.theorem "@binding:int.ml:391:4:INT_LE_ADDL:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) (y:int)
    ((int_add:int->int->int) (x:int) (y:int)) =
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_ADDL);
|miz});;
let INT_LE_ADDR = (Miz3_inline.theorem "@binding:int.ml:392:4:INT_LE_ADDR:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) (x:int)
    ((int_add:int->int->int) (x:int) (y:int)) =
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_ADDR);
|miz});;
let INT_LE_ANTISYM = (Miz3_inline.theorem "@binding:int.ml:393:4:INT_LE_ANTISYM:0" {miz|!(x:int) (y:int).
    ((int_le:int->int->bool) (x:int) (y:int) /\
     (int_le:int->int->bool) (y:int) (x:int)) =
    (x:int) =
    (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_ANTISYM);
|miz});;
let INT_LE_DOUBLE = (Miz3_inline.theorem "@binding:int.ml:394:4:INT_LE_DOUBLE:0" {miz|!(x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_add:int->int->int) (x:int) (x:int)) =
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_DOUBLE);
|miz});;
let INT_LE_LADD = (Miz3_inline.theorem "@binding:int.ml:395:4:INT_LE_LADD:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) ((int_add:int->int->int) (x:int) (y:int))
    ((int_add:int->int->int) (x:int) (z:int)) =
    (int_le:int->int->bool) (y:int) (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_LADD);
|miz});;
let INT_LE_LADD_IMP = (Miz3_inline.theorem "@binding:int.ml:396:4:INT_LE_LADD_IMP:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) (y:int) (z:int)
    ==> (int_le:int->int->bool)
        ((int_add:int->int->int) (x:int) (y:int))
        ((int_add:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_LADD_IMP);
|miz});;
let INT_LE_LCANCEL_IMP = (Miz3_inline.theorem "@binding:int.ml:397:4:INT_LE_LCANCEL_IMP:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_le:int->int->bool) ((int_mul:int->int->int) (x:int) (y:int))
    ((int_mul:int->int->int) (x:int) (z:int))
    ==> (int_le:int->int->bool) (y:int) (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_LCANCEL_IMP);
|miz});;
let INT_LE_LMUL = (Miz3_inline.theorem "@binding:int.ml:398:4:INT_LE_LMUL:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_le:int->int->bool) (y:int) (z:int)
    ==> (int_le:int->int->bool)
        ((int_mul:int->int->int) (x:int) (y:int))
        ((int_mul:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_LMUL);
|miz});;
let INT_LE_LMUL_EQ = (Miz3_inline.theorem "@binding:int.ml:399:4:INT_LE_LMUL_EQ:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (z:int)
    ==> (int_le:int->int->bool)
        ((int_mul:int->int->int) (z:int) (x:int))
        ((int_mul:int->int->int) (z:int) (y:int)) =
        (int_le:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_LMUL_EQ);
|miz});;
let INT_LE_LNEG = (Miz3_inline.theorem "@binding:int.ml:400:4:INT_LE_LNEG:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_neg:int->int) (x:int)) (y:int) =
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_add:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_LNEG);
|miz});;
let INT_LE_LT = (Miz3_inline.theorem "@binding:int.ml:401:4:INT_LE_LT:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) (x:int) (y:int) =
    ((int_lt:int->int->bool) (x:int) (y:int) \/ (x:int) = (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_LT);
|miz});;
let INT_LE_MAX = (Miz3_inline.theorem "@binding:int.ml:402:4:INT_LE_MAX:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) (z:int)
    ((int_max:int->int->int) (x:int) (y:int)) =
    ((int_le:int->int->bool) (z:int) (x:int) \/
     (int_le:int->int->bool) (z:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_MAX);
|miz});;
let INT_LE_MIN = (Miz3_inline.theorem "@binding:int.ml:403:4:INT_LE_MIN:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) (z:int)
    ((int_min:int->int->int) (x:int) (y:int)) =
    ((int_le:int->int->bool) (z:int) (x:int) /\
     (int_le:int->int->bool) (z:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_MIN);
|miz});;
let INT_LE_MUL = (Miz3_inline.theorem "@binding:int.ml:404:4:INT_LE_MUL:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int)
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_mul:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_MUL);
|miz});;
let INT_LE_MUL2 = (Miz3_inline.theorem "@binding:int.ml:405:4:INT_LE_MUL2:0" {miz|!(w:int) (x:int) (y:int) (z:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (w:int) /\
    (int_le:int->int->bool) (w:int) (x:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
    (int_le:int->int->bool) (y:int) (z:int)
    ==> (int_le:int->int->bool)
        ((int_mul:int->int->int) (w:int) (y:int))
        ((int_mul:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_MUL2);
|miz});;
let INT_LE_MUL_EQ = (Miz3_inline.theorem "@binding:int.ml:406:4:INT_LE_MUL_EQ:0" {miz|(!(x:int) (y:int).
     (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int)
     ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
         ((int_mul:int->int->int) (x:int) (y:int)) =
         (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int)) /\
(!(x:int) (y:int).
     (int_lt:int->int->bool) ((int_of_num:num->int)0) (y:int)
     ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
         ((int_mul:int->int->int) (x:int) (y:int)) =
         (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_MUL_EQ);
|miz});;
let INT_LE_NEG2 = (Miz3_inline.theorem "@binding:int.ml:407:4:INT_LE_NEG2:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_neg:int->int) (x:int))
    ((int_neg:int->int) (y:int)) =
    (int_le:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_NEG2);
|miz});;
let INT_LE_NEGL = (Miz3_inline.theorem "@binding:int.ml:408:4:INT_LE_NEGL:0" {miz|!(x:int).
    (int_le:int->int->bool) ((int_neg:int->int) (x:int)) (x:int) =
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_NEGL);
|miz});;
let INT_LE_NEGR = (Miz3_inline.theorem "@binding:int.ml:409:4:INT_LE_NEGR:0" {miz|!(x:int).
    (int_le:int->int->bool) (x:int) ((int_neg:int->int) (x:int)) =
    (int_le:int->int->bool) (x:int) ((int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_NEGR);
|miz});;
let INT_LE_NEGTOTAL = (Miz3_inline.theorem "@binding:int.ml:410:4:INT_LE_NEGTOTAL:0" {miz|!(x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) \/
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_neg:int->int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_NEGTOTAL);
|miz});;
let INT_LE_POW2 = (Miz3_inline.theorem "@binding:int.ml:411:4:INT_LE_POW2:0" {miz|!(n:num).
    (int_le:int->int->bool) ((int_of_num:num->int)1)
    ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_POW2);
|miz});;
let INT_LE_POW_2 = (Miz3_inline.theorem "@binding:int.ml:412:4:INT_LE_POW_2:0" {miz|!(x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_pow:int->num->int) (x:int) 2) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_POW_2);
|miz});;
let INT_LE_RADD = (Miz3_inline.theorem "@binding:int.ml:413:4:INT_LE_RADD:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) ((int_add:int->int->int) (x:int) (z:int))
    ((int_add:int->int->int) (y:int) (z:int)) =
    (int_le:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_RADD);
|miz});;
let INT_LE_RCANCEL_IMP = (Miz3_inline.theorem "@binding:int.ml:414:4:INT_LE_RCANCEL_IMP:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (z:int) /\
    (int_le:int->int->bool) ((int_mul:int->int->int) (x:int) (z:int))
    ((int_mul:int->int->int) (y:int) (z:int))
    ==> (int_le:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_RCANCEL_IMP);
|miz});;
let INT_LE_REFL = (Miz3_inline.theorem "@binding:int.ml:415:4:INT_LE_REFL:0" {miz|!(x:int). (int_le:int->int->bool) (x:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_REFL);
|miz});;
let INT_LE_RMUL = (Miz3_inline.theorem "@binding:int.ml:416:4:INT_LE_RMUL:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) (x:int) (y:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (z:int)
    ==> (int_le:int->int->bool)
        ((int_mul:int->int->int) (x:int) (z:int))
        ((int_mul:int->int->int) (y:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_RMUL);
|miz});;
let INT_LE_RMUL_EQ = (Miz3_inline.theorem "@binding:int.ml:417:4:INT_LE_RMUL_EQ:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (z:int)
    ==> (int_le:int->int->bool)
        ((int_mul:int->int->int) (x:int) (z:int))
        ((int_mul:int->int->int) (y:int) (z:int)) =
        (int_le:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_RMUL_EQ);
|miz});;
let INT_LE_RNEG = (Miz3_inline.theorem "@binding:int.ml:418:4:INT_LE_RNEG:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) (x:int) ((int_neg:int->int) (y:int)) =
    (int_le:int->int->bool) ((int_add:int->int->int) (x:int) (y:int))
    ((int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_RNEG);
|miz});;
let INT_LE_SQUARE = (Miz3_inline.theorem "@binding:int.ml:419:4:INT_LE_SQUARE:0" {miz|!(x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_mul:int->int->int) (x:int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_SQUARE);
|miz});;
let INT_LE_SQUARE_ABS = (Miz3_inline.theorem "@binding:int.ml:420:4:INT_LE_SQUARE_ABS:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_abs:int->int) (x:int))
    ((int_abs:int->int) (y:int)) =
    (int_le:int->int->bool) ((int_pow:int->num->int) (x:int) 2)
    ((int_pow:int->num->int) (y:int) 2) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_SQUARE_ABS);
|miz});;
let INT_LE_SUB_LADD = (Miz3_inline.theorem "@binding:int.ml:421:4:INT_LE_SUB_LADD:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) (x:int)
    ((int_sub:int->int->int) (y:int) (z:int)) =
    (int_le:int->int->bool) ((int_add:int->int->int) (x:int) (z:int))
    (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_SUB_LADD);
|miz});;
let INT_LE_SUB_RADD = (Miz3_inline.theorem "@binding:int.ml:422:4:INT_LE_SUB_RADD:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) ((int_sub:int->int->int) (x:int) (y:int))
    (z:int) =
    (int_le:int->int->bool) (x:int)
    ((int_add:int->int->int) (z:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_SUB_RADD);
|miz});;
let INT_LE_TOTAL = (Miz3_inline.theorem "@binding:int.ml:423:4:INT_LE_TOTAL:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) (x:int) (y:int) \/
    (int_le:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_TOTAL);
|miz});;
let INT_LE_TRANS = (Miz3_inline.theorem "@binding:int.ml:424:4:INT_LE_TRANS:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) (x:int) (y:int) /\
    (int_le:int->int->bool) (y:int) (z:int)
    ==> (int_le:int->int->bool) (x:int) (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_TRANS);
|miz});;
let INT_LNEG_UNIQ = (Miz3_inline.theorem "@binding:int.ml:425:4:INT_LNEG_UNIQ:0" {miz|!(x:int) (y:int).
    ((int_add:int->int->int) (x:int) (y:int) = (int_of_num:num->int)0) =
    (x:int) =
    (int_neg:int->int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LNEG_UNIQ);
|miz});;
let INT_LTE_ADD = (Miz3_inline.theorem "@binding:int.ml:426:4:INT_LTE_ADD:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int)
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_add:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LTE_ADD);
|miz});;
let INT_LTE_ADD2 = (Miz3_inline.theorem "@binding:int.ml:427:4:INT_LTE_ADD2:0" {miz|!(w:int) (x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (w:int) (x:int) /\
    (int_le:int->int->bool) (y:int) (z:int)
    ==> (int_lt:int->int->bool)
        ((int_add:int->int->int) (w:int) (y:int))
        ((int_add:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LTE_ADD2);
|miz});;
let INT_LTE_ANTISYM = (Miz3_inline.theorem "@binding:int.ml:428:4:INT_LTE_ANTISYM:0" {miz|!(x:int) (y:int).
    ~((int_lt:int->int->bool) (x:int) (y:int) /\
      (int_le:int->int->bool) (y:int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LTE_ANTISYM);
|miz});;
let INT_LTE_TOTAL = (Miz3_inline.theorem "@binding:int.ml:429:4:INT_LTE_TOTAL:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) (x:int) (y:int) \/
    (int_le:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LTE_TOTAL);
|miz});;
let INT_LTE_TRANS = (Miz3_inline.theorem "@binding:int.ml:430:4:INT_LTE_TRANS:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (x:int) (y:int) /\
    (int_le:int->int->bool) (y:int) (z:int)
    ==> (int_lt:int->int->bool) (x:int) (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LTE_TRANS);
|miz});;
let INT_LT_01 = (Miz3_inline.theorem "@binding:int.ml:431:4:INT_LT_01:0" {miz|(int_lt:int->int->bool) ((int_of_num:num->int)0)
((int_of_num:num->int)1) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_01);
|miz});;
let INT_LT_ADD = (Miz3_inline.theorem "@binding:int.ml:432:4:INT_LT_ADD:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (y:int)
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_add:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_ADD);
|miz});;
let INT_LT_ADD1 = (Miz3_inline.theorem "@binding:int.ml:433:4:INT_LT_ADD1:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) (x:int) (y:int)
    ==> (int_lt:int->int->bool) (x:int)
        ((int_add:int->int->int) (y:int) ((int_of_num:num->int)1)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_ADD1);
|miz});;
let INT_LT_ADD2 = (Miz3_inline.theorem "@binding:int.ml:434:4:INT_LT_ADD2:0" {miz|!(w:int) (x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (w:int) (x:int) /\
    (int_lt:int->int->bool) (y:int) (z:int)
    ==> (int_lt:int->int->bool)
        ((int_add:int->int->int) (w:int) (y:int))
        ((int_add:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_ADD2);
|miz});;
let INT_LT_ADDL = (Miz3_inline.theorem "@binding:int.ml:435:4:INT_LT_ADDL:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) (y:int)
    ((int_add:int->int->int) (x:int) (y:int)) =
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_ADDL);
|miz});;
let INT_LT_ADDNEG = (Miz3_inline.theorem "@binding:int.ml:436:4:INT_LT_ADDNEG:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (y:int)
    ((int_add:int->int->int) (x:int) ((int_neg:int->int) (z:int))) =
    (int_lt:int->int->bool) ((int_add:int->int->int) (y:int) (z:int))
    (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_ADDNEG);
|miz});;
let INT_LT_ADDNEG2 = (Miz3_inline.theorem "@binding:int.ml:437:4:INT_LT_ADDNEG2:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool)
    ((int_add:int->int->int) (x:int) ((int_neg:int->int) (y:int)))
    (z:int) =
    (int_lt:int->int->bool) (x:int)
    ((int_add:int->int->int) (z:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_ADDNEG2);
|miz});;
let INT_LT_ADDR = (Miz3_inline.theorem "@binding:int.ml:438:4:INT_LT_ADDR:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) (x:int)
    ((int_add:int->int->int) (x:int) (y:int)) =
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_ADDR);
|miz});;
let INT_LT_ADD_SUB = (Miz3_inline.theorem "@binding:int.ml:439:4:INT_LT_ADD_SUB:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_add:int->int->int) (x:int) (y:int))
    (z:int) =
    (int_lt:int->int->bool) (x:int)
    ((int_sub:int->int->int) (z:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_ADD_SUB);
|miz});;
let INT_LT_ANTISYM = (Miz3_inline.theorem "@binding:int.ml:440:4:INT_LT_ANTISYM:0" {miz|!(x:int) (y:int).
    ~((int_lt:int->int->bool) (x:int) (y:int) /\
      (int_lt:int->int->bool) (y:int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_ANTISYM);
|miz});;
let INT_LT_GT = (Miz3_inline.theorem "@binding:int.ml:441:4:INT_LT_GT:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) (x:int) (y:int)
    ==> ~(int_lt:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_GT);
|miz});;
let INT_LT_IMP_LE = (Miz3_inline.theorem "@binding:int.ml:442:4:INT_LT_IMP_LE:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) (x:int) (y:int)
    ==> (int_le:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_IMP_LE);
|miz});;
let INT_LT_IMP_NE = (Miz3_inline.theorem "@binding:int.ml:443:4:INT_LT_IMP_NE:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) (x:int) (y:int) ==> ~((x:int) = (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_IMP_NE);
|miz});;
let INT_LT_LADD = (Miz3_inline.theorem "@binding:int.ml:444:4:INT_LT_LADD:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_add:int->int->int) (x:int) (y:int))
    ((int_add:int->int->int) (x:int) (z:int)) =
    (int_lt:int->int->bool) (y:int) (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_LADD);
|miz});;
let INT_LT_LADD_IMP = (Miz3_inline.theorem "@binding:int.ml:445:4:INT_LT_LADD_IMP:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (y:int) (z:int)
    ==> (int_lt:int->int->bool)
        ((int_add:int->int->int) (x:int) (y:int))
        ((int_add:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_LADD_IMP);
|miz});;
let INT_LT_LCANCEL_IMP = (Miz3_inline.theorem "@binding:int.ml:446:4:INT_LT_LCANCEL_IMP:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_lt:int->int->bool) ((int_mul:int->int->int) (x:int) (y:int))
    ((int_mul:int->int->int) (x:int) (z:int))
    ==> (int_lt:int->int->bool) (y:int) (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_LCANCEL_IMP);
|miz});;
let INT_LT_LE = (Miz3_inline.theorem "@binding:int.ml:447:4:INT_LT_LE:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) (x:int) (y:int) =
    ((int_le:int->int->bool) (x:int) (y:int) /\ ~((x:int) = (y:int))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_LE);
|miz});;
let INT_LT_LMUL = (Miz3_inline.theorem "@binding:int.ml:448:4:INT_LT_LMUL:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_lt:int->int->bool) (y:int) (z:int)
    ==> (int_lt:int->int->bool)
        ((int_mul:int->int->int) (x:int) (y:int))
        ((int_mul:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_LMUL);
|miz});;
let INT_LT_LMUL_EQ = (Miz3_inline.theorem "@binding:int.ml:449:4:INT_LT_LMUL_EQ:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (z:int)
    ==> (int_lt:int->int->bool)
        ((int_mul:int->int->int) (z:int) (x:int))
        ((int_mul:int->int->int) (z:int) (y:int)) =
        (int_lt:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_LMUL_EQ);
|miz});;
let INT_LT_LNEG = (Miz3_inline.theorem "@binding:int.ml:450:4:INT_LT_LNEG:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) ((int_neg:int->int) (x:int)) (y:int) =
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_add:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_LNEG);
|miz});;
let INT_LT_MAX = (Miz3_inline.theorem "@binding:int.ml:451:4:INT_LT_MAX:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (z:int)
    ((int_max:int->int->int) (x:int) (y:int)) =
    ((int_lt:int->int->bool) (z:int) (x:int) \/
     (int_lt:int->int->bool) (z:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_MAX);
|miz});;
let INT_LT_MIN = (Miz3_inline.theorem "@binding:int.ml:452:4:INT_LT_MIN:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (z:int)
    ((int_min:int->int->int) (x:int) (y:int)) =
    ((int_lt:int->int->bool) (z:int) (x:int) /\
     (int_lt:int->int->bool) (z:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_MIN);
|miz});;
let INT_LT_MUL = (Miz3_inline.theorem "@binding:int.ml:453:4:INT_LT_MUL:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (y:int)
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_mul:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_MUL);
|miz});;
let INT_LT_MUL2 = (Miz3_inline.theorem "@binding:int.ml:454:4:INT_LT_MUL2:0" {miz|!(w:int) (x:int) (y:int) (z:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (w:int) /\
    (int_lt:int->int->bool) (w:int) (x:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
    (int_lt:int->int->bool) (y:int) (z:int)
    ==> (int_lt:int->int->bool)
        ((int_mul:int->int->int) (w:int) (y:int))
        ((int_mul:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_MUL2);
|miz});;
let INT_LT_MUL_EQ = (Miz3_inline.theorem "@binding:int.ml:455:4:INT_LT_MUL_EQ:0" {miz|(!(x:int) (y:int).
     (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int)
     ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
         ((int_mul:int->int->int) (x:int) (y:int)) =
         (int_lt:int->int->bool) ((int_of_num:num->int)0) (y:int)) /\
(!(x:int) (y:int).
     (int_lt:int->int->bool) ((int_of_num:num->int)0) (y:int)
     ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
         ((int_mul:int->int->int) (x:int) (y:int)) =
         (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_MUL_EQ);
|miz});;
let INT_LT_NEG2 = (Miz3_inline.theorem "@binding:int.ml:456:4:INT_LT_NEG2:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) ((int_neg:int->int) (x:int))
    ((int_neg:int->int) (y:int)) =
    (int_lt:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_NEG2);
|miz});;
let INT_LT_NEGTOTAL = (Miz3_inline.theorem "@binding:int.ml:457:4:INT_LT_NEGTOTAL:0" {miz|!(x:int).
    (x:int) = (int_of_num:num->int)0 \/
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) \/
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_neg:int->int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_NEGTOTAL);
|miz});;
let INT_LT_POW2 = (Miz3_inline.theorem "@binding:int.ml:458:4:INT_LT_POW2:0" {miz|!(n:num).
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_POW2);
|miz});;
let INT_LT_POW_2 = (Miz3_inline.theorem "@binding:int.ml:459:4:INT_LT_POW_2:0" {miz|!(x:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_pow:int->num->int) (x:int) 2) =
    ~((x:int) = (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_POW_2);
|miz});;
let INT_LT_RADD = (Miz3_inline.theorem "@binding:int.ml:460:4:INT_LT_RADD:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_add:int->int->int) (x:int) (z:int))
    ((int_add:int->int->int) (y:int) (z:int)) =
    (int_lt:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_RADD);
|miz});;
let INT_LT_RCANCEL_IMP = (Miz3_inline.theorem "@binding:int.ml:461:4:INT_LT_RCANCEL_IMP:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (z:int) /\
    (int_lt:int->int->bool) ((int_mul:int->int->int) (x:int) (z:int))
    ((int_mul:int->int->int) (y:int) (z:int))
    ==> (int_lt:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_RCANCEL_IMP);
|miz});;
let INT_LT_REFL = (Miz3_inline.theorem "@binding:int.ml:462:4:INT_LT_REFL:0" {miz|!(x:int). ~(int_lt:int->int->bool) (x:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_REFL);
|miz});;
let INT_LT_RMUL = (Miz3_inline.theorem "@binding:int.ml:463:4:INT_LT_RMUL:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (x:int) (y:int) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (z:int)
    ==> (int_lt:int->int->bool)
        ((int_mul:int->int->int) (x:int) (z:int))
        ((int_mul:int->int->int) (y:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_RMUL);
|miz});;
let INT_LT_RMUL_EQ = (Miz3_inline.theorem "@binding:int.ml:464:4:INT_LT_RMUL_EQ:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (z:int)
    ==> (int_lt:int->int->bool)
        ((int_mul:int->int->int) (x:int) (z:int))
        ((int_mul:int->int->int) (y:int) (z:int)) =
        (int_lt:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_RMUL_EQ);
|miz});;
let INT_LT_RNEG = (Miz3_inline.theorem "@binding:int.ml:465:4:INT_LT_RNEG:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) (x:int) ((int_neg:int->int) (y:int)) =
    (int_lt:int->int->bool) ((int_add:int->int->int) (x:int) (y:int))
    ((int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_RNEG);
|miz});;
let INT_LT_SQUARE = (Miz3_inline.theorem "@binding:int.ml:466:4:INT_LT_SQUARE:0" {miz|!(x:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_mul:int->int->int) (x:int) (x:int)) =
    ~((x:int) = (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_SQUARE);
|miz});;
let INT_LT_SQUARE_ABS = (Miz3_inline.theorem "@binding:int.ml:467:4:INT_LT_SQUARE_ABS:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) ((int_abs:int->int) (x:int))
    ((int_abs:int->int) (y:int)) =
    (int_lt:int->int->bool) ((int_pow:int->num->int) (x:int) 2)
    ((int_pow:int->num->int) (y:int) 2) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_SQUARE_ABS);
|miz});;
let INT_LT_SUB_LADD = (Miz3_inline.theorem "@binding:int.ml:468:4:INT_LT_SUB_LADD:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (x:int)
    ((int_sub:int->int->int) (y:int) (z:int)) =
    (int_lt:int->int->bool) ((int_add:int->int->int) (x:int) (z:int))
    (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_SUB_LADD);
|miz});;
let INT_LT_SUB_RADD = (Miz3_inline.theorem "@binding:int.ml:469:4:INT_LT_SUB_RADD:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_sub:int->int->int) (x:int) (y:int))
    (z:int) =
    (int_lt:int->int->bool) (x:int)
    ((int_add:int->int->int) (z:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_SUB_RADD);
|miz});;
let INT_LT_TOTAL = (Miz3_inline.theorem "@binding:int.ml:470:4:INT_LT_TOTAL:0" {miz|!(x:int) (y:int).
    (x:int) = (y:int) \/
    (int_lt:int->int->bool) (x:int) (y:int) \/
    (int_lt:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_TOTAL);
|miz});;
let INT_LT_TRANS = (Miz3_inline.theorem "@binding:int.ml:471:4:INT_LT_TRANS:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (x:int) (y:int) /\
    (int_lt:int->int->bool) (y:int) (z:int)
    ==> (int_lt:int->int->bool) (x:int) (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_TRANS);
|miz});;
let INT_MAX_ACI = (Miz3_inline.theorem "@binding:int.ml:472:4:INT_MAX_ACI:0" {miz|parameter z x y be int;
(int_max:int->int->int) (x:int) (y:int) =
(int_max:int->int->int) (y:int) (x:int) /\
(int_max:int->int->int) ((int_max:int->int->int) (x:int) (y:int))
(z:int) =
(int_max:int->int->int) (x:int)
((int_max:int->int->int) (y:int) (z:int)) /\
(int_max:int->int->int) (x:int)
((int_max:int->int->int) (y:int) (z:int)) =
(int_max:int->int->int) (y:int)
((int_max:int->int->int) (x:int) (z:int)) /\
(int_max:int->int->int) (x:int) (x:int) = (x:int) /\
(int_max:int->int->int) (x:int)
((int_max:int->int->int) (x:int) (y:int)) =
(int_max:int->int->int) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MAX_ACI);
|miz});;
let INT_MAX_ASSOC = (Miz3_inline.theorem "@binding:int.ml:473:4:INT_MAX_ASSOC:0" {miz|!(x:int) (y:int) (z:int).
    (int_max:int->int->int) (x:int)
    ((int_max:int->int->int) (y:int) (z:int)) =
    (int_max:int->int->int) ((int_max:int->int->int) (x:int) (y:int))
    (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MAX_ASSOC);
|miz});;
let INT_MAX_LE = (Miz3_inline.theorem "@binding:int.ml:474:4:INT_MAX_LE:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) ((int_max:int->int->int) (x:int) (y:int))
    (z:int) =
    ((int_le:int->int->bool) (x:int) (z:int) /\
     (int_le:int->int->bool) (y:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MAX_LE);
|miz});;
let INT_MAX_LT = (Miz3_inline.theorem "@binding:int.ml:475:4:INT_MAX_LT:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_max:int->int->int) (x:int) (y:int))
    (z:int) =
    ((int_lt:int->int->bool) (x:int) (z:int) /\
     (int_lt:int->int->bool) (y:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MAX_LT);
|miz});;
let INT_MAX_MAX = (Miz3_inline.theorem "@binding:int.ml:476:4:INT_MAX_MAX:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) (x:int)
    ((int_max:int->int->int) (x:int) (y:int)) /\
    (int_le:int->int->bool) (y:int)
    ((int_max:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MAX_MAX);
|miz});;
let INT_MAX_MIN = (Miz3_inline.theorem "@binding:int.ml:477:4:INT_MAX_MIN:0" {miz|!(x:int) (y:int).
    (int_max:int->int->int) (x:int) (y:int) =
    (int_neg:int->int)
    ((int_min:int->int->int) ((int_neg:int->int) (x:int))
    ((int_neg:int->int) (y:int))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MAX_MIN);
|miz});;
let INT_MAX_SYM = (Miz3_inline.theorem "@binding:int.ml:478:4:INT_MAX_SYM:0" {miz|!(x:int) (y:int).
    (int_max:int->int->int) (x:int) (y:int) =
    (int_max:int->int->int) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MAX_SYM);
|miz});;
let INT_MIN_ACI = (Miz3_inline.theorem "@binding:int.ml:479:4:INT_MIN_ACI:0" {miz|parameter z x y be int;
(int_min:int->int->int) (x:int) (y:int) =
(int_min:int->int->int) (y:int) (x:int) /\
(int_min:int->int->int) ((int_min:int->int->int) (x:int) (y:int))
(z:int) =
(int_min:int->int->int) (x:int)
((int_min:int->int->int) (y:int) (z:int)) /\
(int_min:int->int->int) (x:int)
((int_min:int->int->int) (y:int) (z:int)) =
(int_min:int->int->int) (y:int)
((int_min:int->int->int) (x:int) (z:int)) /\
(int_min:int->int->int) (x:int) (x:int) = (x:int) /\
(int_min:int->int->int) (x:int)
((int_min:int->int->int) (x:int) (y:int)) =
(int_min:int->int->int) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MIN_ACI);
|miz});;
let INT_MIN_ASSOC = (Miz3_inline.theorem "@binding:int.ml:480:4:INT_MIN_ASSOC:0" {miz|!(x:int) (y:int) (z:int).
    (int_min:int->int->int) (x:int)
    ((int_min:int->int->int) (y:int) (z:int)) =
    (int_min:int->int->int) ((int_min:int->int->int) (x:int) (y:int))
    (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MIN_ASSOC);
|miz});;
let INT_MIN_LE = (Miz3_inline.theorem "@binding:int.ml:481:4:INT_MIN_LE:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) ((int_min:int->int->int) (x:int) (y:int))
    (z:int) =
    ((int_le:int->int->bool) (x:int) (z:int) \/
     (int_le:int->int->bool) (y:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MIN_LE);
|miz});;
let INT_MIN_LT = (Miz3_inline.theorem "@binding:int.ml:482:4:INT_MIN_LT:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_min:int->int->int) (x:int) (y:int))
    (z:int) =
    ((int_lt:int->int->bool) (x:int) (z:int) \/
     (int_lt:int->int->bool) (y:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MIN_LT);
|miz});;
let INT_MIN_MAX = (Miz3_inline.theorem "@binding:int.ml:483:4:INT_MIN_MAX:0" {miz|!(x:int) (y:int).
    (int_min:int->int->int) (x:int) (y:int) =
    (int_neg:int->int)
    ((int_max:int->int->int) ((int_neg:int->int) (x:int))
    ((int_neg:int->int) (y:int))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MIN_MAX);
|miz});;
let INT_MIN_MIN = (Miz3_inline.theorem "@binding:int.ml:484:4:INT_MIN_MIN:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_min:int->int->int) (x:int) (y:int))
    (x:int) /\
    (int_le:int->int->bool) ((int_min:int->int->int) (x:int) (y:int))
    (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MIN_MIN);
|miz});;
let INT_MIN_SYM = (Miz3_inline.theorem "@binding:int.ml:485:4:INT_MIN_SYM:0" {miz|!(x:int) (y:int).
    (int_min:int->int->int) (x:int) (y:int) =
    (int_min:int->int->int) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MIN_SYM);
|miz});;
let INT_MUL_2 = (Miz3_inline.theorem "@binding:int.ml:486:4:INT_MUL_2:0" {miz|!(x:int).
    (int_mul:int->int->int) ((int_of_num:num->int)2) (x:int) =
    (int_add:int->int->int) (x:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_2);
|miz});;
let INT_MUL_AC = (Miz3_inline.theorem "@binding:int.ml:487:4:INT_MUL_AC:0" {miz|parameter n m p be int;
(int_mul:int->int->int) (m:int) (n:int) =
(int_mul:int->int->int) (n:int) (m:int) /\
(int_mul:int->int->int) ((int_mul:int->int->int) (m:int) (n:int))
(p:int) =
(int_mul:int->int->int) (m:int)
((int_mul:int->int->int) (n:int) (p:int)) /\
(int_mul:int->int->int) (m:int)
((int_mul:int->int->int) (n:int) (p:int)) =
(int_mul:int->int->int) (n:int)
((int_mul:int->int->int) (m:int) (p:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_AC);
|miz});;
let INT_MUL_ASSOC = (Miz3_inline.theorem "@binding:int.ml:488:4:INT_MUL_ASSOC:0" {miz|!(x:int) (y:int) (z:int).
    (int_mul:int->int->int) (x:int)
    ((int_mul:int->int->int) (y:int) (z:int)) =
    (int_mul:int->int->int) ((int_mul:int->int->int) (x:int) (y:int))
    (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_ASSOC);
|miz});;
let INT_MUL_LID = (Miz3_inline.theorem "@binding:int.ml:489:4:INT_MUL_LID:0" {miz|!(x:int).
    (int_mul:int->int->int) ((int_of_num:num->int)1) (x:int) = (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_LID);
|miz});;
let INT_MUL_LNEG = (Miz3_inline.theorem "@binding:int.ml:490:4:INT_MUL_LNEG:0" {miz|!(x:int) (y:int).
    (int_mul:int->int->int) ((int_neg:int->int) (x:int)) (y:int) =
    (int_neg:int->int) ((int_mul:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_LNEG);
|miz});;
let INT_MUL_LZERO = (Miz3_inline.theorem "@binding:int.ml:491:4:INT_MUL_LZERO:0" {miz|!(x:int).
    (int_mul:int->int->int) ((int_of_num:num->int)0) (x:int) =
    (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_LZERO);
|miz});;
let INT_MUL_POS_LE = (Miz3_inline.theorem "@binding:int.ml:492:4:INT_MUL_POS_LE:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_mul:int->int->int) (x:int) (y:int)) =
    ((x:int) = (int_of_num:num->int)0 \/
     (y:int) = (int_of_num:num->int)0 \/
     (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
     (int_lt:int->int->bool) ((int_of_num:num->int)0) (y:int) \/
     (int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0) /\
     (int_lt:int->int->bool) (y:int) ((int_of_num:num->int)0)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_POS_LE);
|miz});;
let INT_MUL_POS_LT = (Miz3_inline.theorem "@binding:int.ml:493:4:INT_MUL_POS_LT:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_mul:int->int->int) (x:int) (y:int)) =
    ((int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
     (int_lt:int->int->bool) ((int_of_num:num->int)0) (y:int) \/
     (int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0) /\
     (int_lt:int->int->bool) (y:int) ((int_of_num:num->int)0)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_POS_LT);
|miz});;
let INT_MUL_RID = (Miz3_inline.theorem "@binding:int.ml:494:4:INT_MUL_RID:0" {miz|!(x:int).
    (int_mul:int->int->int) (x:int) ((int_of_num:num->int)1) = (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_RID);
|miz});;
let INT_MUL_RNEG = (Miz3_inline.theorem "@binding:int.ml:495:4:INT_MUL_RNEG:0" {miz|!(x:int) (y:int).
    (int_mul:int->int->int) (x:int) ((int_neg:int->int) (y:int)) =
    (int_neg:int->int) ((int_mul:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_RNEG);
|miz});;
let INT_MUL_RZERO = (Miz3_inline.theorem "@binding:int.ml:496:4:INT_MUL_RZERO:0" {miz|!(x:int).
    (int_mul:int->int->int) (x:int) ((int_of_num:num->int)0) =
    (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_RZERO);
|miz});;
let INT_MUL_SYM = (Miz3_inline.theorem "@binding:int.ml:497:4:INT_MUL_SYM:0" {miz|!(x:int) (y:int).
    (int_mul:int->int->int) (x:int) (y:int) =
    (int_mul:int->int->int) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_SYM);
|miz});;
let INT_NEG_0 = (Miz3_inline.theorem "@binding:int.ml:498:4:INT_NEG_0:0" {miz|(int_neg:int->int) ((int_of_num:num->int)0) = (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_0);
|miz});;
let INT_NEG_ADD = (Miz3_inline.theorem "@binding:int.ml:499:4:INT_NEG_ADD:0" {miz|!(x:int) (y:int).
    (int_neg:int->int) ((int_add:int->int->int) (x:int) (y:int)) =
    (int_add:int->int->int) ((int_neg:int->int) (x:int))
    ((int_neg:int->int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_ADD);
|miz});;
let INT_NEG_EQ = (Miz3_inline.theorem "@binding:int.ml:500:4:INT_NEG_EQ:0" {miz|!(x:int) (y:int).
    ((int_neg:int->int) (x:int) = (y:int)) =
    (x:int) =
    (int_neg:int->int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_EQ);
|miz});;
let INT_NEG_EQ_0 = (Miz3_inline.theorem "@binding:int.ml:501:4:INT_NEG_EQ_0:0" {miz|!(x:int).
    ((int_neg:int->int) (x:int) = (int_of_num:num->int)0) =
    (x:int) =
    (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_EQ_0);
|miz});;
let INT_NEG_GE0 = (Miz3_inline.theorem "@binding:int.ml:502:4:INT_NEG_GE0:0" {miz|!(x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_neg:int->int) (x:int)) =
    (int_le:int->int->bool) (x:int) ((int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_GE0);
|miz});;
let INT_NEG_GT0 = (Miz3_inline.theorem "@binding:int.ml:503:4:INT_NEG_GT0:0" {miz|!(x:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_neg:int->int) (x:int)) =
    (int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_GT0);
|miz});;
let INT_NEG_LE0 = (Miz3_inline.theorem "@binding:int.ml:504:4:INT_NEG_LE0:0" {miz|!(x:int).
    (int_le:int->int->bool) ((int_neg:int->int) (x:int))
    ((int_of_num:num->int)0) =
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_LE0);
|miz});;
let INT_NEG_LMUL = (Miz3_inline.theorem "@binding:int.ml:505:4:INT_NEG_LMUL:0" {miz|!(x:int) (y:int).
    (int_neg:int->int) ((int_mul:int->int->int) (x:int) (y:int)) =
    (int_mul:int->int->int) ((int_neg:int->int) (x:int)) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_LMUL);
|miz});;
let INT_NEG_LT0 = (Miz3_inline.theorem "@binding:int.ml:506:4:INT_NEG_LT0:0" {miz|!(x:int).
    (int_lt:int->int->bool) ((int_neg:int->int) (x:int))
    ((int_of_num:num->int)0) =
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_LT0);
|miz});;
let INT_NEG_MINUS1 = (Miz3_inline.theorem "@binding:int.ml:507:4:INT_NEG_MINUS1:0" {miz|!(x:int).
    (int_neg:int->int) (x:int) =
    (int_mul:int->int->int)
    ((int_neg:int->int) ((int_of_num:num->int)1))
    (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_MINUS1);
|miz});;
let INT_NEG_MUL2 = (Miz3_inline.theorem "@binding:int.ml:508:4:INT_NEG_MUL2:0" {miz|!(x:int) (y:int).
    (int_mul:int->int->int) ((int_neg:int->int) (x:int))
    ((int_neg:int->int) (y:int)) =
    (int_mul:int->int->int) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_MUL2);
|miz});;
let INT_NEG_NEG = (Miz3_inline.theorem "@binding:int.ml:509:4:INT_NEG_NEG:0" {miz|!(x:int). (int_neg:int->int) ((int_neg:int->int) (x:int)) = (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_NEG);
|miz});;
let INT_NEG_RMUL = (Miz3_inline.theorem "@binding:int.ml:510:4:INT_NEG_RMUL:0" {miz|!(x:int) (y:int).
    (int_neg:int->int) ((int_mul:int->int->int) (x:int) (y:int)) =
    (int_mul:int->int->int) (x:int) ((int_neg:int->int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_RMUL);
|miz});;
let INT_NEG_SUB = (Miz3_inline.theorem "@binding:int.ml:511:4:INT_NEG_SUB:0" {miz|!(x:int) (y:int).
    (int_neg:int->int) ((int_sub:int->int->int) (x:int) (y:int)) =
    (int_sub:int->int->int) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_SUB);
|miz});;
let INT_NOT_EQ = (Miz3_inline.theorem "@binding:int.ml:512:4:INT_NOT_EQ:0" {miz|!(x:int) (y:int).
    ~((x:int) = (y:int)) =
    ((int_lt:int->int->bool) (x:int) (y:int) \/
     (int_lt:int->int->bool) (y:int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NOT_EQ);
|miz});;
let INT_NOT_LE = (Miz3_inline.theorem "@binding:int.ml:513:4:INT_NOT_LE:0" {miz|!(x:int) (y:int).
    ~(int_le:int->int->bool) (x:int) (y:int) =
    (int_lt:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NOT_LE);
|miz});;
let INT_NOT_LT = (Miz3_inline.theorem "@binding:int.ml:514:4:INT_NOT_LT:0" {miz|!(x:int) (y:int).
    ~(int_lt:int->int->bool) (x:int) (y:int) =
    (int_le:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NOT_LT);
|miz});;
let INT_OF_NUM_ADD = (Miz3_inline.theorem "@binding:int.ml:515:4:INT_OF_NUM_ADD:0" {miz|!(m:num) (n:num).
    (int_add:int->int->int) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num)) =
    (int_of_num:num->int)((m:num) + (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_ADD);
|miz});;
let INT_OF_NUM_CLAUSES = (Miz3_inline.theorem "@binding:int.ml:516:4:INT_OF_NUM_CLAUSES:0" {miz|(!(m:num) (n:num).
     ((int_of_num:num->int)(m:num) = (int_of_num:num->int)(n:num)) =
     (m:num) =
     (n:num)) /\
(!(m:num) (n:num).
     (int_ge:int->int->bool) ((int_of_num:num->int)(m:num))
     ((int_of_num:num->int)(n:num)) =
     ((m:num) >= (n:num))) /\
(!(m:num) (n:num).
     (int_gt:int->int->bool) ((int_of_num:num->int)(m:num))
     ((int_of_num:num->int)(n:num)) =
     ((m:num) > (n:num))) /\
(!(m:num) (n:num).
     (int_le:int->int->bool) ((int_of_num:num->int)(m:num))
     ((int_of_num:num->int)(n:num)) =
     ((m:num) <= (n:num))) /\
(!(m:num) (n:num).
     (int_lt:int->int->bool) ((int_of_num:num->int)(m:num))
     ((int_of_num:num->int)(n:num)) =
     ((m:num) < (n:num))) /\
(!(m:num) (n:num).
     (int_max:int->int->int) ((int_of_num:num->int)(m:num))
     ((int_of_num:num->int)(n:num)) =
     (int_of_num:num->int)((MAX:num->num->num) (m:num) (n:num))) /\
(!(m:num) (n:num).
     (int_min:int->int->int) ((int_of_num:num->int)(m:num))
     ((int_of_num:num->int)(n:num)) =
     (int_of_num:num->int)((MIN:num->num->num) (m:num) (n:num))) /\
(!(m:num) (n:num).
     (int_add:int->int->int) ((int_of_num:num->int)(m:num))
     ((int_of_num:num->int)(n:num)) =
     (int_of_num:num->int)((m:num) + (n:num))) /\
(!(m:num) (n:num).
     (int_mul:int->int->int) ((int_of_num:num->int)(m:num))
     ((int_of_num:num->int)(n:num)) =
     (int_of_num:num->int)((m:num) * (n:num))) /\
(!(x:num) (n:num).
     (int_pow:int->num->int) ((int_of_num:num->int)(x:num)) (n:num) =
     (int_of_num:num->int)((x:num) EXP (n:num))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_CLAUSES);
|miz});;
let INT_OF_NUM_EQ = (Miz3_inline.theorem "@binding:int.ml:517:4:INT_OF_NUM_EQ:0" {miz|!(m:num) (n:num).
    ((int_of_num:num->int)(m:num) = (int_of_num:num->int)(n:num)) =
    (m:num) =
    (n:num) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_EQ);
|miz});;
let INT_OF_NUM_GE = (Miz3_inline.theorem "@binding:int.ml:518:4:INT_OF_NUM_GE:0" {miz|!(m:num) (n:num).
    (int_ge:int->int->bool) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num)) =
    ((m:num) >= (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_GE);
|miz});;
let INT_OF_NUM_GT = (Miz3_inline.theorem "@binding:int.ml:519:4:INT_OF_NUM_GT:0" {miz|!(m:num) (n:num).
    (int_gt:int->int->bool) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num)) =
    ((m:num) > (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_GT);
|miz});;
let INT_OF_NUM_LE = (Miz3_inline.theorem "@binding:int.ml:520:4:INT_OF_NUM_LE:0" {miz|!(m:num) (n:num).
    (int_le:int->int->bool) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num)) =
    ((m:num) <= (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_LE);
|miz});;
let INT_OF_NUM_LT = (Miz3_inline.theorem "@binding:int.ml:521:4:INT_OF_NUM_LT:0" {miz|!(m:num) (n:num).
    (int_lt:int->int->bool) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num)) =
    ((m:num) < (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_LT);
|miz});;
let INT_OF_NUM_MAX = (Miz3_inline.theorem "@binding:int.ml:522:4:INT_OF_NUM_MAX:0" {miz|!(m:num) (n:num).
    (int_max:int->int->int) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num)) =
    (int_of_num:num->int)((MAX:num->num->num) (m:num) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_MAX);
|miz});;
let INT_OF_NUM_MIN = (Miz3_inline.theorem "@binding:int.ml:523:4:INT_OF_NUM_MIN:0" {miz|!(m:num) (n:num).
    (int_min:int->int->int) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num)) =
    (int_of_num:num->int)((MIN:num->num->num) (m:num) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_MIN);
|miz});;
let INT_OF_NUM_MOD = (Miz3_inline.theorem "@binding:int.ml:524:4:INT_OF_NUM_MOD:0" {miz|!(m:num) (n:num).
    (int_of_num:num->int)((m:num) MOD (n:num)) =
    (int_sub:int->int->int) ((int_of_num:num->int)(m:num))
    ((int_mul:int->int->int)
     ((int_of_num:num->int)((m:num) DIV (n:num)))
    ((int_of_num:num->int)(n:num))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_MOD);
|miz});;
let INT_OF_NUM_MUL = (Miz3_inline.theorem "@binding:int.ml:525:4:INT_OF_NUM_MUL:0" {miz|!(m:num) (n:num).
    (int_mul:int->int->int) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num)) =
    (int_of_num:num->int)((m:num) * (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_MUL);
|miz});;
let INT_OF_NUM_POW = (Miz3_inline.theorem "@binding:int.ml:526:4:INT_OF_NUM_POW:0" {miz|!(x:num) (n:num).
    (int_pow:int->num->int) ((int_of_num:num->int)(x:num)) (n:num) =
    (int_of_num:num->int)((x:num) EXP (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_POW);
|miz});;
let INT_OF_NUM_SUB = (Miz3_inline.theorem "@binding:int.ml:527:4:INT_OF_NUM_SUB:0" {miz|!(m:num) (n:num).
    (m:num) <= (n:num)
    ==> (int_sub:int->int->int) ((int_of_num:num->int)(n:num))
        ((int_of_num:num->int)(m:num)) =
        (int_of_num:num->int)((n:num) - (m:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_SUB);
|miz});;
let INT_OF_NUM_SUB_CASES = (Miz3_inline.theorem "@binding:int.ml:528:4:INT_OF_NUM_SUB_CASES:0" {miz|!(m:num) (n:num).
    (int_sub:int->int->int) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num)) =
    (if (n:num) <= (m:num)
     then (int_of_num:num->int)((m:num) - (n:num))
     else (int_neg:int->int) ((int_of_num:num->int)((n:num) - (m:num)))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_SUB_CASES);
|miz});;
let INT_OF_NUM_SUC = (Miz3_inline.theorem "@binding:int.ml:529:4:INT_OF_NUM_SUC:0" {miz|!(n:num).
    (int_add:int->int->int) ((int_of_num:num->int)(n:num))
    ((int_of_num:num->int)1) =
    (int_of_num:num->int)((SUC:num->num) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_SUC);
|miz});;
let INT_POS = (Miz3_inline.theorem "@binding:int.ml:530:4:INT_POS:0" {miz|!(n:num).
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_of_num:num->int)(n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POS);
|miz});;
let INT_POS_EQ_SQUARE = (Miz3_inline.theorem "@binding:int.ml:531:4:INT_POS_EQ_SQUARE:0" {miz|!(x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) =
    (?(y:real).
         (real_pow:real->num->real) (y:real) 2 =
         (real_of_int:int->real) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POS_EQ_SQUARE);
|miz});;
let INT_POS_NZ = (Miz3_inline.theorem "@binding:int.ml:532:4:INT_POS_NZ:0" {miz|!(x:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int)
    ==> ~((x:int) = (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_IMP_NZ);
|miz});;
let INT_POW2_ABS = (Miz3_inline.theorem "@binding:int.ml:533:4:INT_POW2_ABS:0" {miz|!(x:int).
    (int_pow:int->num->int) ((int_abs:int->int) (x:int)) 2 =
    (int_pow:int->num->int) (x:int) 2 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW2_ABS);
|miz});;
let INT_POW_1 = (Miz3_inline.theorem "@binding:int.ml:534:4:INT_POW_1:0" {miz|!(x:int). (int_pow:int->num->int) (x:int) 1 = (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_1);
|miz});;
let INT_POW_1_LE = (Miz3_inline.theorem "@binding:int.ml:535:4:INT_POW_1_LE:0" {miz|!(n:num) (x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_le:int->int->bool) (x:int) ((int_of_num:num->int)1)
    ==> (int_le:int->int->bool)
        ((int_pow:int->num->int) (x:int) (n:num))
        ((int_of_num:num->int)1) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_1_LE);
|miz});;
let INT_POW_1_LT = (Miz3_inline.theorem "@binding:int.ml:536:4:INT_POW_1_LT:0" {miz|!(n:num) (x:int).
    ~((n:num) = 0) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_lt:int->int->bool) (x:int) ((int_of_num:num->int)1)
    ==> (int_lt:int->int->bool)
        ((int_pow:int->num->int) (x:int) (n:num))
        ((int_of_num:num->int)1) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_1_LT);
|miz});;
let INT_POW_2 = (Miz3_inline.theorem "@binding:int.ml:537:4:INT_POW_2:0" {miz|!(x:int).
    (int_pow:int->num->int) (x:int) 2 =
    (int_mul:int->int->int) (x:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_2);
|miz});;
let INT_POW_ADD = (Miz3_inline.theorem "@binding:int.ml:538:4:INT_POW_ADD:0" {miz|!(x:int) (m:num) (n:num).
    (int_pow:int->num->int) (x:int) ((m:num) + (n:num)) =
    (int_mul:int->int->int) ((int_pow:int->num->int) (x:int) (m:num))
    ((int_pow:int->num->int) (x:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_ADD);
|miz});;
let INT_POW_EQ = (Miz3_inline.theorem "@binding:int.ml:539:4:INT_POW_EQ:0" {miz|!(n:num) (x:int) (y:int).
    ~((n:num) = 0) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
    (int_pow:int->num->int) (x:int) (n:num) =
    (int_pow:int->num->int) (y:int) (n:num)
    ==> (x:int) = (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_EQ);
|miz});;
let INT_POW_EQ_0 = (Miz3_inline.theorem "@binding:int.ml:540:4:INT_POW_EQ_0:0" {miz|!(x:int) (n:num).
    ((int_pow:int->num->int) (x:int) (n:num) = (int_of_num:num->int)0) =
    ((x:int) = (int_of_num:num->int)0 /\ ~((n:num) = 0)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_EQ_0);
|miz});;
let INT_POW_EQ_1 = (Miz3_inline.theorem "@binding:int.ml:541:4:INT_POW_EQ_1:0" {miz|!(x:int) (n:num).
    ((int_pow:int->num->int) (x:int) (n:num) = (int_of_num:num->int)1) =
    ((int_abs:int->int) (x:int) = (int_of_num:num->int)1 /\
     ((int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0)
      ==> (EVEN:num->bool) (n:num)) \/
     (n:num) = 0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_EQ_1);
|miz});;
let INT_POW_EQ_1_IMP = (Miz3_inline.theorem "@binding:int.ml:542:4:INT_POW_EQ_1_IMP:0" {miz|!(x:int) (n:num).
    ~((n:num) = 0) /\
    (int_pow:int->num->int) (x:int) (n:num) = (int_of_num:num->int)1
    ==> (int_abs:int->int) (x:int) = (int_of_num:num->int)1 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_EQ_1_IMP);
|miz});;
let INT_POW_EQ_ABS = (Miz3_inline.theorem "@binding:int.ml:543:4:INT_POW_EQ_ABS:0" {miz|!(n:num) (x:int) (y:int).
    ~((n:num) = 0) /\
    (int_pow:int->num->int) (x:int) (n:num) =
    (int_pow:int->num->int) (y:int) (n:num)
    ==> (int_abs:int->int) (x:int) = (int_abs:int->int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_EQ_ABS);
|miz});;
let INT_POW_EQ_EQ = (Miz3_inline.theorem "@binding:int.ml:544:4:INT_POW_EQ_EQ:0" {miz|!(n:num) (x:int) (y:int).
    ((int_pow:int->num->int) (x:int) (n:num) =
     (int_pow:int->num->int) (y:int) (n:num)) =
    (if (EVEN:num->bool) (n:num)
     then (n:num) = 0 \/
          (int_abs:int->int) (x:int) = (int_abs:int->int) (y:int)
     else (x:int) = (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_EQ_EQ);
|miz});;
let INT_POW_EQ_ODD = (Miz3_inline.theorem "@binding:int.ml:545:4:INT_POW_EQ_ODD:0" {miz|!(n:num) (x:int) (y:int).
    (ODD:num->bool) (n:num) /\
    (int_pow:int->num->int) (x:int) (n:num) =
    (int_pow:int->num->int) (y:int) (n:num)
    ==> (x:int) = (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_EQ_ODD);
|miz});;
let INT_POW_EQ_ODD_EQ = (Miz3_inline.theorem "@binding:int.ml:546:4:INT_POW_EQ_ODD_EQ:0" {miz|!(n:num) (x:int) (y:int).
    (ODD:num->bool) (n:num)
    ==> ((int_pow:int->num->int) (x:int) (n:num) =
         (int_pow:int->num->int) (y:int) (n:num)) =
        (x:int) =
        (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_EQ_ODD_EQ);
|miz});;
let INT_POW_LBOUND = (Miz3_inline.theorem "@binding:int.ml:547:4:INT_POW_LBOUND:0" {miz|!(x:int) (n:num).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
    ==> (int_le:int->int->bool)
        ((int_add:int->int->int) ((int_of_num:num->int)1)
        ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
        (x:int)))
        ((int_pow:int->num->int)
         ((int_add:int->int->int) ((int_of_num:num->int)1) (x:int))
        (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LBOUND);
|miz});;
let INT_POW_LE = (Miz3_inline.theorem "@binding:int.ml:548:4:INT_POW_LE:0" {miz|!(x:int) (n:num).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_pow:int->num->int) (x:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LE);
|miz});;
let INT_POW_LE2 = (Miz3_inline.theorem "@binding:int.ml:549:4:INT_POW_LE2:0" {miz|!(n:num) (x:int) (y:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_le:int->int->bool) (x:int) (y:int)
    ==> (int_le:int->int->bool)
        ((int_pow:int->num->int) (x:int) (n:num))
        ((int_pow:int->num->int) (y:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LE2);
|miz});;
let INT_POW_LE2_ODD = (Miz3_inline.theorem "@binding:int.ml:550:4:INT_POW_LE2_ODD:0" {miz|!(n:num) (x:int) (y:int).
    (int_le:int->int->bool) (x:int) (y:int) /\ (ODD:num->bool) (n:num)
    ==> (int_le:int->int->bool)
        ((int_pow:int->num->int) (x:int) (n:num))
        ((int_pow:int->num->int) (y:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LE2_ODD);
|miz});;
let INT_POW_LE2_ODD_EQ = (Miz3_inline.theorem "@binding:int.ml:551:4:INT_POW_LE2_ODD_EQ:0" {miz|!(n:num) (x:int) (y:int).
    (ODD:num->bool) (n:num)
    ==> (int_le:int->int->bool)
        ((int_pow:int->num->int) (x:int) (n:num))
        ((int_pow:int->num->int) (y:int) (n:num)) =
        (int_le:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LE2_ODD_EQ);
|miz});;
let INT_POW_LE2_REV = (Miz3_inline.theorem "@binding:int.ml:552:4:INT_POW_LE2_REV:0" {miz|!(n:num) (x:int) (y:int).
    ~((n:num) = 0) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
    (int_le:int->int->bool) ((int_pow:int->num->int) (x:int) (n:num))
    ((int_pow:int->num->int) (y:int) (n:num))
    ==> (int_le:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LE2_REV);
|miz});;
let INT_POW_LE_1 = (Miz3_inline.theorem "@binding:int.ml:553:4:INT_POW_LE_1:0" {miz|!(n:num) (x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)1) (x:int)
    ==> (int_le:int->int->bool) ((int_of_num:num->int)1)
        ((int_pow:int->num->int) (x:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LE_1);
|miz});;
let INT_POW_LT = (Miz3_inline.theorem "@binding:int.ml:554:4:INT_POW_LT:0" {miz|!(x:int) (n:num).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int)
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_pow:int->num->int) (x:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LT);
|miz});;
let INT_POW_LT2 = (Miz3_inline.theorem "@binding:int.ml:555:4:INT_POW_LT2:0" {miz|!(n:num) (x:int) (y:int).
    ~((n:num) = 0) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_lt:int->int->bool) (x:int) (y:int)
    ==> (int_lt:int->int->bool)
        ((int_pow:int->num->int) (x:int) (n:num))
        ((int_pow:int->num->int) (y:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LT2);
|miz});;
let INT_POW_LT2_ODD = (Miz3_inline.theorem "@binding:int.ml:556:4:INT_POW_LT2_ODD:0" {miz|!(n:num) (x:int) (y:int).
    (int_lt:int->int->bool) (x:int) (y:int) /\ (ODD:num->bool) (n:num)
    ==> (int_lt:int->int->bool)
        ((int_pow:int->num->int) (x:int) (n:num))
        ((int_pow:int->num->int) (y:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LT2_ODD);
|miz});;
let INT_POW_LT2_ODD_EQ = (Miz3_inline.theorem "@binding:int.ml:557:4:INT_POW_LT2_ODD_EQ:0" {miz|!(n:num) (x:int) (y:int).
    (ODD:num->bool) (n:num)
    ==> (int_lt:int->int->bool)
        ((int_pow:int->num->int) (x:int) (n:num))
        ((int_pow:int->num->int) (y:int) (n:num)) =
        (int_lt:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LT2_ODD_EQ);
|miz});;
let INT_POW_LT2_REV = (Miz3_inline.theorem "@binding:int.ml:558:4:INT_POW_LT2_REV:0" {miz|!(n:num) (x:int) (y:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
    (int_lt:int->int->bool) ((int_pow:int->num->int) (x:int) (n:num))
    ((int_pow:int->num->int) (y:int) (n:num))
    ==> (int_lt:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LT2_REV);
|miz});;
let INT_POW_LT_1 = (Miz3_inline.theorem "@binding:int.ml:559:4:INT_POW_LT_1:0" {miz|!(n:num) (x:int).
    ~((n:num) = 0) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)1) (x:int)
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)1)
        ((int_pow:int->num->int) (x:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LT_1);
|miz});;
let INT_POW_MONO = (Miz3_inline.theorem "@binding:int.ml:560:4:INT_POW_MONO:0" {miz|!(m:num) (n:num) (x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)1) (x:int) /\
    (m:num) <= (n:num)
    ==> (int_le:int->int->bool)
        ((int_pow:int->num->int) (x:int) (m:num))
        ((int_pow:int->num->int) (x:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_MONO);
|miz});;
let INT_POW_MONO_LT = (Miz3_inline.theorem "@binding:int.ml:561:4:INT_POW_MONO_LT:0" {miz|!(m:num) (n:num) (x:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)1) (x:int) /\
    (m:num) < (n:num)
    ==> (int_lt:int->int->bool)
        ((int_pow:int->num->int) (x:int) (m:num))
        ((int_pow:int->num->int) (x:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_MONO_LT);
|miz});;
let INT_POW_MUL = (Miz3_inline.theorem "@binding:int.ml:562:4:INT_POW_MUL:0" {miz|!(x:int) (y:int) (n:num).
    (int_pow:int->num->int) ((int_mul:int->int->int) (x:int) (y:int))
    (n:num) =
    (int_mul:int->int->int) ((int_pow:int->num->int) (x:int) (n:num))
    ((int_pow:int->num->int) (y:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_MUL);
|miz});;
let INT_POW_NEG = (Miz3_inline.theorem "@binding:int.ml:563:4:INT_POW_NEG:0" {miz|!(x:int) (n:num).
    (int_pow:int->num->int) ((int_neg:int->int) (x:int)) (n:num) =
    (if (EVEN:num->bool) (n:num)
     then (int_pow:int->num->int) (x:int) (n:num)
     else (int_neg:int->int) ((int_pow:int->num->int) (x:int) (n:num))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_NEG);
|miz});;
let INT_POW_NZ = (Miz3_inline.theorem "@binding:int.ml:564:4:INT_POW_NZ:0" {miz|!(x:int) (n:num).
    ~((x:int) = (int_of_num:num->int)0)
    ==> ~((int_pow:int->num->int) (x:int) (n:num) =
          (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_NZ);
|miz});;
let INT_POW_ONE = (Miz3_inline.theorem "@binding:int.ml:565:4:INT_POW_ONE:0" {miz|!(n:num).
    (int_pow:int->num->int) ((int_of_num:num->int)1) (n:num) =
    (int_of_num:num->int)1 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_ONE);
|miz});;
let INT_POW_POW = (Miz3_inline.theorem "@binding:int.ml:566:4:INT_POW_POW:0" {miz|!(x:int) (m:num) (n:num).
    (int_pow:int->num->int) ((int_pow:int->num->int) (x:int) (m:num))
    (n:num) =
    (int_pow:int->num->int) (x:int) ((m:num) * (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_POW);
|miz});;
let INT_POW_ZERO = (Miz3_inline.theorem "@binding:int.ml:567:4:INT_POW_ZERO:0" {miz|!(n:num).
    (int_pow:int->num->int) ((int_of_num:num->int)0) (n:num) =
    (if (n:num) = 0
     then (int_of_num:num->int)1
     else (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_ZERO);
|miz});;
let INT_RNEG_UNIQ = (Miz3_inline.theorem "@binding:int.ml:568:4:INT_RNEG_UNIQ:0" {miz|!(x:int) (y:int).
    ((int_add:int->int->int) (x:int) (y:int) = (int_of_num:num->int)0) =
    (y:int) =
    (int_neg:int->int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_RNEG_UNIQ);
|miz});;
let INT_SGN = (Miz3_inline.theorem "@binding:int.ml:569:4:INT_SGN:0" {miz|!(x:int).
    (int_sgn:int->int) (x:int) =
    (if (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int)
     then (int_of_num:num->int)1
     else if (int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0)
          then (int_neg:int->int) ((int_of_num:num->int)1)
          else (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM real_sgn);
|miz});;
let INT_SGNS_EQ = (Miz3_inline.theorem "@binding:int.ml:570:4:INT_SGNS_EQ:0" {miz|!(x:int) (y:int).
    ((int_sgn:int->int) (x:int) = (int_sgn:int->int) (y:int)) =
    (((x:int) = (int_of_num:num->int)0) =
     (y:int) =
     (int_of_num:num->int)0 /\
     (int_gt:int->int->bool) (x:int) ((int_of_num:num->int)0) =
     (int_gt:int->int->bool) (y:int) ((int_of_num:num->int)0) /\
     (int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0) =
     (int_lt:int->int->bool) (y:int) ((int_of_num:num->int)0)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGNS_EQ);
|miz});;
let INT_SGNS_EQ_ALT = (Miz3_inline.theorem "@binding:int.ml:571:4:INT_SGNS_EQ_ALT:0" {miz|!(x:int) (y:int).
    ((int_sgn:int->int) (x:int) = (int_sgn:int->int) (y:int)) =
    (((x:int) = (int_of_num:num->int)0
      ==> (y:int) = (int_of_num:num->int)0) /\
     ((int_gt:int->int->bool) (x:int) ((int_of_num:num->int)0)
      ==> (int_gt:int->int->bool) (y:int) ((int_of_num:num->int)0)) /\
     ((int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0)
      ==> (int_lt:int->int->bool) (y:int) ((int_of_num:num->int)0))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGNS_EQ_ALT);
|miz});;
let INT_SGN_0 = (Miz3_inline.theorem "@binding:int.ml:572:4:INT_SGN_0:0" {miz|(int_sgn:int->int) ((int_of_num:num->int)0) = (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_0);
|miz});;
let INT_SGN_ABS = (Miz3_inline.theorem "@binding:int.ml:573:4:INT_SGN_ABS:0" {miz|!(x:int).
    (int_mul:int->int->int) ((int_sgn:int->int) (x:int))
    ((int_abs:int->int) (x:int)) =
    (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_ABS);
|miz});;
let INT_SGN_ABS_ALT = (Miz3_inline.theorem "@binding:int.ml:574:4:INT_SGN_ABS_ALT:0" {miz|!(x:int).
    (int_mul:int->int->int) ((int_sgn:int->int) (x:int)) (x:int) =
    (int_abs:int->int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_ABS_ALT);
|miz});;
let INT_SGN_CASES = (Miz3_inline.theorem "@binding:int.ml:575:4:INT_SGN_CASES:0" {miz|!(x:int).
    (int_sgn:int->int) (x:int) = (int_of_num:num->int)0 \/
    (int_sgn:int->int) (x:int) = (int_of_num:num->int)1 \/
    (int_sgn:int->int) (x:int) =
    (int_neg:int->int) ((int_of_num:num->int)1) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_CASES);
|miz});;
let INT_SGN_EQ = (Miz3_inline.theorem "@binding:int.ml:576:4:INT_SGN_EQ:0" {miz|(!(x:int).
     ((int_sgn:int->int) (x:int) = (int_of_num:num->int)0) =
     (x:int) =
     (int_of_num:num->int)0) /\
(!(x:int).
     ((int_sgn:int->int) (x:int) = (int_of_num:num->int)1) =
     (int_gt:int->int->bool) (x:int) ((int_of_num:num->int)0)) /\
(!(x:int).
     ((int_sgn:int->int) (x:int) =
      (int_neg:int->int) ((int_of_num:num->int)1)) =
     (int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_EQ);
|miz});;
let INT_SGN_EQ_INEQ = (Miz3_inline.theorem "@binding:int.ml:577:4:INT_SGN_EQ_INEQ:0" {miz|!(x:int) (y:int).
    ((int_sgn:int->int) (x:int) = (int_sgn:int->int) (y:int)) =
    ((x:int) = (y:int) \/
     (int_lt:int->int->bool)
     ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int)))
     ((int_max:int->int->int) ((int_abs:int->int) (x:int))
     ((int_abs:int->int) (y:int)))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_EQ_INEQ);
|miz});;
let INT_SGN_INEQS = (Miz3_inline.theorem "@binding:int.ml:578:4:INT_SGN_INEQS:0" {miz|(!(x:int).
     (int_le:int->int->bool) ((int_of_num:num->int)0)
     ((int_sgn:int->int) (x:int)) =
     (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)) /\
(!(x:int).
     (int_lt:int->int->bool) ((int_of_num:num->int)0)
     ((int_sgn:int->int) (x:int)) =
     (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int)) /\
(!(x:int).
     (int_ge:int->int->bool) ((int_of_num:num->int)0)
     ((int_sgn:int->int) (x:int)) =
     (int_ge:int->int->bool) ((int_of_num:num->int)0) (x:int)) /\
(!(x:int).
     (int_gt:int->int->bool) ((int_of_num:num->int)0)
     ((int_sgn:int->int) (x:int)) =
     (int_gt:int->int->bool) ((int_of_num:num->int)0) (x:int)) /\
(!(x:int).
     ((int_of_num:num->int)0 = (int_sgn:int->int) (x:int)) =
     (int_of_num:num->int)0 =
     (x:int)) /\
(!(x:int).
     (int_le:int->int->bool) ((int_sgn:int->int) (x:int))
     ((int_of_num:num->int)0) =
     (int_le:int->int->bool) (x:int) ((int_of_num:num->int)0)) /\
(!(x:int).
     (int_lt:int->int->bool) ((int_sgn:int->int) (x:int))
     ((int_of_num:num->int)0) =
     (int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0)) /\
(!(x:int).
     (int_ge:int->int->bool) ((int_sgn:int->int) (x:int))
     ((int_of_num:num->int)0) =
     (int_ge:int->int->bool) (x:int) ((int_of_num:num->int)0)) /\
(!(x:int).
     (int_gt:int->int->bool) ((int_sgn:int->int) (x:int))
     ((int_of_num:num->int)0) =
     (int_gt:int->int->bool) (x:int) ((int_of_num:num->int)0)) /\
(!(x:int).
     ((int_sgn:int->int) (x:int) = (int_of_num:num->int)0) =
     (x:int) =
     (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_INEQS);
|miz});;
let INT_SGN_INT_SGN = (Miz3_inline.theorem "@binding:int.ml:579:4:INT_SGN_INT_SGN:0" {miz|!(x:int).
    (int_sgn:int->int) ((int_sgn:int->int) (x:int)) =
    (int_sgn:int->int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_REAL_SGN);
|miz});;
let INT_SGN_MUL = (Miz3_inline.theorem "@binding:int.ml:580:4:INT_SGN_MUL:0" {miz|!(x:int) (y:int).
    (int_sgn:int->int) ((int_mul:int->int->int) (x:int) (y:int)) =
    (int_mul:int->int->int) ((int_sgn:int->int) (x:int))
    ((int_sgn:int->int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_MUL);
|miz});;
let INT_SGN_NEG = (Miz3_inline.theorem "@binding:int.ml:581:4:INT_SGN_NEG:0" {miz|!(x:int).
    (int_sgn:int->int) ((int_neg:int->int) (x:int)) =
    (int_neg:int->int) ((int_sgn:int->int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_NEG);
|miz});;
let INT_SGN_POW = (Miz3_inline.theorem "@binding:int.ml:582:4:INT_SGN_POW:0" {miz|!(x:int) (n:num).
    (int_sgn:int->int) ((int_pow:int->num->int) (x:int) (n:num)) =
    (int_pow:int->num->int) ((int_sgn:int->int) (x:int)) (n:num) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_POW);
|miz});;
let INT_SGN_POW_2 = (Miz3_inline.theorem "@binding:int.ml:583:4:INT_SGN_POW_2:0" {miz|!(x:int).
    (int_sgn:int->int) ((int_pow:int->num->int) (x:int) 2) =
    (int_sgn:int->int) ((int_abs:int->int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_POW_2);
|miz});;
let INT_SOS_EQ_0 = (Miz3_inline.theorem "@binding:int.ml:584:4:INT_SOS_EQ_0:0" {miz|!(x:int) (y:int).
    ((int_add:int->int->int) ((int_pow:int->num->int) (x:int) 2)
     ((int_pow:int->num->int) (y:int) 2) =
     (int_of_num:num->int)0) =
    ((x:int) = (int_of_num:num->int)0 /\
     (y:int) = (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SOS_EQ_0);
|miz});;
let INT_SUB_0 = (Miz3_inline.theorem "@binding:int.ml:585:4:INT_SUB_0:0" {miz|!(x:int) (y:int).
    ((int_sub:int->int->int) (x:int) (y:int) = (int_of_num:num->int)0) =
    (x:int) =
    (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_0);
|miz});;
let INT_SUB_ABS = (Miz3_inline.theorem "@binding:int.ml:586:4:INT_SUB_ABS:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool)
    ((int_sub:int->int->int) ((int_abs:int->int) (x:int))
    ((int_abs:int->int) (y:int)))
    ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_ABS);
|miz});;
let INT_SUB_ADD = (Miz3_inline.theorem "@binding:int.ml:587:4:INT_SUB_ADD:0" {miz|!(x:int) (y:int).
    (int_add:int->int->int) ((int_sub:int->int->int) (x:int) (y:int))
    (y:int) =
    (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_ADD);
|miz});;
let INT_SUB_ADD2 = (Miz3_inline.theorem "@binding:int.ml:588:4:INT_SUB_ADD2:0" {miz|!(x:int) (y:int).
    (int_add:int->int->int) (y:int)
    ((int_sub:int->int->int) (x:int) (y:int)) =
    (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_ADD2);
|miz});;
let INT_SUB_LDISTRIB = (Miz3_inline.theorem "@binding:int.ml:589:4:INT_SUB_LDISTRIB:0" {miz|!(x:int) (y:int) (z:int).
    (int_mul:int->int->int) (x:int)
    ((int_sub:int->int->int) (y:int) (z:int)) =
    (int_sub:int->int->int) ((int_mul:int->int->int) (x:int) (y:int))
    ((int_mul:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_LDISTRIB);
|miz});;
let INT_SUB_LE = (Miz3_inline.theorem "@binding:int.ml:590:4:INT_SUB_LE:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_sub:int->int->int) (x:int) (y:int)) =
    (int_le:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_LE);
|miz});;
let INT_SUB_LNEG = (Miz3_inline.theorem "@binding:int.ml:591:4:INT_SUB_LNEG:0" {miz|!(x:int) (y:int).
    (int_sub:int->int->int) ((int_neg:int->int) (x:int)) (y:int) =
    (int_neg:int->int) ((int_add:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_LNEG);
|miz});;
let INT_SUB_LT = (Miz3_inline.theorem "@binding:int.ml:592:4:INT_SUB_LT:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_sub:int->int->int) (x:int) (y:int)) =
    (int_lt:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_LT);
|miz});;
let INT_SUB_LZERO = (Miz3_inline.theorem "@binding:int.ml:593:4:INT_SUB_LZERO:0" {miz|!(x:int).
    (int_sub:int->int->int) ((int_of_num:num->int)0) (x:int) =
    (int_neg:int->int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_LZERO);
|miz});;
let INT_SUB_NEG2 = (Miz3_inline.theorem "@binding:int.ml:594:4:INT_SUB_NEG2:0" {miz|!(x:int) (y:int).
    (int_sub:int->int->int) ((int_neg:int->int) (x:int))
    ((int_neg:int->int) (y:int)) =
    (int_sub:int->int->int) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_NEG2);
|miz});;
let INT_SUB_RDISTRIB = (Miz3_inline.theorem "@binding:int.ml:595:4:INT_SUB_RDISTRIB:0" {miz|!(x:int) (y:int) (z:int).
    (int_mul:int->int->int) ((int_sub:int->int->int) (x:int) (y:int))
    (z:int) =
    (int_sub:int->int->int) ((int_mul:int->int->int) (x:int) (z:int))
    ((int_mul:int->int->int) (y:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_RDISTRIB);
|miz});;
let INT_SUB_REFL = (Miz3_inline.theorem "@binding:int.ml:596:4:INT_SUB_REFL:0" {miz|!(x:int).
    (int_sub:int->int->int) (x:int) (x:int) = (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_REFL);
|miz});;
let INT_SUB_RNEG = (Miz3_inline.theorem "@binding:int.ml:597:4:INT_SUB_RNEG:0" {miz|!(x:int) (y:int).
    (int_sub:int->int->int) (x:int) ((int_neg:int->int) (y:int)) =
    (int_add:int->int->int) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_RNEG);
|miz});;
let INT_SUB_RZERO = (Miz3_inline.theorem "@binding:int.ml:598:4:INT_SUB_RZERO:0" {miz|!(x:int).
    (int_sub:int->int->int) (x:int) ((int_of_num:num->int)0) = (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_RZERO);
|miz});;
let INT_SUB_SUB = (Miz3_inline.theorem "@binding:int.ml:599:4:INT_SUB_SUB:0" {miz|!(x:int) (y:int).
    (int_sub:int->int->int) ((int_sub:int->int->int) (x:int) (y:int))
    (x:int) =
    (int_neg:int->int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_SUB);
|miz});;
let INT_SUB_SUB2 = (Miz3_inline.theorem "@binding:int.ml:600:4:INT_SUB_SUB2:0" {miz|!(x:int) (y:int).
    (int_sub:int->int->int) (x:int)
    ((int_sub:int->int->int) (x:int) (y:int)) =
    (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_SUB2);
|miz});;
let INT_SUB_TRIANGLE = (Miz3_inline.theorem "@binding:int.ml:601:4:INT_SUB_TRIANGLE:0" {miz|!(a:int) (b:int) (c:int).
    (int_add:int->int->int) ((int_sub:int->int->int) (a:int) (b:int))
    ((int_sub:int->int->int) (b:int) (c:int)) =
    (int_sub:int->int->int) (a:int) (c:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_TRIANGLE);
|miz});;

let INT_WLOG_LE = Miz3_inline.prove
 (`(!x y:int. P x y <=> P y x) /\ (!x y. x <= y ==> P x y) ==> !x y. P x y`,
  ("@binding:int.ml:603:4:INT_WLOG_LE:0", {miz|parameter P be int->int->bool;
(!(x:int) (y:int).
     (P:int->int->bool) (x:int) (y:int) =
     (P:int->int->bool) (y:int) (x:int)) /\
(!(x:int) (y:int).
     (int_le:int->int->bool) (x:int) (y:int)
     ==> (P:int->int->bool) (x:int) (y:int))
==> (!(x:int) (y:int). (P:int->int->bool) (x:int) (y:int)) [1] by MESON_TAC [INT_LE_TOTAL];
|miz}));;

let INT_WLOG_LT = Miz3_inline.prove
 (`(!x:int. P x x) /\ (!x y. P x y <=> P y x) /\ (!x y. x < y ==> P x y)
   ==> !x y. P x y`,
  ("@binding:int.ml:607:4:INT_WLOG_LT:0", {miz|parameter P be int->int->bool;
(!(x:int). (P:int->int->bool) (x:int) (x:int)) /\
(!(x:int) (y:int).
     (P:int->int->bool) (x:int) (y:int) =
     (P:int->int->bool) (y:int) (x:int)) /\
(!(x:int) (y:int).
     (int_lt:int->int->bool) (x:int) (y:int)
     ==> (P:int->int->bool) (x:int) (y:int))
==> (!(x:int) (y:int). (P:int->int->bool) (x:int) (y:int)) [1] by MESON_TAC [INT_LT_TOTAL];
|miz}));;

let INT_WLOG_LE_3 = Miz3_inline.prove
 (`!P. (!x y z. P x y z ==> P y x z /\ P x z y) /\
       (!x y z:int. x <= y /\ y <= z ==> P x y z)
       ==> !x y z. P x y z`,
  ("@binding:int.ml:612:4:INT_WLOG_LE_3:0", {miz|!(P:int->int->int->bool).
    (!(x:int) (y:int) (z:int).
         (P:int->int->int->bool) (x:int) (y:int) (z:int)
         ==> (P:int->int->int->bool) (y:int) (x:int) (z:int) /\
             (P:int->int->int->bool) (x:int) (z:int) (y:int)) /\
    (!(x:int) (y:int) (z:int).
         (int_le:int->int->bool) (x:int) (y:int) /\
         (int_le:int->int->bool) (y:int) (z:int)
         ==> (P:int->int->int->bool) (x:int) (y:int) (z:int))
    ==> (!(x:int) (y:int) (z:int).
             (P:int->int->int->bool) (x:int) (y:int) (z:int)) [1] by MESON_TAC [INT_LE_TOTAL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More useful "image" theorems.                                             *)
(* ------------------------------------------------------------------------- *)

let INT_FORALL_POS = Miz3_inline.prove
 (`!P. (!n. P(&n)) <=> (!i:int. &0 <= i ==> P(i))`,
  ("@binding:int.ml:622:4:INT_FORALL_POS:0", {miz|!(P:int->bool).
    (!(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) =
    (!(i:int).
         (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int)
         ==> (P:int->bool) (i:int)) [1]
proof
  let P be int->bool;
  (!(n:num). (P:int->bool) ((int_of_num:num->int)(n:num)))
  ==> (!(i:int).
           (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int)
           ==> (P:int->bool) (i:int)) [2]
  proof
    assume !(n:num). (P:int->bool) ((int_of_num:num->int)(n:num)) [3];
    let i be int;
    !(n:num).
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_of_num:num->int)(n:num))
        ==> (P:int->bool) ((int_of_num:num->int)(n:num)) [4]
    proof
      let n be num;
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_LE_RNEG; INT_ADD_LID; INT_OF_NUM_LE; LE]),3;
    !(n:num).
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_neg:int->int) ((int_of_num:num->int)(n:num)))
        ==> (P:int->bool)
            ((int_neg:int->int) ((int_of_num:num->int)(n:num))) [5]
    proof
      let n be num;
      (P:int->bool) ((int_neg:int->int) ((int_of_num:num->int)0)) [6]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_NEG_0]),3;
      (n:num) = 0
      ==> (P:int->bool)
          ((int_neg:int->int) ((int_of_num:num->int)(n:num))) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),3,6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_LE_RNEG; INT_ADD_LID; INT_OF_NUM_LE; LE]),3,7;
  qed by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_THEN (CHOOSE_THEN SUBST1_TAC)
  (SPEC (parse_term "i:int") INT_IMAGE)),3,4,5;
  (!(i:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int)
       ==> (P:int->bool) (i:int))
  ==> (!(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) [9]
  proof
    assume !(i:int).
               (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int)
               ==> (P:int->bool) (i:int) [10];
    let n be num;
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_of_num:num->int)(n:num)) [11]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [INT_OF_NUM_LE; LE_0]),10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM MATCH_MP_TAC),10,11;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,9;
|miz}));;

let INT_EXISTS_POS = Miz3_inline.prove
 (`!P. (?n. P(&n)) <=> (?i:int. &0 <= i /\ P(i))`,
  ("@binding:int.ml:630:4:INT_EXISTS_POS:0", {miz|!(P:int->bool).
    (?(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) =
    (?(i:int).
         (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
         (P:int->bool) (i:int)) [1]
proof
  let P be int->bool;
  (!(i:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int)
       ==> ~(P:int->bool) (i:int)) =
  (!(i:int).
       ~((int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
         (P:int->bool) (i:int))) [2] by MESON_TAC [];
  ~(?(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) =
  ~(?(i:int).
        (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
        (P:int->bool) (i:int)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_EXISTS_THM; INT_FORALL_POS]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [TAUT (parse_term "(p <=> q) <=> (~p <=> ~q)")]),3;
|miz}));;

let INT_FORALL_ABS = Miz3_inline.prove
 (`!P. (!n. P(&n)) <=> (!x:int. P(abs x))`,
  ("@binding:int.ml:635:4:INT_FORALL_ABS:0", {miz|!(P:int->bool).
    (!(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) =
    (!(x:int). (P:int->bool) ((int_abs:int->int) (x:int))) [1]
proof
  !(P:int->bool).
      (!(i:int).
           (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int)
           ==> (P:int->bool) (i:int)) =
      (!(x:int). (P:int->bool) ((int_abs:int->int) (x:int))) [2]
    by MESON_TAC [INT_ABS_POS; INT_ABS_REFL];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_FORALL_POS]),2;
|miz}));;

let INT_EXISTS_ABS = Miz3_inline.prove
 (`!P. (?n. P(&n)) <=> (?x:int. P(abs x))`,
  ("@binding:int.ml:639:4:INT_EXISTS_ABS:0", {miz|!(P:int->bool).
    (?(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) =
    (?(x:int). (P:int->bool) ((int_abs:int->int) (x:int))) [1]
proof
  let P be int->bool;
  ~(?(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) =
  ~(?(x:int). (P:int->bool) ((int_abs:int->int) (x:int))) [2]
    by REWRITE_TAC [NOT_EXISTS_THM; INT_FORALL_ABS];
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [TAUT (parse_term "(p <=> q) <=> (~p <=> ~q)")]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A few "pseudo definitions".                                               *)
(* ------------------------------------------------------------------------- *)

let INT_POW = Miz3_inline.prove
 (`(x pow 0 = &1) /\
   (!n. x pow (SUC n) = x * x pow n)`,
  ("@binding:int.ml:648:4:INT_POW:0", {miz|parameter x be int;
(int_pow:int->num->int) (x:int) 0 = (int_of_num:num->int)1 /\
(!(n:num).
     (int_pow:int->num->int) (x:int) ((SUC:num->num) (n:num)) =
     (int_mul:int->int->int) (x:int)
     ((int_pow:int->num->int) (x:int) (n:num))) [1] by REWRITE_TAC (map INT_OF_REAL_THM (CONJUNCTS real_pow));
|miz}));;

let INT_ABS = Miz3_inline.prove
 (`!x. abs(x) = if &0 <= x then x else --x`,
  ("@binding:int.ml:653:4:INT_ABS:0", {miz|!(x:int).
    (int_abs:int->int) (x:int) =
    (if (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
     then (x:int)
     else (int_neg:int->int) (x:int)) [1]
proof
  let x be int;
  (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
  ==> (int_abs:int->int) (x:int) = (x:int)
  ==> (int_abs:int->int) (x:int) = (x:int) [2]
  proof
    assume (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) [3];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [int_eq]),3;
  ~(int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
  ==> (int_abs:int->int) (x:int) = (int_neg:int->int) (x:int)
  ==> (int_abs:int->int) (x:int) = (int_neg:int->int) (x:int) [4]
  proof
    assume ~(int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) [5];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [int_eq]),5;
  (int_abs:int->int) (x:int) =
  (if (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
   then (x:int)
   else (int_neg:int->int) (x:int))
  ==> (int_abs:int->int) (x:int) =
      (if (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
       then (x:int)
       else (int_neg:int->int) (x:int)) [6]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (INT_OF_REAL_THM (SPEC (parse_term "x:real") real_abs))),6;
|miz}));;

let INT_GE = Miz3_inline.prove
 (`!x y. x >= y <=> y <= x`,
  ("@binding:int.ml:658:4:INT_GE:0", {miz|!(x:int) (y:int).
    (int_ge:int->int->bool) (x:int) (y:int) =
    (int_le:int->int->bool) (y:int) (x:int) [1] by REWRITE_TAC [int_ge; int_le; real_ge];
|miz}));;

let INT_GT = Miz3_inline.prove
 (`!x y. x > y <=> y < x`,
  ("@binding:int.ml:662:4:INT_GT:0", {miz|!(x:int) (y:int).
    (int_gt:int->int->bool) (x:int) (y:int) =
    (int_lt:int->int->bool) (y:int) (x:int) [1] by REWRITE_TAC [int_gt; int_lt; real_gt];
|miz}));;

let INT_LT = Miz3_inline.prove
 (`!x y. x < y <=> ~(y <= x)`,
  ("@binding:int.ml:666:4:INT_LT:0", {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) (x:int) (y:int) =
    ~(int_le:int->int->bool) (y:int) (x:int) [1] by REWRITE_TAC [int_lt; int_le; real_lt];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* An initial bootstrapping procedure for the integers, enhanced later.      *)
(* ------------------------------------------------------------------------- *)

let INT_ARITH =
  let atom_CONV =
    let pth = Miz3_inline.prove
      (`(~(x:int <= y) <=> y + &1 <= x) /\
        (~(x < y) <=> y <= x) /\
        (~(x = y) <=> x + &1 <= y \/ y + &1 <= x) /\
        (x < y <=> x + &1 <= y)`,
       ("@binding:int.ml:676:14:__miz3_local_31414:0", {miz|parameter x y be int;
~(int_le:int->int->bool) (x:int) (y:int) =
(int_le:int->int->bool)
((int_add:int->int->int) (y:int) ((int_of_num:num->int)1))
(x:int) /\
~(int_lt:int->int->bool) (x:int) (y:int) =
(int_le:int->int->bool) (y:int) (x:int) /\
~((x:int) = (y:int)) =
((int_le:int->int->bool)
 ((int_add:int->int->int) (x:int) ((int_of_num:num->int)1))
 (y:int) \/
 (int_le:int->int->bool)
 ((int_add:int->int->int) (y:int) ((int_of_num:num->int)1))
 (x:int)) /\
(int_lt:int->int->bool) (x:int) (y:int) =
(int_le:int->int->bool)
((int_add:int->int->int) (x:int) ((int_of_num:num->int)1))
(y:int) [1] by REWRITE_TAC [INT_NOT_LE; INT_NOT_LT; INT_NOT_EQ; INT_LT_DISCRETE];
|miz})) in
    GEN_REWRITE_CONV I [pth]
  and bub_CONV = GEN_REWRITE_CONV TOP_SWEEP_CONV
   [int_eq; int_le; int_lt; int_ge; int_gt;
    int_of_num_th; int_neg_th; int_add_th; int_mul_th;
    int_sub_th; int_pow_th; int_abs_th; int_max_th; int_min_th] in
  let base_CONV = TRY_CONV atom_CONV THENC bub_CONV in
  let NNF_NORM_CONV = GEN_NNF_CONV false
   (base_CONV,fun t -> base_CONV t,base_CONV(mk_neg t)) in
  let init_CONV =
    TOP_DEPTH_CONV BETA_CONV THENC
    PRESIMP_CONV THENC
    GEN_REWRITE_CONV DEPTH_CONV [INT_GT; INT_GE] THENC
    NNF_CONV THENC DEPTH_BINOP_CONV `(\/)` CONDS_ELIM_CONV THENC
    NNF_NORM_CONV in
  let p_tm = `p:bool`
  and not_tm = `(~)` in
  let pth = TAUT(mk_eq(mk_neg(mk_neg p_tm),p_tm)) in
  fun tm ->
    let th0 = INST [tm,p_tm] pth
    and th1 = init_CONV (mk_neg tm) in
    let th2 = REAL_ARITH(mk_neg(rand(concl th1))) in
    EQ_MP th0 (EQ_MP (AP_TERM not_tm (SYM th1)) th2);;

let INT_ARITH_TAC = CONV_TAC(EQT_INTRO o INT_ARITH);;

let ASM_INT_ARITH_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (not o is_forall o concl))) THEN
  INT_ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* Some pseudo-definitions.                                                  *)
(* ------------------------------------------------------------------------- *)

let INT_SUB = (Miz3_inline.theorem "@binding:int.ml:715:4:INT_SUB:0" {miz|!(x:int) (y:int).
    (int_sub:int->int->int) (x:int) (y:int) =
    (int_add:int->int->int) (x:int) ((int_neg:int->int) (y:int)) [1] by ACCEPT_TAC (INT_ARITH
  (parse_term
     "!(x:int) (y:int).\n    (int_sub:int->int->int) (x:int) (y:int) =\n    (int_add:int->int->int) (x:int) ((int_neg:int->int) (y:int))"));
|miz});;

let INT_MAX = (Miz3_inline.theorem "@binding:int.ml:717:4:INT_MAX:0" {miz|!(x:int) (y:int).
    (int_max:int->int->int) (x:int) (y:int) =
    (if (int_le:int->int->bool) (x:int) (y:int)
     then (y:int)
     else (x:int)) [1] by ACCEPT_TAC (INT_ARITH
  (parse_term
     "!(x:int) (y:int).\n    (int_max:int->int->int) (x:int) (y:int) =\n    (if (int_le:int->int->bool) (x:int) (y:int) then (y:int) else (x:int))"));
|miz});;

let INT_MIN = (Miz3_inline.theorem "@binding:int.ml:719:4:INT_MIN:0" {miz|!(x:int) (y:int).
    (int_min:int->int->int) (x:int) (y:int) =
    (if (int_le:int->int->bool) (x:int) (y:int)
     then (x:int)
     else (y:int)) [1] by ACCEPT_TAC (INT_ARITH
  (parse_term
     "!(x:int) (y:int).\n    (int_min:int->int->int) (x:int) (y:int) =\n    (if (int_le:int->int->bool) (x:int) (y:int) then (x:int) else (y:int))"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Additional useful lemmas.                                                 *)
(* ------------------------------------------------------------------------- *)

let INT_OF_NUM_EXISTS = Miz3_inline.prove
 (`!x:int. (?n. x = &n) <=> &0 <= x`,
  ("@binding:int.ml:725:4:INT_OF_NUM_EXISTS:0", {miz|!(x:int).
    (?(n:num). (x:int) = (int_of_num:num->int)(n:num)) =
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) [1]
proof
  let x be int;
  !(n:num).
      (x:int) = (int_of_num:num->int)(n:num)
      ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) [2]
  proof
    let n be num;
    assume (x:int) = (int_of_num:num->int)(n:num) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [INT_POS]),3;
  (?(n:num). (x:int) = (int_of_num:num->int)(n:num))
  ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) [4]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
  ==> (?(n:num). (x:int) = (int_of_num:num->int)(n:num)) [5]
  proof
    assume (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) [6];
    !(n:num).
        (x:int) = (int_of_num:num->int)(n:num) \/
        (x:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num))
        ==> (x:int) = (int_of_num:num->int)(n:num) [7]
      by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),6;
    (?(n:num).
         (x:int) = (int_of_num:num->int)(n:num) \/
         (x:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num)))
    ==> (?(n:num). (x:int) = (int_of_num:num->int)(n:num)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),6,7;
    (?(n:num). (x:int) = (int_of_num:num->int)(n:num)) \/
    (?(n:num).
         (x:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num)))
    ==> (?(n:num). (x:int) = (int_of_num:num->int)(n:num)) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [OR_EXISTS_THM]),6,8;
    ?(n:num). (x:int) = (int_of_num:num->int)(n:num) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (ISPEC (parse_term "x:int") INT_IMAGE)),6,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INT_POS]),6,10;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),4,5;
|miz}));;

let INT_LE_DISCRETE = (Miz3_inline.theorem "@binding:int.ml:732:4:INT_LE_DISCRETE:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) (x:int) (y:int) =
    (int_lt:int->int->bool) (x:int)
    ((int_add:int->int->int) (y:int) ((int_of_num:num->int)1)) [1] by ACCEPT_TAC (INT_ARITH (parse_term "!x y:int. x <= y <=> x < y + &1"));
|miz});;

let INT_LE_TRANS_LE = Miz3_inline.prove
 (`!x y:int. x <= y <=> (!z. y <= z ==> x <= z)`,
  ("@binding:int.ml:734:4:INT_LE_TRANS_LE:0", {miz|!(x:int) (y:int).
    (int_le:int->int->bool) (x:int) (y:int) =
    (!(z:int).
         (int_le:int->int->bool) (y:int) (z:int)
         ==> (int_le:int->int->bool) (x:int) (z:int)) [1] by MESON_TAC [INT_LE_TRANS; INT_LE_REFL];
|miz}));;

let INT_LE_TRANS_LT = Miz3_inline.prove
 (`!x y:int. x <= y <=> (!z. y < z ==> x < z)`,
  ("@binding:int.ml:738:4:INT_LE_TRANS_LT:0", {miz|!(x:int) (y:int).
    (int_le:int->int->bool) (x:int) (y:int) =
    (!(z:int).
         (int_lt:int->int->bool) (y:int) (z:int)
         ==> (int_lt:int->int->bool) (x:int) (z:int)) [1]
proof
  !(y:int) (x:int).
      (int_le:int->int->bool) (x:int) (y:int) =
      (!(z:int).
           (int_lt:int->int->bool) (y:int) (z:int)
           ==> (int_lt:int->int->bool) (x:int) (z:int)) [2]
  proof
    let y x be int;
    (int_le:int->int->bool) (x:int) (y:int)
    ==> (!(z:int).
             (int_lt:int->int->bool) (y:int) (z:int)
             ==> (int_lt:int->int->bool) (x:int) (z:int)) [3]
      by INT_ARITH_TAC;
    ((int_lt:int->int->bool) (y:int)
    ((int_add:int->int->int) (y:int) ((int_of_num:num->int)1))
    ==> (int_lt:int->int->bool) (x:int)
     ((int_add:int->int->int) (y:int) ((int_of_num:num->int)1)))
    ==> (int_le:int->int->bool) (x:int) (y:int) [4] by INT_ARITH_TAC;
    (!(z:int).
         (int_lt:int->int->bool) (y:int) (z:int)
         ==> (int_lt:int->int->bool) (x:int) (z:int))
    ==> (int_le:int->int->bool) (x:int) (y:int) [5]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "y + &1:int")))),4;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INT_MUL_EQ_1 = Miz3_inline.prove
 (`!x y:int. x * y = &1 <=> x = &1 /\ y = &1 \/ x = --(&1) /\ y = --(&1)`,
  ("@binding:int.ml:743:4:INT_MUL_EQ_1:0", {miz|!(x:int) (y:int).
    ((int_mul:int->int->int) (x:int) (y:int) = (int_of_num:num->int)1) =
    ((x:int) = (int_of_num:num->int)1 /\
     (y:int) = (int_of_num:num->int)1 \/
     (x:int) = (int_neg:int->int) ((int_of_num:num->int)1) /\
     (y:int) = (int_neg:int->int) ((int_of_num:num->int)1)) [1]
proof
  let x y be int;
  !(n':num) (n:num).
      (x:int) = (int_of_num:num->int)(n':num)
      ==> (y:int) = (int_of_num:num->int)(n:num)
      ==> ((int_mul:int->int->int) (x:int) (y:int) =
           (int_of_num:num->int)1) =
          ((x:int) = (int_of_num:num->int)1 /\
           (y:int) = (int_of_num:num->int)1 \/
           (x:int) = (int_neg:int->int) ((int_of_num:num->int)1) /\
           (y:int) = (int_neg:int->int) ((int_of_num:num->int)1)) [2]
  proof
    let n' n be num;
    assume (x:int) = (int_of_num:num->int)(n':num) [3];
    assume (y:int) = (int_of_num:num->int)(n:num) [4];
    ((n':num) * (n:num) = 1) = ((n':num) = 1 /\ (n:num) = 1) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [MULT_EQ_1]),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [INT_MUL_LNEG;
  INT_MUL_RNEG;
  INT_NEG_NEG;
  INT_ARITH (parse_term "~(--(&n:int) = &1)");
  INT_OF_NUM_MUL;
  INT_ARITH (parse_term "~(&n:int = -- &1)");
  INT_OF_NUM_EQ;
  INT_NEG_EQ]),4,3,5;
  !(n':num) (n:num).
      (x:int) = (int_neg:int->int) ((int_of_num:num->int)(n':num))
      ==> (y:int) = (int_of_num:num->int)(n:num)
      ==> ((int_mul:int->int->int) (x:int) (y:int) =
           (int_of_num:num->int)1) =
          ((x:int) = (int_of_num:num->int)1 /\
           (y:int) = (int_of_num:num->int)1 \/
           (x:int) = (int_neg:int->int) ((int_of_num:num->int)1) /\
           (y:int) = (int_neg:int->int) ((int_of_num:num->int)1)) [6]
  proof
    let n' n be num;
    assume (x:int) = (int_neg:int->int) ((int_of_num:num->int)(n':num)) [7];
    assume (y:int) = (int_of_num:num->int)(n:num) [8];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [INT_MUL_LNEG;
  INT_MUL_RNEG;
  INT_NEG_NEG;
  INT_ARITH (parse_term "~(--(&n:int) = &1)");
  INT_OF_NUM_MUL;
  INT_ARITH (parse_term "~(&n:int = -- &1)");
  INT_OF_NUM_EQ;
  INT_NEG_EQ]),8,7;
  !(n':num) (n:num).
      (x:int) = (int_of_num:num->int)(n':num)
      ==> (y:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num))
      ==> ((int_mul:int->int->int) (x:int) (y:int) =
           (int_of_num:num->int)1) =
          ((x:int) = (int_of_num:num->int)1 /\
           (y:int) = (int_of_num:num->int)1 \/
           (x:int) = (int_neg:int->int) ((int_of_num:num->int)1) /\
           (y:int) = (int_neg:int->int) ((int_of_num:num->int)1)) [9]
  proof
    let n' n be num;
    assume (x:int) = (int_of_num:num->int)(n':num) [10];
    assume (y:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num)) [11];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [INT_MUL_LNEG;
  INT_MUL_RNEG;
  INT_NEG_NEG;
  INT_ARITH (parse_term "~(--(&n:int) = &1)");
  INT_OF_NUM_MUL;
  INT_ARITH (parse_term "~(&n:int = -- &1)");
  INT_OF_NUM_EQ;
  INT_NEG_EQ]),11,10;
  !(n':num) (n:num).
      (x:int) = (int_neg:int->int) ((int_of_num:num->int)(n':num))
      ==> (y:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num))
      ==> ((int_mul:int->int->int) (x:int) (y:int) =
           (int_of_num:num->int)1) =
          ((x:int) = (int_of_num:num->int)1 /\
           (y:int) = (int_of_num:num->int)1 \/
           (x:int) = (int_neg:int->int) ((int_of_num:num->int)1) /\
           (y:int) = (int_neg:int->int) ((int_of_num:num->int)1)) [12]
  proof
    let n' n be num;
    assume (x:int) = (int_neg:int->int) ((int_of_num:num->int)(n':num)) [13];
    assume (y:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num)) [14];
    ((n':num) * (n:num) = 1) = ((n':num) = 1 /\ (n:num) = 1) [15]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [MULT_EQ_1]),14,13;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [INT_MUL_LNEG;
  INT_MUL_RNEG;
  INT_NEG_NEG;
  INT_ARITH (parse_term "~(--(&n:int) = &1)");
  INT_OF_NUM_MUL;
  INT_ARITH (parse_term "~(&n:int = -- &1)");
  INT_OF_NUM_EQ;
  INT_NEG_EQ]),14,13,15;
  (?(n:num). (y:int) = (int_of_num:num->int)(n:num)) \/
  (?(n:num).
       (y:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num)))
  ==> (?(n:num). (x:int) = (int_of_num:num->int)(n:num)) \/
      (?(n:num).
           (x:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num)))
  ==> ((int_mul:int->int->int) (x:int) (y:int) =
       (int_of_num:num->int)1) =
      ((x:int) = (int_of_num:num->int)1 /\
       (y:int) = (int_of_num:num->int)1 \/
       (x:int) = (int_neg:int->int) ((int_of_num:num->int)1) /\
       (y:int) = (int_neg:int->int) ((int_of_num:num->int)1)) [16]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT STRIP_TAC),2,6,9,12;
  (?(n:num). (x:int) = (int_of_num:num->int)(n:num)) \/
  (?(n:num).
       (x:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num)))
  ==> ((int_mul:int->int->int) (x:int) (y:int) =
       (int_of_num:num->int)1) =
      ((x:int) = (int_of_num:num->int)1 /\
       (y:int) = (int_of_num:num->int)1 \/
       (x:int) = (int_neg:int->int) ((int_of_num:num->int)1) /\
       (y:int) = (int_neg:int->int) ((int_of_num:num->int)1)) [17]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (ISPEC (parse_term "y:int") INT_IMAGE)),16;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (ISPEC (parse_term "x:int") INT_IMAGE)),17;
|miz}));;

let INT_ABS_MUL_1 = Miz3_inline.prove
 (`!x y. abs(x * y) = &1 <=> abs(x) = &1 /\ abs(y) = &1`,
  ("@binding:int.ml:754:4:INT_ABS_MUL_1:0", {miz|!(x:int) (y:int).
    ((int_abs:int->int) ((int_mul:int->int->int) (x:int) (y:int)) =
     (int_of_num:num->int)1) =
    ((int_abs:int->int) (x:int) = (int_of_num:num->int)1 /\
     (int_abs:int->int) (y:int) = (int_of_num:num->int)1) [1]
proof
  let x y be int;
  !(a:int).
      (int_le:int->int->bool) ((int_of_num:num->int)0) (a:int)
      ==> (!(b:int).
               (int_le:int->int->bool) ((int_of_num:num->int)0) (b:int)
               ==> ((int_mul:int->int->int) (a:int) (b:int) =
                    (int_of_num:num->int)1) =
                   ((a:int) = (int_of_num:num->int)1 /\
                    (b:int) = (int_of_num:num->int)1)) [2]
    by REWRITE_TAC [GSYM INT_FORALL_POS; INT_OF_NUM_MUL; INT_OF_NUM_EQ; MULT_EQ_1];
  (int_le:int->int->bool) ((int_of_num:num->int)0)
  ((int_abs:int->int) (x:int))
  ==> (!(b:int).
           (int_le:int->int->bool) ((int_of_num:num->int)0) (b:int)
           ==> ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
                (b:int) =
                (int_of_num:num->int)1) =
               ((int_abs:int->int) (x:int) = (int_of_num:num->int)1 /\
                (b:int) = (int_of_num:num->int)1)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "(int_abs:int->int) (x:int)"), (parse_term "a:int"))),2;
  !(b:int).
      (int_le:int->int->bool) ((int_of_num:num->int)0) (b:int)
      ==> ((int_mul:int->int->int) ((int_abs:int->int) (x:int)) (b:int) =
           (int_of_num:num->int)1) =
          ((int_abs:int->int) (x:int) = (int_of_num:num->int)1 /\
           (b:int) = (int_of_num:num->int)1) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "x:int") INT_ABS_POS)),3;
  (int_le:int->int->bool) ((int_of_num:num->int)0)
  ((int_abs:int->int) (y:int))
  ==> ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
       ((int_abs:int->int) (y:int)) =
       (int_of_num:num->int)1) =
      ((int_abs:int->int) (x:int) = (int_of_num:num->int)1 /\
       (int_abs:int->int) (y:int) = (int_of_num:num->int)1) [5]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "(int_abs:int->int) (y:int)"), (parse_term "b:int"))),4;
  ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
   ((int_abs:int->int) (y:int)) =
   (int_of_num:num->int)1) =
  ((int_abs:int->int) (x:int) = (int_of_num:num->int)1 /\
   (int_abs:int->int) (y:int) = (int_of_num:num->int)1) [6]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "y:int") INT_ABS_POS)),5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ABS_MUL]),6;
|miz}));;

let INT_WOP = Miz3_inline.prove
 (`(?x. &0 <= x /\ P x) <=>
   (?x. &0 <= x /\ P x /\ !y. &0 <= y /\ P y ==> x <= y)`,
  ("@binding:int.ml:761:4:INT_WOP:0", {miz|parameter P be int->bool;
(?(x:int).
     (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
     (P:int->bool) (x:int)) =
(?(x:int).
     (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
     (P:int->bool) (x:int) /\
     (!(y:int).
          (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
          (P:int->bool) (y:int)
          ==> (int_le:int->int->bool) (x:int) (y:int))) [1]
proof
  (?(n:num).
       (P:int->bool) ((int_of_num:num->int)(n:num)) /\
       (!(m:num).
            (m:num) < (n:num)
            ==> ~(P:int->bool) ((int_of_num:num->int)(m:num)))) =
  (?(n:num).
       (P:int->bool) ((int_of_num:num->int)(n:num)) /\
       (!(n':num).
            (P:int->bool) ((int_of_num:num->int)(n':num))
            ==> (n:num) <= (n':num))) [2]
    by REWRITE_TAC [GSYM NOT_LE; CONTRAPOS_THM];
  (?(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) =
  (?(n:num).
       (P:int->bool) ((int_of_num:num->int)(n:num)) /\
       (!(n':num).
            (P:int->bool) ((int_of_num:num->int)(n':num))
            ==> (n:num) <= (n':num))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [num_WOP]),2;
  ~(!(n:num). ~(P:int->bool) ((int_of_num:num->int)(n:num))) =
  ~(!(n:num).
        ~((P:int->bool) ((int_of_num:num->int)(n:num)) /\
          (!(n':num).
               (P:int->bool) ((int_of_num:num->int)(n':num))
               ==> (n:num) <= (n':num)))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_FORALL_THM]),3;
  ~(!(x:int).
        (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
        ==> ~(P:int->bool) (x:int)) =
  ~(!(x:int).
        (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
        ==> ~((P:int->bool) (x:int) /\
              (!(y:int).
                   (int_le:int->int->bool) ((int_of_num:num->int)0)
                   (y:int) /\
                   (P:int->bool) (y:int)
                   ==> (int_le:int->int->bool) (x:int) (y:int)))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; GSYM INT_FORALL_POS; INT_OF_NUM_LE]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [MESON [] (parse_term "(?x. P x /\\ Q x) <=> ~(!x. P x ==> ~Q x)")]),5;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Archimedian property for the integers.                                    *)
(* ------------------------------------------------------------------------- *)

let INT_ARCH = Miz3_inline.prove
 (`!x d. ~(d = &0) ==> ?c. x < c * d`,
  ("@binding:int.ml:773:4:INT_ARCH:0", {miz|!(x:int) (d:int).
    ~((d:int) = (int_of_num:num->int)0)
    ==> (?(c:int).
             (int_lt:int->int->bool) (x:int)
             ((int_mul:int->int->int) (c:int) (d:int))) [1]
proof
  !(n:num). ?(n':num). (n:num) <= (n':num) [2] by MESON_TAC [LE_REFL];
  !(x:int).
      (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
      ==> (?(n:num).
               (int_le:int->int->bool) (x:int)
               ((int_of_num:num->int)(n:num))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_FORALL_POS; INT_OF_NUM_LE]),2;
  (!(x:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
       ==> (?(n:num).
                (int_le:int->int->bool) (x:int)
                ((int_of_num:num->int)(n:num))))
  ==> (!(x:int) (d:int).
           ~((d:int) = (int_of_num:num->int)0)
           ==> (?(c:int).
                    (int_lt:int->int->bool) (x:int)
                    ((int_mul:int->int->int) (c:int) (d:int)))) [4]
  proof
    assume !(x:int).
               (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
               ==> (?(n:num).
                        (int_le:int->int->bool) (x:int)
                        ((int_of_num:num->int)(n:num))) [5];
    !(x:int).
        ?(n:num).
            (int_le:int->int->bool) (x:int)
            ((int_of_num:num->int)(n:num)) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [INT_LE_TOTAL]),5;
    (!(x:int).
         ?(n:num).
             (int_le:int->int->bool) (x:int)
             ((int_of_num:num->int)(n:num)))
    ==> (!(x:int) (d:int).
             ~((d:int) = (int_of_num:num->int)0)
             ==> (?(c:int).
                      (int_lt:int->int->bool) (x:int)
                      ((int_mul:int->int->int) (c:int) (d:int)))) [7]
    proof
      assume !(x:int).
                 ?(n:num).
                     (int_le:int->int->bool) (x:int)
                     ((int_of_num:num->int)(n:num)) [8];
      !(x:int) (d:int).
          (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
          ==> (?(c:int).
                   (int_lt:int->int->bool) (x:int)
                   ((int_mul:int->int->int) (c:int) (d:int))) [9]
      proof
        let x d be int;
        (int_le:int->int->bool) ((int_of_num:num->int)1) (d:int)
        ==> (?(c:int).
                 (int_le:int->int->bool)
                 ((int_add:int->int->int) (x:int)
                 ((int_of_num:num->int)1))
                 ((int_mul:int->int->int) (c:int) (d:int))) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [INT_POS;
  INT_LE_LMUL;
  INT_ARITH
    (parse_term
       "(int_le:int->int->bool)\n((int_add:int->int->int) (x:int) ((int_of_num:num->int)1))\n((int_of_num:num->int)(n:num)) /\\\n(int_le:int->int->bool)\n((int_mul:int->int->int) ((int_of_num:num->int)(n:num))\n((int_of_num:num->int)1))\n((int_mul:int->int->int) ((int_of_num:num->int)(n:num)) (d:int))\n==> (int_le:int->int->bool)\n    ((int_add:int->int->int) (x:int) ((int_of_num:num->int)1))\n    ((int_mul:int->int->int) ((int_of_num:num->int)(n:num)) (d:int))")]),5,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INT_LT_DISCRETE; INT_ADD_LID]),5,8,10;
      (!(x:int) (d:int).
           (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
           ==> (?(c:int).
                    (int_lt:int->int->bool) (x:int)
                    ((int_mul:int->int->int) (c:int) (d:int))))
      ==> (!(x:int) (d:int).
               ~((d:int) = (int_of_num:num->int)0)
               ==> (?(c:int).
                        (int_lt:int->int->bool) (x:int)
                        ((int_mul:int->int->int) (c:int) (d:int)))) [11]
      proof
        assume !(x:int) (d:int).
                   (int_lt:int->int->bool) ((int_of_num:num->int)0)
                   (d:int)
                   ==> (?(c:int).
                            (int_lt:int->int->bool) (x:int)
                            ((int_mul:int->int->int) (c:int) (d:int))) [12];
        !(x:int) (d:int).
            ~((d:int) = (int_of_num:num->int)0)
            ==> (?(c:int).
                     (int_lt:int->int->bool) (x:int)
                     ((int_mul:int->int->int) (c:int) (d:int))) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [INT_ARITH
     (parse_term
        "(int_mul:int->int->int) ((int_neg:int->int) (x:int)) (y:int) =\n(int_mul:int->int->int) (x:int) ((int_neg:int->int) (y:int))");
  INT_ARITH
    (parse_term
       "~((d:int) = (int_of_num:num->int)0)\n==> (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int) \\/\n    (int_lt:int->int->bool) ((int_of_num:num->int)0)\n    ((int_neg:int->int) (d:int))")]),5,8,12;
        (!(x:int) (d:int).
             ~((d:int) = (int_of_num:num->int)0)
             ==> (?(c:int).
                      (int_lt:int->int->bool) (x:int)
                      ((int_mul:int->int->int) (c:int) (d:int))))
        ==> (!(x:int) (d:int).
                 ~((d:int) = (int_of_num:num->int)0)
                 ==> (?(c:int).
                          (int_lt:int->int->bool) (x:int)
                          ((int_mul:int->int->int) (c:int) (d:int)))) [14]
        proof
          assume !(x:int) (d:int).
                     ~((d:int) = (int_of_num:num->int)0)
                     ==> (?(c:int).
                              (int_lt:int->int->bool) (x:int)
                              ((int_mul:int->int->int) (c:int) (d:int))) [15];
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),5,8,12,15,15;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),5,8,12,13;
      !(x:int) (d:int).
          ~((d:int) = (int_of_num:num->int)0)
          ==> (?(c:int).
                   (int_lt:int->int->bool) (x:int)
                   ((int_mul:int->int->int) (c:int) (d:int))) [16] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!(x:int) (d:int).\n    (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)\n    ==> (?(c:int).\n             (int_lt:int->int->bool) (x:int)\n             ((int_mul:int->int->int) (c:int) (d:int)))")
  ASSUME_TAC),5,8,9,11;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),5,8,16;
    !(x:int) (d:int).
        ~((d:int) = (int_of_num:num->int)0)
        ==> (?(c:int).
                 (int_lt:int->int->bool) (x:int)
                 ((int_mul:int->int->int) (c:int) (d:int))) [17] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "!(x:int).\n    ?(n:num). (int_le:int->int->bool) (x:int) ((int_of_num:num->int)(n:num))")
  ASSUME_TAC),5,6,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),5,17;
qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "!(x:int).\n    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)\n    ==> (?(n:num).\n             (int_le:int->int->bool) (x:int) ((int_of_num:num->int)(n:num)))")
  ASSUME_TAC),3,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definitions of ("Euclidean") integer division and remainder.              *)
(* ------------------------------------------------------------------------- *)

let INT_DIVMOD_EXIST_0 = Miz3_inline.prove
 (`!m n:int. ?q r. if n = &0 then q = &0 /\ r = m
                   else &0 <= r /\ r < abs(n) /\ m = q * n + r`,
  ("@binding:int.ml:796:4:INT_DIVMOD_EXIST_0:0", {miz|!(m:int) (n:int).
    ?(q:int) (r:int).
        if (n:int) = (int_of_num:num->int)0
        then (q:int) = (int_of_num:num->int)0 /\ (r:int) = (m:int)
        else (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
             (int_lt:int->int->bool) (r:int)
             ((int_abs:int->int) (n:int)) /\
             (m:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (q:int) (n:int))
             (r:int) [1]
proof
  let m n be int;
  (n:int) = (int_of_num:num->int)0
  ==> (?(q:int) (r:int).
           if (n:int) = (int_of_num:num->int)0
           then (q:int) = (int_of_num:num->int)0 /\ (r:int) = (m:int)
           else (int_le:int->int->bool) ((int_of_num:num->int)0)
                (r:int) /\
                (int_lt:int->int->bool) (r:int)
                ((int_abs:int->int) (n:int)) /\
                (m:int) =
                (int_add:int->int->int)
                ((int_mul:int->int->int) (q:int) (n:int))
                (r:int)) [2]
  proof
    assume (n:int) = (int_of_num:num->int)0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [RIGHT_EXISTS_AND_THM; EXISTS_REFL]),3;
  ~((n:int) = (int_of_num:num->int)0)
  ==> (?(q:int) (r:int).
           if (n:int) = (int_of_num:num->int)0
           then (q:int) = (int_of_num:num->int)0 /\ (r:int) = (m:int)
           else (int_le:int->int->bool) ((int_of_num:num->int)0)
                (r:int) /\
                (int_lt:int->int->bool) (r:int)
                ((int_abs:int->int) (n:int)) /\
                (m:int) =
                (int_add:int->int->int)
                ((int_mul:int->int->int) (q:int) (n:int))
                (r:int)) [4]
  proof
    assume ~((n:int) = (int_of_num:num->int)0) [5];
    !(s:int).
        (int_lt:int->int->bool) ((int_neg:int->int) (m:int))
        ((int_mul:int->int->int) (s:int) (n:int))
        ==> (?(r:int).
                 (int_le:int->int->bool) ((int_of_num:num->int)0)
                 (r:int) /\
                 (?(q:int).
                      (m:int) =
                      (int_add:int->int->int)
                      ((int_mul:int->int->int) (n:int) (q:int))
                      (r:int))) [6]
    proof
      let s be int;
      assume (int_lt:int->int->bool) ((int_neg:int->int) (m:int))
             ((int_mul:int->int->int) (s:int) (n:int)) [7];
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_add:int->int->int) (m:int)
      ((int_mul:int->int->int) (s:int) (n:int))) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_INT_ARITH_TAC),5,7;
      (m:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int) (n:int) ((int_neg:int->int) (s:int)))
      ((int_add:int->int->int) (m:int)
      ((int_mul:int->int->int) (s:int) (n:int))) [9]
        by MIZ3_HOL_CONTEXT [""; ""] (INT_ARITH_TAC),5,7;
      ?(q:int).
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (n:int) (q:int))
          ((int_add:int->int->int) (m:int)
          ((int_mul:int->int->int) (s:int) (n:int))) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "--s:int")),5,7,9;
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_add:int->int->int) (m:int)
      ((int_mul:int->int->int) (s:int) (n:int))) /\
      (?(q:int).
           (m:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (n:int) (q:int))
           ((int_add:int->int->int) (m:int)
           ((int_mul:int->int->int) (s:int) (n:int)))) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),5,7,8,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "m + s * n:int")),5,7,11;
    (?(c:int).
         (int_lt:int->int->bool) ((int_neg:int->int) (m:int))
         ((int_mul:int->int->int) (c:int) (n:int)))
    ==> (?(r:int).
             (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
             (?(q:int).
                  (m:int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (n:int) (q:int))
                  (r:int))) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "s:int"))),5,6;
    ?(r:int).
        (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
        (?(q:int).
             (m:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (n:int) (q:int))
             (r:int)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "--m:int"))) (MATCH_MP INT_ARCH))),5,12;
    !(r:int).
        (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
        (?(q:int).
             (m:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (n:int) (q:int))
             (r:int)) /\
        (!(y:int).
             (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
             (?(q:int).
                  (m:int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (n:int) (q:int))
                  (y:int))
             ==> (int_le:int->int->bool) (r:int) (y:int))
        ==> (?(q:int).
                 (int_le:int->int->bool) ((int_of_num:num->int)0)
                 (r:int) /\
                 (int_lt:int->int->bool) (r:int)
                 ((int_abs:int->int) (n:int)) /\
                 (m:int) =
                 (int_add:int->int->int)
                 ((int_mul:int->int->int) (q:int) (n:int))
                 (r:int)) [14]
    proof
      let r be int;
      !(q:int).
          (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (n:int) (q:int))
          (r:int) /\
          (!(y:int).
               (?(q':int).
                    (int_le:int->int->bool) ((int_of_num:num->int)0)
                    (y:int) /\
                    (m:int) =
                    (int_add:int->int->int)
                    ((int_mul:int->int->int) (n:int) (q':int))
                    (y:int))
               ==> (int_le:int->int->bool) (r:int) (y:int))
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
              (int_lt:int->int->bool) (r:int)
              ((int_abs:int->int) (n:int)) /\
              (m:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) (q:int) (n:int))
              (r:int) [15]
      proof
        let q be int;
        (!(y:int).
             (?(q':int).
                  (int_le:int->int->bool) ((int_of_num:num->int)0)
                  (y:int) /\
                  (m:int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (n:int) (q':int))
                  (y:int))
             ==> (int_le:int->int->bool) (r:int) (y:int))
        ==> (m:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int) (n:int) (q:int))
            (r:int)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
            (int_lt:int->int->bool) (r:int)
            ((int_abs:int->int) (n:int)) /\
            (m:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int) (q:int) (n:int))
            (r:int) [16]
        proof
          assume !(y:int).
                     (?(q:int).
                          (int_le:int->int->bool)
                          ((int_of_num:num->int)0)
                          (y:int) /\
                          (m:int) =
                          (int_add:int->int->int)
                          ((int_mul:int->int->int) (n:int) (q:int))
                          (y:int))
                     ==> (int_le:int->int->bool) (r:int) (y:int) [17];
          assume (m:int) =
                 (int_add:int->int->int)
                 ((int_mul:int->int->int) (n:int) (q:int))
                 (r:int) [18];
          assume (int_le:int->int->bool) ((int_of_num:num->int)0)
                 (r:int) [19];
          ((int_le:int->int->bool) ((int_of_num:num->int)0)
           ((int_sub:int->int->int) (r:int)
           ((int_abs:int->int) (n:int))) /\
           (m:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (if (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
            then (int_add:int->int->int) (q:int)
                 ((int_of_num:num->int)1)
            else (int_sub:int->int->int) (q:int)
                 ((int_of_num:num->int)1)))
           ((int_sub:int->int->int) (r:int)
           ((int_abs:int->int) (n:int)))
           ==> (int_le:int->int->bool) (r:int)
               ((int_sub:int->int->int) (r:int)
               ((int_abs:int->int) (n:int))))
          ==> (int_lt:int->int->bool) (r:int)
              ((int_abs:int->int) (n:int)) /\
              (int_add:int->int->int)
              ((int_mul:int->int->int) (n:int) (q:int))
              (r:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) (q:int) (n:int))
              (r:int) [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),5,19,18;
          (!(q':int).
               (int_le:int->int->bool) ((int_of_num:num->int)0)
               ((int_sub:int->int->int) (r:int)
               ((int_abs:int->int) (n:int))) /\
               (m:int) =
               (int_add:int->int->int)
               ((int_mul:int->int->int) (n:int) (q':int))
               ((int_sub:int->int->int) (r:int)
               ((int_abs:int->int) (n:int)))
               ==> (int_le:int->int->bool) (r:int)
                   ((int_sub:int->int->int) (r:int)
                   ((int_abs:int->int) (n:int))))
          ==> (int_lt:int->int->bool) (r:int)
              ((int_abs:int->int) (n:int)) /\
              (int_add:int->int->int)
              ((int_mul:int->int->int) (n:int) (q:int))
              (r:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) (q:int) (n:int))
              (r:int) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC
        (parse_term
           "if (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)\n then (int_add:int->int->int) (q:int) ((int_of_num:num->int)1)\n else (int_sub:int->int->int) (q:int) ((int_of_num:num->int)1)")))),5,19,18,20;
          ((?(q':int).
                (int_le:int->int->bool) ((int_of_num:num->int)0)
                ((int_sub:int->int->int) (r:int)
                ((int_abs:int->int) (n:int))) /\
                (m:int) =
                (int_add:int->int->int)
                ((int_mul:int->int->int) (n:int) (q':int))
                ((int_sub:int->int->int) (r:int)
                ((int_abs:int->int) (n:int))))
           ==> (int_le:int->int->bool) (r:int)
               ((int_sub:int->int->int) (r:int)
               ((int_abs:int->int) (n:int))))
          ==> (int_lt:int->int->bool) (r:int)
              ((int_abs:int->int) (n:int)) /\
              (int_add:int->int->int)
              ((int_mul:int->int->int) (n:int) (q:int))
              (r:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) (q:int) (n:int))
              (r:int) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),5,19,18,21;
          (int_lt:int->int->bool) (r:int) ((int_abs:int->int) (n:int)) /\
          (int_add:int->int->int)
          ((int_mul:int->int->int) (n:int) (q:int))
          (r:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (q:int) (n:int))
          (r:int) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPEC
        (parse_term
           "(int_sub:int->int->int) (r:int) ((int_abs:int->int) (n:int))")))),5,19,18,17,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,19,18,17,23;
      qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),5,16;
      (?(q:int).
           (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
           (m:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (n:int) (q:int))
           (r:int) /\
           (!(y:int).
                (?(q':int).
                     (int_le:int->int->bool) ((int_of_num:num->int)0)
                     (y:int) /\
                     (m:int) =
                     (int_add:int->int->int)
                     ((int_mul:int->int->int) (n:int) (q':int))
                     (y:int))
                ==> (int_le:int->int->bool) (r:int) (y:int)))
      ==> (?(q:int).
               (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
               (int_lt:int->int->bool) (r:int)
               ((int_abs:int->int) (n:int)) /\
               (m:int) =
               (int_add:int->int->int)
               ((int_mul:int->int->int) (q:int) (n:int))
               (r:int)) [24]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),5,15;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM]),5,24;
    (?(r:int).
         (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
         (?(q:int).
              (m:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) (n:int) (q:int))
              (r:int)) /\
         (!(y:int).
              (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
              (?(q:int).
                   (m:int) =
                   (int_add:int->int->int)
                   ((int_mul:int->int->int) (n:int) (q:int))
                   (y:int))
              ==> (int_le:int->int->bool) (r:int) (y:int)))
    ==> (?(r:int) (q:int).
             (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
             (int_lt:int->int->bool) (r:int)
             ((int_abs:int->int) (n:int)) /\
             (m:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (q:int) (n:int))
             (r:int)) [25]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),5,14;
    (?(r:int).
         (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
         (?(q:int).
              (m:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) (n:int) (q:int))
              (r:int)))
    ==> (?(r:int) (q:int).
             (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
             (int_lt:int->int->bool) (r:int)
             ((int_abs:int->int) (n:int)) /\
             (m:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (q:int) (n:int))
             (r:int)) [26]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [INT_WOP]),5,25;
    ?(r:int) (q:int).
        (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
        (int_lt:int->int->bool) (r:int) ((int_abs:int->int) (n:int)) /\
        (m:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) (q:int) (n:int))
        (r:int) [27]
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "?r. &0 <= r /\\ ?q:int. m = n * q + r") MP_TAC),5,13,26;
    ?(q:int) (r:int).
        (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
        (int_lt:int->int->bool) (r:int) ((int_abs:int->int) (n:int)) /\
        (m:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) (q:int) (n:int))
        (r:int) [28]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC I [SWAP_EXISTS_THM]),5,27;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [RIGHT_EXISTS_AND_THM; EXISTS_REFL]),5,28;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "(n:int) = (int_of_num:num->int)0")),2,4;
|miz}));;

parse_as_infix("div",(22,"left"));;
parse_as_infix("rem",(22,"left"));;

let INT_DIVISION_0 =  new_specification ["div"; "rem"]
  (REWRITE_RULE[SKOLEM_THM] INT_DIVMOD_EXIST_0);;

let INT_DIVISION = Miz3_inline.prove
 (`!m n. ~(n = &0)
         ==> m = m div n * n + m rem n /\ &0 <= m rem n /\ m rem n < abs n`,
  ("@binding:int.ml:822:4:INT_DIVISION:0", {miz|!(m:int) (n:int).
    ~((n:int) = (int_of_num:num->int)0)
    ==> (m:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
        ((m:int) rem (n:int)) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((m:int) rem (n:int)) /\
        (int_lt:int->int->bool) ((m:int) rem (n:int))
        ((int_abs:int->int) (n:int)) [1] by MESON_TAC [INT_DIVISION_0];
|miz}));;

let INT_DIVISION_SIMP = Miz3_inline.prove
 (`!m n. m div n * n + m rem n = m`,
  ("@binding:int.ml:827:4:INT_DIVISION_SIMP:0", {miz|!(m:int) (n:int).
    (int_add:int->int->int)
    ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
    ((m:int) rem (n:int)) =
    (m:int) [1]
proof
  !(n:int) (m:int).
      (if (n:int) = (int_of_num:num->int)0
       then (m:int) div (n:int) = (int_of_num:num->int)0 /\
            (m:int) rem (n:int) = (m:int)
       else (int_le:int->int->bool) ((int_of_num:num->int)0)
            ((m:int) rem (n:int)) /\
            (int_lt:int->int->bool) ((m:int) rem (n:int))
            ((int_abs:int->int) (n:int)) /\
            (m:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
            ((m:int) rem (n:int)))
      ==> (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
          ((m:int) rem (n:int)) =
          (m:int) [2]
  proof
    let n m be int;
    (n:int) = (int_of_num:num->int)0
    ==> (m:int) div (n:int) = (int_of_num:num->int)0 /\
        (m:int) rem (n:int) = (m:int)
    ==> (int_add:int->int->int)
        ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
        ((m:int) rem (n:int)) =
        (m:int) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
      (m:int) div (int_of_num:num->int)0 = (int_of_num:num->int)0 /\
      (m:int) rem (int_of_num:num->int)0 = (m:int)
      ==> (int_add:int->int->int)
          ((int_mul:int->int->int) ((int_of_num:num->int)0)
          ((int_of_num:num->int)0))
          (m:int) =
          (m:int) [5] by MIZ3_HOL_CONTEXT [""] (CONV_TAC INT_ARITH),4;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC []),4,5;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((m:int) rem (n:int)) /\
        (int_lt:int->int->bool) ((m:int) rem (n:int))
        ((int_abs:int->int) (n:int)) /\
        (m:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
        ((m:int) rem (n:int))
    ==> (int_add:int->int->int)
        ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
        ((m:int) rem (n:int)) =
        (m:int) [6]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [7];
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((m:int) rem (n:int)) /\
      (int_lt:int->int->bool) ((m:int) rem (n:int))
      ((int_abs:int->int) (n:int)) /\
      (m:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
      ((m:int) rem (n:int))
      ==> (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
          ((m:int) rem (n:int)) =
          (m:int) [8] by MIZ3_HOL_CONTEXT [""] (CONV_TAC INT_ARITH),7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC []),7,8;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,6;
  (!(m:int) (n:int).
       if (n:int) = (int_of_num:num->int)0
       then (m:int) div (n:int) = (int_of_num:num->int)0 /\
            (m:int) rem (n:int) = (m:int)
       else (int_le:int->int->bool) ((int_of_num:num->int)0)
            ((m:int) rem (n:int)) /\
            (int_lt:int->int->bool) ((m:int) rem (n:int))
            ((int_abs:int->int) (n:int)) /\
            (m:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
            ((m:int) rem (n:int)))
  ==> (!(m:int) (n:int).
           (int_add:int->int->int)
           ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
           ((m:int) rem (n:int)) =
           (m:int)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC INT_DIVISION_0),9;
|miz}));;

let INT_REM_POS = Miz3_inline.prove
 (`!a b. ~(b = &0) ==> &0 <= a rem b`,
  ("@binding:int.ml:832:4:INT_REM_POS:0", {miz|!(a:int) (b:int).
    ~((b:int) = (int_of_num:num->int)0)
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((a:int) rem (b:int)) [1] by MESON_TAC [INT_DIVISION];
|miz}));;

let INT_DIV_0 = Miz3_inline.prove
 (`!m. m div &0 = &0`,
  ("@binding:int.ml:836:4:INT_DIV_0:0", {miz|!(m:int). (m:int) div (int_of_num:num->int)0 = (int_of_num:num->int)0 [1] by MESON_TAC [INT_DIVISION_0];
|miz}));;

let INT_REM_0 = Miz3_inline.prove
 (`!m. m rem &0 = m`,
  ("@binding:int.ml:840:4:INT_REM_0:0", {miz|!(m:int). (m:int) rem (int_of_num:num->int)0 = (m:int) [1] by MESON_TAC [INT_DIVISION_0];
|miz}));;

let INT_REM_POS_EQ = Miz3_inline.prove
 (`!m n. &0 <= m rem n <=> n = &0 ==> &0 <= m`,
  ("@binding:int.ml:844:4:INT_REM_POS_EQ:0", {miz|!(m:int) (n:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((m:int) rem (n:int)) =
    ((n:int) = (int_of_num:num->int)0
     ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) [1]
proof
  !(n:int) (m:int).
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((m:int) rem (n:int)) =
      ((n:int) = (int_of_num:num->int)0
       ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) [2]
  proof
    let n m be int;
    (n:int) = (int_of_num:num->int)0
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((m:int) rem (n:int)) =
        ((n:int) = (int_of_num:num->int)0
         ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [INT_REM_0; INT_REM_POS]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((m:int) rem (n:int)) =
        ((n:int) = (int_of_num:num->int)0
         ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [INT_REM_0; INT_REM_POS]),6;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INT_REM_DIV = Miz3_inline.prove
 (`!m n. m rem n = m - m div n * n`,
  ("@binding:int.ml:849:4:INT_REM_DIV:0", {miz|!(m:int) (n:int).
    (m:int) rem (n:int) =
    (int_sub:int->int->int) (m:int)
    ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int)) [1]
proof
  !(m:int) (n:int).
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
      ((m:int) rem (n:int)) =
      (m:int) [2] by REWRITE_TAC [INT_DIVISION_SIMP];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ARITH (parse_term "a:int = b - c <=> c + a = b")]),2;
|miz}));;

let INT_LT_REM = Miz3_inline.prove
 (`!x n. &0 < n ==> x rem n < n`,
  ("@binding:int.ml:854:4:INT_LT_REM:0", {miz|!(x:int) (n:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
    ==> (int_lt:int->int->bool) ((x:int) rem (n:int)) (n:int) [1] by MESON_TAC
  [INT_DIVISION;
  INT_LT_REFL;
  INT_ARITH (parse_term "&0:int < n ==> abs n = n")];
|miz}));;

let INT_LT_REM_EQ = Miz3_inline.prove
 (`!m n. m rem n < n <=> &0 < n \/ n = &0 /\ m < &0`,
  ("@binding:int.ml:858:4:INT_LT_REM_EQ:0", {miz|!(m:int) (n:int).
    (int_lt:int->int->bool) ((m:int) rem (n:int)) (n:int) =
    ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int) \/
     (n:int) = (int_of_num:num->int)0 /\
     (int_lt:int->int->bool) (m:int) ((int_of_num:num->int)0)) [1]
proof
  !(n:int) (m:int).
      (int_lt:int->int->bool) ((m:int) rem (n:int)) (n:int) =
      ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int) \/
       (n:int) = (int_of_num:num->int)0 /\
       (int_lt:int->int->bool) (m:int) ((int_of_num:num->int)0)) [2]
  proof
    let n m be int;
    (n:int) = (int_of_num:num->int)0
    ==> (int_lt:int->int->bool) ((m:int) rem (n:int)) (n:int) =
        ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int) \/
         (n:int) = (int_of_num:num->int)0 /\
         (int_lt:int->int->bool) (m:int) ((int_of_num:num->int)0)) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [INT_REM_0; INT_LT_REFL]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (int_lt:int->int->bool) ((m:int) rem (n:int)) (n:int) =
        ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int) \/
         (n:int) = (int_of_num:num->int)0 /\
         (int_lt:int->int->bool) (m:int) ((int_of_num:num->int)0)) [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((m:int) rem (n:int)) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [INT_REM_POS]),6;
      (int_lt:int->int->bool) ((m:int) rem (n:int)) (n:int)
      ==> (int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] INT_LET_TRANS)),6,7;
      (int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
      ==> (int_lt:int->int->bool) ((m:int) rem (n:int)) (n:int) [9]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [INT_LT_REM]),6;
      (int_lt:int->int->bool) ((m:int) rem (n:int)) (n:int) =
      (int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int) [10]
        by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),6,8,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INT_REM_0; INT_LT_REFL]),6,10;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Arithmetic operations on integers. Essentially a clone of stuff for reals *)
(* in the file "calc_int.ml", except for div and rem, which are more like N. *)
(* ------------------------------------------------------------------------- *)

let INT_LE_CONV,INT_LT_CONV,INT_GE_CONV,INT_GT_CONV,INT_EQ_CONV =
  let tth =
    TAUT `(F /\ F <=> F) /\ (F /\ T <=> F) /\
          (T /\ F <=> F) /\ (T /\ T <=> T)` in
  let nth = TAUT `(~T <=> F) /\ (~F <=> T)` in
  let NUM2_EQ_CONV = BINOP_CONV NUM_EQ_CONV THENC GEN_REWRITE_CONV I [tth] in
  let NUM2_NE_CONV =
    RAND_CONV NUM2_EQ_CONV THENC
    GEN_REWRITE_CONV I [nth] in
  let [pth_le1; pth_le2a; pth_le2b; pth_le3] = (CONJUNCTS o prove)
   (`(--(&m) <= &n <=> T) /\
     (&m <= &n <=> m <= n) /\
     (--(&m) <= --(&n) <=> n <= m) /\
     (&m <= --(&n) <=> (m = 0) /\ (n = 0))`,
    REWRITE_TAC[INT_LE_NEG2] THEN
    REWRITE_TAC[INT_LE_LNEG; INT_LE_RNEG] THEN
    REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_LE; LE_0] THEN
    REWRITE_TAC[LE; ADD_EQ_0]) in
  let INT_LE_CONV = FIRST_CONV
   [GEN_REWRITE_CONV I [pth_le1];
    GEN_REWRITE_CONV I [pth_le2a; pth_le2b] THENC NUM_LE_CONV;
    GEN_REWRITE_CONV I [pth_le3] THENC NUM2_EQ_CONV] in
  let [pth_lt1; pth_lt2a; pth_lt2b; pth_lt3] = (CONJUNCTS o prove)
   (`(&m < --(&n) <=> F) /\
     (&m < &n <=> m < n) /\
     (--(&m) < --(&n) <=> n < m) /\
     (--(&m) < &n <=> ~((m = 0) /\ (n = 0)))`,
    REWRITE_TAC[pth_le1; pth_le2a; pth_le2b; pth_le3;
                GSYM NOT_LE; INT_LT] THEN
    CONV_TAC TAUT) in
  let INT_LT_CONV = FIRST_CONV
   [GEN_REWRITE_CONV I [pth_lt1];
    GEN_REWRITE_CONV I [pth_lt2a; pth_lt2b] THENC NUM_LT_CONV;
    GEN_REWRITE_CONV I [pth_lt3] THENC NUM2_NE_CONV] in
  let [pth_ge1; pth_ge2a; pth_ge2b; pth_ge3] = (CONJUNCTS o prove)
   (`(&m >= --(&n) <=> T) /\
     (&m >= &n <=> n <= m) /\
     (--(&m) >= --(&n) <=> m <= n) /\
     (--(&m) >= &n <=> (m = 0) /\ (n = 0))`,
    REWRITE_TAC[pth_le1; pth_le2a; pth_le2b; pth_le3; INT_GE] THEN
    CONV_TAC TAUT) in
  let INT_GE_CONV = FIRST_CONV
   [GEN_REWRITE_CONV I [pth_ge1];
    GEN_REWRITE_CONV I [pth_ge2a; pth_ge2b] THENC NUM_LE_CONV;
    GEN_REWRITE_CONV I [pth_ge3] THENC NUM2_EQ_CONV] in
  let [pth_gt1; pth_gt2a; pth_gt2b; pth_gt3] = (CONJUNCTS o prove)
   (`(--(&m) > &n <=> F) /\
     (&m > &n <=> n < m) /\
     (--(&m) > --(&n) <=> m < n) /\
     (&m > --(&n) <=> ~((m = 0) /\ (n = 0)))`,
    REWRITE_TAC[pth_lt1; pth_lt2a; pth_lt2b; pth_lt3; INT_GT] THEN
    CONV_TAC TAUT) in
  let INT_GT_CONV = FIRST_CONV
   [GEN_REWRITE_CONV I [pth_gt1];
    GEN_REWRITE_CONV I [pth_gt2a; pth_gt2b] THENC NUM_LT_CONV;
    GEN_REWRITE_CONV I [pth_gt3] THENC NUM2_NE_CONV] in
  let [pth_eq1a; pth_eq1b; pth_eq2a; pth_eq2b] = (CONJUNCTS o prove)
   (`((&m = &n) <=> (m = n)) /\
     ((--(&m) = --(&n)) <=> (m = n)) /\
     ((--(&m) = &n) <=> (m = 0) /\ (n = 0)) /\
     ((&m = --(&n)) <=> (m = 0) /\ (n = 0))`,
    REWRITE_TAC[GSYM INT_LE_ANTISYM; GSYM LE_ANTISYM] THEN
    REWRITE_TAC[pth_le1; pth_le2a; pth_le2b; pth_le3; LE; LE_0] THEN
    CONV_TAC TAUT) in
  let INT_EQ_CONV = FIRST_CONV
   [GEN_REWRITE_CONV I [pth_eq1a; pth_eq1b] THENC NUM_EQ_CONV;
    GEN_REWRITE_CONV I [pth_eq2a; pth_eq2b] THENC NUM2_EQ_CONV] in
  INT_LE_CONV,INT_LT_CONV,
  INT_GE_CONV,INT_GT_CONV,INT_EQ_CONV;;

let INT_NEG_CONV =
  let pth = Miz3_inline.prove
   (`(--(&0) = &0) /\
     (--(--(&x)) = &x)`,
    ("@binding:int.ml:942:12:__miz3_local_42603:0", {miz|parameter x be num;
(int_neg:int->int) ((int_of_num:num->int)0) = (int_of_num:num->int)0 /\
(int_neg:int->int) ((int_neg:int->int) ((int_of_num:num->int)(x:num))) =
(int_of_num:num->int)(x:num) [1] by REWRITE_TAC [INT_NEG_NEG; INT_NEG_0];
|miz})) in
  GEN_REWRITE_CONV I [pth];;

let INT_MUL_CONV =
  let pth0 = Miz3_inline.prove
   (`(&0 * &x = &0) /\
     (&0 * --(&x) = &0) /\
     (&x * &0 = &0) /\
     (--(&x) * &0 = &0)`,
    ("@binding:int.ml:949:13:__miz3_local_42762:0", {miz|parameter x be num;
(int_mul:int->int->int) ((int_of_num:num->int)0)
((int_of_num:num->int)(x:num)) =
(int_of_num:num->int)0 /\
(int_mul:int->int->int) ((int_of_num:num->int)0)
((int_neg:int->int) ((int_of_num:num->int)(x:num))) =
(int_of_num:num->int)0 /\
(int_mul:int->int->int) ((int_of_num:num->int)(x:num))
((int_of_num:num->int)0) =
(int_of_num:num->int)0 /\
(int_mul:int->int->int)
((int_neg:int->int) ((int_of_num:num->int)(x:num)))
((int_of_num:num->int)0) =
(int_of_num:num->int)0 [1] by REWRITE_TAC [INT_MUL_LZERO; INT_MUL_RZERO];
|miz}))
  and pth1,pth2 = (CONJ_PAIR o prove)
   (`((&m * &n = &(m * n)) /\
      (--(&m) * --(&n) = &(m * n))) /\
     ((--(&m) * &n = --(&(m * n))) /\
      (&m * --(&n) = --(&(m * n))))`,
    REWRITE_TAC[INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG] THEN
    REWRITE_TAC[INT_OF_NUM_MUL]) in
  FIRST_CONV
   [GEN_REWRITE_CONV I [pth0];
    GEN_REWRITE_CONV I [pth1] THENC RAND_CONV NUM_MULT_CONV;
    GEN_REWRITE_CONV I [pth2] THENC RAND_CONV(RAND_CONV NUM_MULT_CONV)];;

let INT_ADD_CONV =
  let neg_tm = `(--)` in
  let amp_tm = `&` in
  let add_tm = `(+)` in
  let dest = dest_binop `(+)` in
  let m_tm = `m:num` and n_tm = `n:num` in
  let pth0 = Miz3_inline.prove
   (`(--(&m) + &m = &0) /\
     (&m + --(&m) = &0)`,
    ("@binding:int.ml:973:13:__miz3_local_43554:0", {miz|parameter m be num;
(int_add:int->int->int)
((int_neg:int->int) ((int_of_num:num->int)(m:num)))
((int_of_num:num->int)(m:num)) =
(int_of_num:num->int)0 /\
(int_add:int->int->int) ((int_of_num:num->int)(m:num))
((int_neg:int->int) ((int_of_num:num->int)(m:num))) =
(int_of_num:num->int)0 [1] by REWRITE_TAC [INT_ADD_LINV; INT_ADD_RINV];
|miz})) in
  let [pth1; pth2; pth3; pth4; pth5; pth6] = (CONJUNCTS o prove)
   (`(--(&m) + --(&n) = --(&(m + n))) /\
     (--(&m) + &(m + n) = &n) /\
     (--(&(m + n)) + &m = --(&n)) /\
     (&(m + n) + --(&m) = &n) /\
     (&m + --(&(m + n)) = --(&n)) /\
     (&m + &n = &(m + n))`,
    REWRITE_TAC[GSYM INT_OF_NUM_ADD; INT_NEG_ADD] THEN
    REWRITE_TAC[INT_ADD_ASSOC; INT_ADD_LINV; INT_ADD_LID] THEN
    REWRITE_TAC[INT_ADD_RINV; INT_ADD_LID] THEN
    ONCE_REWRITE_TAC[INT_ADD_SYM] THEN
    REWRITE_TAC[INT_ADD_ASSOC; INT_ADD_LINV; INT_ADD_LID] THEN
    REWRITE_TAC[INT_ADD_RINV; INT_ADD_LID]) in
  GEN_REWRITE_CONV I [pth0] ORELSEC
  (fun tm ->
    try let l,r = dest tm in
        if not(is_intconst l) || not(is_intconst r) then failwith ""
        else if rator l = neg_tm then
          if rator r = neg_tm then
            let th1 = INST [rand(rand l),m_tm; rand(rand r),n_tm] pth1 in
            let tm1 = rand(rand(rand(concl th1))) in
            let th2 = AP_TERM neg_tm (AP_TERM amp_tm (NUM_ADD_CONV tm1)) in
            TRANS th1 th2
          else
            let m = rand(rand l) and n = rand r in
            let m' = dest_numeral m and n' = dest_numeral n in
            if m' <=/ n' then
              let p = mk_numeral (n' -/ m') in
              let th1 = INST [m,m_tm; p,n_tm] pth2 in
              let th2 = NUM_ADD_CONV (rand(rand(lhand(concl th1)))) in
              let th3 = AP_TERM (rator tm) (AP_TERM amp_tm (SYM th2)) in
              TRANS th3 th1
            else
              let p = mk_numeral (m' -/ n') in
              let th1 = INST [n,m_tm; p,n_tm] pth3 in
              let th2 = NUM_ADD_CONV (rand(rand(lhand(lhand(concl th1))))) in
              let th3 = AP_TERM neg_tm (AP_TERM amp_tm (SYM th2)) in
              let th4 = AP_THM (AP_TERM add_tm th3) (rand tm) in
              TRANS th4 th1
        else
          if rator r = neg_tm then
            let m = rand l and n = rand(rand r) in
            let m' = dest_numeral m and n' = dest_numeral n in
            if n' <=/ m' then
              let p = mk_numeral (m' -/ n') in
              let th1 = INST [n,m_tm; p,n_tm] pth4 in
              let th2 = NUM_ADD_CONV (rand(lhand(lhand(concl th1)))) in
              let th3 = AP_TERM add_tm (AP_TERM amp_tm (SYM th2)) in
              let th4 = AP_THM th3 (rand tm) in
              TRANS th4 th1
            else
             let p = mk_numeral (n' -/ m') in
             let th1 = INST [m,m_tm; p,n_tm] pth5 in
             let th2 = NUM_ADD_CONV (rand(rand(rand(lhand(concl th1))))) in
             let th3 = AP_TERM neg_tm (AP_TERM amp_tm (SYM th2)) in
             let th4 = AP_TERM (rator tm) th3 in
             TRANS th4 th1
          else
            let th1 = INST [rand l,m_tm; rand r,n_tm] pth6 in
            let tm1 = rand(rand(concl th1)) in
            let th2 = AP_TERM amp_tm (NUM_ADD_CONV tm1) in
            TRANS th1 th2
    with Failure _ -> failwith "INT_ADD_CONV");;

let INT_SUB_CONV =
  GEN_REWRITE_CONV I [INT_SUB] THENC
  TRY_CONV(RAND_CONV INT_NEG_CONV) THENC
  INT_ADD_CONV;;

let INT_POW_CONV =
  let pth1,pth2 = (CONJ_PAIR o prove)
   (`(&x pow n = &(x EXP n)) /\
     ((--(&x)) pow n = if EVEN n then &(x EXP n) else --(&(x EXP n)))`,
    REWRITE_TAC[INT_OF_NUM_POW; INT_POW_NEG]) in
  let tth = Miz3_inline.prove
   (`((if T then x:int else y) = x) /\ ((if F then x:int else y) = y)`,
    ("@binding:int.ml:1051:12:__miz3_local_46931:0", {miz|parameter x y be int;
(if (T:bool) then (x:int) else (y:int)) = (x:int) /\
(if (F:bool) then (x:int) else (y:int)) = (y:int) [1] by REWRITE_TAC [];
|miz})) in
  let neg_tm = `(--)` in
  (GEN_REWRITE_CONV I [pth1] THENC RAND_CONV NUM_EXP_CONV) ORELSEC
  (GEN_REWRITE_CONV I [pth2] THENC
   RATOR_CONV(RATOR_CONV(RAND_CONV NUM_EVEN_CONV)) THENC
   GEN_REWRITE_CONV I [tth] THENC
   (fun tm -> if rator tm = neg_tm then RAND_CONV(RAND_CONV NUM_EXP_CONV) tm
              else RAND_CONV NUM_EXP_CONV  tm));;

let INT_ABS_CONV =
  let pth = Miz3_inline.prove
   (`(abs(--(&x)) = &x) /\
     (abs(&x) = &x)`,
    ("@binding:int.ml:1063:12:__miz3_local_47408:0", {miz|parameter x be num;
(int_abs:int->int) ((int_neg:int->int) ((int_of_num:num->int)(x:num))) =
(int_of_num:num->int)(x:num) /\
(int_abs:int->int) ((int_of_num:num->int)(x:num)) =
(int_of_num:num->int)(x:num) [1] by REWRITE_TAC [INT_ABS_NEG; INT_ABS_NUM];
|miz})) in
  GEN_REWRITE_CONV I [pth];;

let INT_MAX_CONV =
  REWR_CONV INT_MAX THENC
  RATOR_CONV(RATOR_CONV(RAND_CONV INT_LE_CONV)) THENC
  GEN_REWRITE_CONV I [COND_CLAUSES];;

let INT_MIN_CONV =
  REWR_CONV INT_MIN THENC
  RATOR_CONV(RATOR_CONV(RAND_CONV INT_LE_CONV)) THENC
  GEN_REWRITE_CONV I [COND_CLAUSES];;

let INT_SGN_CONV =
  GEN_REWRITE_CONV I [INT_SGN] THENC
  RATOR_CONV(LAND_CONV INT_LT_CONV) THENC
  (GEN_REWRITE_CONV I [CONJUNCT1(SPEC_ALL COND_CLAUSES)] ORELSEC
   (GEN_REWRITE_CONV I [CONJUNCT2(SPEC_ALL COND_CLAUSES)] THENC
    RATOR_CONV(LAND_CONV INT_LT_CONV) THENC
    GEN_REWRITE_CONV I [COND_CLAUSES]));;

(* ------------------------------------------------------------------------- *)
(* Instantiate the normalizer.                                               *)
(* ------------------------------------------------------------------------- *)

let INT_POLY_CONV =
  let sth = Miz3_inline.prove
   (`(!x y z. x + (y + z) = (x + y) + z) /\
     (!x y. x + y = y + x) /\
     (!x. &0 + x = x) /\
     (!x y z. x * (y * z) = (x * y) * z) /\
     (!x y. x * y = y * x) /\
     (!x. &1 * x = x) /\
     (!x. &0 * x = &0) /\
     (!x y z. x * (y + z) = x * y + x * z) /\
     (!x. x pow 0 = &1) /\
     (!x n. x pow (SUC n) = x * x pow n)`,
    ("@binding:int.ml:1092:12:__miz3_local_48402:0", {miz|(!(x:int) (y:int) (z:int).
     (int_add:int->int->int) (x:int)
     ((int_add:int->int->int) (y:int) (z:int)) =
     (int_add:int->int->int) ((int_add:int->int->int) (x:int) (y:int))
     (z:int)) /\
(!(x:int) (y:int).
     (int_add:int->int->int) (x:int) (y:int) =
     (int_add:int->int->int) (y:int) (x:int)) /\
(!(x:int).
     (int_add:int->int->int) ((int_of_num:num->int)0) (x:int) = (x:int)) /\
(!(x:int) (y:int) (z:int).
     (int_mul:int->int->int) (x:int)
     ((int_mul:int->int->int) (y:int) (z:int)) =
     (int_mul:int->int->int) ((int_mul:int->int->int) (x:int) (y:int))
     (z:int)) /\
(!(x:int) (y:int).
     (int_mul:int->int->int) (x:int) (y:int) =
     (int_mul:int->int->int) (y:int) (x:int)) /\
(!(x:int).
     (int_mul:int->int->int) ((int_of_num:num->int)1) (x:int) = (x:int)) /\
(!(x:int).
     (int_mul:int->int->int) ((int_of_num:num->int)0) (x:int) =
     (int_of_num:num->int)0) /\
(!(x:int) (y:int) (z:int).
     (int_mul:int->int->int) (x:int)
     ((int_add:int->int->int) (y:int) (z:int)) =
     (int_add:int->int->int) ((int_mul:int->int->int) (x:int) (y:int))
     ((int_mul:int->int->int) (x:int) (z:int))) /\
(!(x:int). (int_pow:int->num->int) (x:int) 0 = (int_of_num:num->int)1) /\
(!(x:int) (n:num).
     (int_pow:int->num->int) (x:int) ((SUC:num->num) (n:num)) =
     (int_mul:int->int->int) (x:int)
     ((int_pow:int->num->int) (x:int) (n:num))) [1]
proof
  (!(x:int) (y:int) (z:int).
       (int_add:int->int->int) (x:int)
       ((int_add:int->int->int) (y:int) (z:int)) =
       (int_add:int->int->int)
       ((int_add:int->int->int) (x:int) (y:int))
       (z:int)) /\
  (!(x:int) (y:int).
       (int_add:int->int->int) (x:int) (y:int) =
       (int_add:int->int->int) (y:int) (x:int)) /\
  (!(x:int).
       (int_add:int->int->int) ((int_of_num:num->int)0) (x:int) =
       (x:int)) /\
  (!(x:int) (y:int) (z:int).
       (int_mul:int->int->int) (x:int)
       ((int_mul:int->int->int) (y:int) (z:int)) =
       (int_mul:int->int->int)
       ((int_mul:int->int->int) (x:int) (y:int))
       (z:int)) /\
  (!(x:int) (y:int).
       (int_mul:int->int->int) (x:int) (y:int) =
       (int_mul:int->int->int) (y:int) (x:int)) /\
  (!(x:int).
       (int_mul:int->int->int) ((int_of_num:num->int)1) (x:int) =
       (x:int)) /\
  (!(x:int).
       (int_mul:int->int->int) ((int_of_num:num->int)0) (x:int) =
       (int_of_num:num->int)0) /\
  (!(x:int) (y:int) (z:int).
       (int_mul:int->int->int) (x:int)
       ((int_add:int->int->int) (y:int) (z:int)) =
       (int_add:int->int->int)
       ((int_mul:int->int->int) (x:int) (y:int))
       ((int_mul:int->int->int) (x:int) (z:int))) [2] by INT_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_POW]),2;
|miz}))
  and rth = Miz3_inline.prove
   (`(!x. --x = --(&1) * x) /\
     (!x y. x - y = x + --(&1) * y)`,
    ("@binding:int.ml:1104:12:__miz3_local_48805:0", {miz|(!(x:int).
     (int_neg:int->int) (x:int) =
     (int_mul:int->int->int)
     ((int_neg:int->int) ((int_of_num:num->int)1))
     (x:int)) /\
(!(x:int) (y:int).
     (int_sub:int->int->int) (x:int) (y:int) =
     (int_add:int->int->int) (x:int)
     ((int_mul:int->int->int)
      ((int_neg:int->int) ((int_of_num:num->int)1))
     (y:int))) [1] by INT_ARITH_TAC;
|miz}))
  and is_semiring_constant = is_intconst
  and SEMIRING_ADD_CONV = INT_ADD_CONV
  and SEMIRING_MUL_CONV = INT_MUL_CONV
  and SEMIRING_POW_CONV = INT_POW_CONV in
  let _,_,_,_,_,INT_POLY_CONV =
    SEMIRING_NORMALIZERS_CONV sth rth
     (is_semiring_constant,
      SEMIRING_ADD_CONV,SEMIRING_MUL_CONV,SEMIRING_POW_CONV)
     (<) in
  INT_POLY_CONV;;

(* ------------------------------------------------------------------------- *)
(* Instantiate the ring and ideal procedures.                                *)
(* ------------------------------------------------------------------------- *)

let INT_RING,int_ideal_cofactors =
  let INT_INTEGRAL = prove
   (`(!x. &0 * x = &0) /\
     (!x y z. (x + y = x + z) <=> (y = z)) /\
     (!w x y z. (w * y + x * z = w * z + x * y) <=> (w = x) \/ (y = z))`,
    REWRITE_TAC[MULT_CLAUSES; EQ_ADD_LCANCEL] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ;
                GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
    ONCE_REWRITE_TAC[GSYM INT_SUB_0] THEN
    REWRITE_TAC[GSYM INT_ENTIRE] THEN INT_ARITH_TAC)
  and int_ty = `:int` in
  let pure,ideal =
  RING_AND_IDEAL_CONV
      (dest_intconst,mk_intconst,INT_EQ_CONV,
       `(--):int->int`,`(+):int->int->int`,`(-):int->int->int`,
       genvar bool_ty,`(*):int->int->int`,genvar bool_ty,
       `(pow):int->num->int`,
       INT_INTEGRAL,TRUTH,INT_POLY_CONV) in
  pure,
  (fun tms tm -> if forall (fun t -> type_of t = int_ty) (tm::tms)
                 then ideal tms tm
                 else failwith
                  "int_ideal_cofactors: not all terms have type :int");;

(* ------------------------------------------------------------------------- *)
(* Set up overloading so we can use same symbols for N, Z and even R.        *)
(* ------------------------------------------------------------------------- *)

make_overloadable "divides" `:A->A->bool`;;
make_overloadable "mod" `:A->A->A->bool`;;
make_overloadable "coprime" `:A#A->bool`;;
make_overloadable "gcd" `:A#A->A`;;
make_overloadable "lcm" `:A#A->A`;;

(* ------------------------------------------------------------------------- *)
(* The general notion of congruence: just syntax for equivalence relation.   *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("==",(10,"right"));;

let cong = new_definition
  `(x == y) (rel:A->A->bool) <=> rel x y`;;

(* ------------------------------------------------------------------------- *)
(* Get real moduli defined and out of the way first.                         *)
(* ------------------------------------------------------------------------- *)

let real_mod = new_definition
  `real_mod n (x:real) y = ?q. integer q /\ x - y = q * n`;;

overload_interface ("mod",`real_mod`);;

(* ------------------------------------------------------------------------- *)
(* Integer divisibility.                                                     *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("divides",(12,"right"));;
overload_interface("divides",`int_divides:int->int->bool`);;

let int_divides = new_definition
  `a divides b <=> ?x:int. b = a * x`;;

let INT_DIVIDES_LE = Miz3_inline.prove
 (`!x y:int. x divides y ==> abs(x) <= abs(y) \/ y = &0`,
  ("@binding:int.ml:1185:4:INT_DIVIDES_LE:0", {miz|!(x:int) (y:int).
    (int_divides:int->int->bool) (x:int) (y:int)
    ==> (int_le:int->int->bool) ((int_abs:int->int) (x:int))
        ((int_abs:int->int) (y:int)) \/
        (y:int) = (int_of_num:num->int)0 [1]
proof
  !(y:int) (x:int) (x':int).
      ~((x':int) = (int_of_num:num->int)0)
      ==> ~((x:int) = (int_of_num:num->int)0)
      ==> (y:int) = (int_mul:int->int->int) (x:int) (x':int)
      ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
          ((int_sub:int->int->int) ((int_abs:int->int) (x':int))
          ((int_of_num:num->int)1))) [2]
  proof
    let y x x' be int;
    assume ~((x':int) = (int_of_num:num->int)0) [3];
    assume ~((x:int) = (int_of_num:num->int)0) [4];
    assume (y:int) = (int_mul:int->int->int) (x:int) (x':int) [5];
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_abs:int->int) (x:int)) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_sub:int->int->int) ((int_abs:int->int) (x':int))
    ((int_of_num:num->int)1)) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),5,4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_LE_MUL),5,4,3,6;
  !(x:int) (y:int) (x':int).
      (y:int) = (int_mul:int->int->int) (x:int) (x':int)
      ==> ~((x:int) = (int_of_num:num->int)0) /\
          ~((x':int) = (int_of_num:num->int)0)
      ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
          ((int_sub:int->int->int) ((int_abs:int->int) (x':int))
          ((int_of_num:num->int)1))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  !(x:int) (y:int) (x':int).
      (y:int) = (int_mul:int->int->int) (x:int) (x':int)
      ==> ~((x:int) = (int_of_num:num->int)0) /\
          ~((x':int) = (int_of_num:num->int)0)
      ==> (int_le:int->int->bool) ((int_abs:int->int) (x:int))
          ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
          ((int_abs:int->int) (x':int))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ARITH (parse_term "x:int <= x * y <=> &0 <= x * (y - &1)")]),7;
  !(x:int) (y:int) (x':int).
      (y:int) = (int_mul:int->int->int) (x:int) (x':int)
      ==> (int_le:int->int->bool) ((int_abs:int->int) (x:int))
          ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
          ((int_abs:int->int) (x':int))) \/
          (x:int) = (int_of_num:num->int)0 \/
          (x':int) = (int_of_num:num->int)0 [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "p \\/ q \\/ r <=> ~q /\\ ~r ==> p")]),8;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [int_divides; LEFT_IMP_EXISTS_THM; INT_ABS_MUL; INT_ENTIRE]),9;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Integer congruences.                                                      *)
(* ------------------------------------------------------------------------- *)

parse_as_prefix "mod";;
overload_interface ("mod",`int_mod:int->int->int->bool`);;

let int_mod = new_definition
  `(mod n) x y = n divides (x - y)`;;

let int_congruent = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) <=> ?d. x - y = n * d`,
  ("@binding:int.ml:1202:4:int_congruent:0", {miz|!(x:int) (y:int) (n:int).
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) =
    (?(d:int).
         (int_sub:int->int->int) (x:int) (y:int) =
         (int_mul:int->int->int) (n:int) (d:int)) [1] by REWRITE_TAC [int_mod; cong; int_divides];
|miz}));;

let INT_CONG_IMP_EQ = Miz3_inline.prove
 (`!x y n:int. abs(x - y) < n /\ (x == y) (mod n) ==> x = y`,
  ("@binding:int.ml:1206:4:INT_CONG_IMP_EQ:0", {miz|!(x:int) (y:int) (n:int).
    (int_lt:int->int->bool)
    ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int)))
    (n:int) /\
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))
    ==> (x:int) = (y:int) [1]
proof
  !(n:int) (x:int) (y:int).
      (int_divides:int->int->bool) (n:int)
      ((int_sub:int->int->int) (x:int) (y:int))
      ==> (int_lt:int->int->bool)
          ((int_abs:int->int)
          ((int_sub:int->int->int) (x:int) (y:int)))
          (n:int)
      ==> (x:int) = (y:int) [2]
  proof
    let n x y be int;
    assume (int_divides:int->int->bool) (n:int)
           ((int_sub:int->int->int) (x:int) (y:int)) [3];
    assume (int_lt:int->int->bool)
           ((int_abs:int->int)
           ((int_sub:int->int->int) (x:int) (y:int)))
           (n:int) [4];
    (int_le:int->int->bool) ((int_abs:int->int) (n:int))
    ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int))) \/
    (int_sub:int->int->int) (x:int) (y:int) = (int_of_num:num->int)0
    ==> (x:int) = (y:int) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_INT_ARITH_TAC),4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP INT_DIVIDES_LE))),4,3,5;
  !(x:int) (y:int) (n:int).
      (int_lt:int->int->bool)
      ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int)))
      (n:int) /\
      (int_divides:int->int->bool) (n:int)
      ((int_sub:int->int->int) (x:int) (y:int))
      ==> (x:int) = (y:int) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_congruent; GSYM int_divides]),6;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Integer coprimality.                                                      *)
(* ------------------------------------------------------------------------- *)

overload_interface("coprime",`int_coprime:int#int->bool`);;

let int_coprime = new_definition
 `!a b. coprime(a,b) <=> ?x y. a * x + b * y = &1`;;

(* ------------------------------------------------------------------------- *)
(* A tactic for simple divisibility/congruence/coprimality goals.            *)
(* ------------------------------------------------------------------------- *)

let INTEGER_TAC =
  let int_ty = `:int` in
  let INT_POLYEQ_CONV =
    GEN_REWRITE_CONV I [GSYM INT_SUB_0] THENC LAND_CONV INT_POLY_CONV in
  let ISOLATE_VARIABLE =
    let pth = INT_ARITH `!a x. a = &0 <=> x = x + a` in
    let is_defined v t =
      let mons = striplist(dest_binary "int_add") t in
      mem v mons && forall (fun m -> v = m || not(free_in v m)) mons in
    fun vars tm ->
      let th = INT_POLYEQ_CONV tm
      and th' = (SYM_CONV THENC INT_POLYEQ_CONV) tm in
      let v,th1 =
          try find (fun v -> is_defined v (lhand(rand(concl th)))) vars,th'
          with Failure _ ->
              find (fun v -> is_defined v (lhand(rand(concl th')))) vars,th in
      let th2 = TRANS th1 (SPECL [lhs(rand(concl th1)); v] pth) in
      CONV_RULE(RAND_CONV(RAND_CONV INT_POLY_CONV)) th2 in
  let UNWIND_POLYS_CONV tm =
    let vars,bod = strip_exists tm in
    let cjs = conjuncts bod in
    let th1 = tryfind (ISOLATE_VARIABLE vars) cjs in
    let eq = lhand(concl th1) in
    let bod' = list_mk_conj(eq::(subtract cjs [eq])) in
    let th2 = CONJ_ACI_RULE(mk_eq(bod,bod')) in
    let th3 = TRANS th2 (MK_CONJ th1 (REFL(rand(rand(concl th2))))) in
    let v = lhs(lhand(rand(concl th3))) in
    let vars' = (subtract vars [v]) @ [v] in
    let th4 = CONV_RULE(RAND_CONV(REWR_CONV UNWIND_THM2)) (MK_EXISTS v th3) in
    let IMP_RULE v v' =
     DISCH_ALL(itlist SIMPLE_CHOOSE v (itlist SIMPLE_EXISTS v' (ASSUME bod))) in
    let th5 = IMP_ANTISYM_RULE (IMP_RULE vars vars') (IMP_RULE vars' vars) in
    TRANS th5 (itlist MK_EXISTS (subtract vars [v]) th4) in
  let zero_tm = `&0` and one_tm = `&1` in
  let isolate_monomials =
    let mul_tm = `(int_mul)` and add_tm = `(int_add)`
    and neg_tm = `(int_neg)` in
    let dest_mul = dest_binop mul_tm
    and dest_add = dest_binop add_tm
    and mk_mul = mk_binop mul_tm
    and mk_add = mk_binop add_tm in
    let scrub_var v m =
      let ps = striplist dest_mul m in
      let ps' = subtract ps [v] in
      if ps' = [] then one_tm else end_itlist mk_mul ps' in
    let find_multipliers v mons =
      let mons1 = filter (fun m -> free_in v m) mons in
      let mons2 = map (scrub_var v) mons1 in
      if mons2 = [] then zero_tm else end_itlist mk_add mons2 in
    fun vars tm ->
      let cmons,vmons =
         partition (fun m -> intersect (frees m) vars = [])
                   (striplist dest_add tm) in
      let cofactors = map (fun v -> find_multipliers v vmons) vars
      and cnc = if cmons = [] then zero_tm
                else mk_comb(neg_tm,end_itlist mk_add cmons) in
      cofactors,cnc in
  let isolate_variables evs ps eq =
    let vars = filter (fun v -> vfree_in v eq) evs in
    let qs,p = isolate_monomials vars eq in
    let rs = filter (fun t -> type_of t = int_ty) (qs @ ps) in
    let rs = int_ideal_cofactors rs p in
    eq,zip (fst(chop_list(length qs) rs)) vars in
  let subst_in_poly i p = rhs(concl(INT_POLY_CONV (vsubst i p))) in
  let rec solve_idealism evs ps eqs =
    if evs = [] then [] else
    let eq,cfs = tryfind (isolate_variables evs ps) eqs in
    let evs' = subtract evs (map snd cfs)
    and eqs' = map (subst_in_poly cfs) (subtract eqs [eq]) in
    cfs @ solve_idealism evs' ps eqs' in
  let rec GENVAR_EXISTS_CONV tm =
    if not(is_exists tm) then REFL tm else
    let ev,bod = dest_exists tm in
    let gv = genvar(type_of ev) in
    (GEN_ALPHA_CONV gv THENC BINDER_CONV GENVAR_EXISTS_CONV) tm in
  let EXISTS_POLY_TAC (asl,w as gl) =
    let evs,bod = strip_exists w
    and ps = mapfilter (check (fun t -> type_of t = int_ty) o
                        lhs o concl o snd) asl in
    let cfs = solve_idealism evs ps (map lhs (conjuncts bod)) in
    (MAP_EVERY EXISTS_TAC(map (fun v -> rev_assocd v cfs zero_tm) evs) THEN
     REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING) gl in
  let SCRUB_NEQ_TAC = MATCH_MP_TAC o MATCH_MP (MESON[]
    `~(x = y) ==> x = y \/ p ==> p`) in
  REWRITE_TAC[int_coprime; int_congruent; int_divides] THEN
  REPEAT(STRIP_TAC ORELSE EQ_TAC) THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM;
              LEFT_OR_EXISTS_THM; RIGHT_OR_EXISTS_THM] THEN
  CONV_TAC(REPEATC UNWIND_POLYS_CONV) THEN
  REPEAT(FIRST_X_ASSUM SCRUB_NEQ_TAC) THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM;
              LEFT_OR_EXISTS_THM; RIGHT_OR_EXISTS_THM] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SYM)) THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_POLYEQ_CONV) THEN
  REWRITE_TAC[GSYM INT_ENTIRE;
              TAUT `a \/ (b /\ c) <=> (a \/ b) /\ (a \/ c)`] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  REPEAT DISCH_TAC THEN CONV_TAC GENVAR_EXISTS_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_POLYEQ_CONV) THEN EXISTS_POLY_TAC;;

let INTEGER_RULE tm = prove(tm,INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* More div and rem properties.                                              *)
(* ------------------------------------------------------------------------- *)

let INT_DIVMOD_UNIQ = Miz3_inline.prove
 (`!m n q r. m = q * n + r /\ &0 <= r /\ r < abs n
             ==> m div n = q /\ m rem n = r`,
  ("@binding:int.ml:1331:4:INT_DIVMOD_UNIQ:0", {miz|!(m:int) (n:int) (q:int) (r:int).
    (m:int) =
    (int_add:int->int->int) ((int_mul:int->int->int) (q:int) (n:int))
    (r:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
    (int_lt:int->int->bool) (r:int) ((int_abs:int->int) (n:int))
    ==> (m:int) div (n:int) = (q:int) /\ (m:int) rem (n:int) = (r:int) [1]
proof
  !(q:int) (m:int) (n:int) (r:int).
      (m:int) =
      (int_add:int->int->int) ((int_mul:int->int->int) (q:int) (n:int))
      (r:int) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
      (int_lt:int->int->bool) (r:int) ((int_abs:int->int) (n:int))
      ==> (m:int) div (n:int) = (q:int) /\
          (m:int) rem (n:int) = (r:int) [2]
  proof
    let q m n r be int;
    (int_lt:int->int->bool) (r:int) ((int_abs:int->int) (n:int))
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int)
    ==> (m:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) (q:int) (n:int))
        (r:int)
    ==> (m:int) div (n:int) = (q:int) /\ (m:int) rem (n:int) = (r:int) [3]
    proof
      assume (int_lt:int->int->bool) (r:int)
             ((int_abs:int->int) (n:int)) [4];
      assume (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) [5];
      assume (m:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (q:int) (n:int))
             (r:int) [6];
      ~((n:int) = (int_of_num:num->int)0) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),6,5,4;
      (int_lt:int->int->bool) ((m:int) rem (n:int))
      ((int_abs:int->int) (n:int))
      ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((m:int) rem (n:int))
      ==> (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
          ((m:int) rem (n:int))
      ==> (m:int) div (n:int) = (q:int) /\
          (m:int) rem (n:int) = (r:int) [8]
      proof
        assume (int_lt:int->int->bool) ((m:int) rem (n:int))
               ((int_abs:int->int) (n:int)) [9];
        assume (int_le:int->int->bool) ((int_of_num:num->int)0)
               ((m:int) rem (n:int)) [10];
        assume (m:int) =
               (int_add:int->int->int)
               ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
               ((m:int) rem (n:int)) [11];
        (m:int) div (n:int) = (q:int)
        ==> (m:int) div (n:int) = (q:int) /\
            (m:int) rem (n:int) = (r:int) [12]
        proof
          assume (m:int) div (n:int) = (q:int) [13];
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (q:int) (n:int))
          (r:int)
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int)
          ==> (int_lt:int->int->bool) (r:int)
              ((int_abs:int->int) (n:int))
          ==> (m:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
              ((m:int) rem (n:int))
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
              ((m:int) rem (n:int))
          ==> (int_lt:int->int->bool) ((m:int) rem (n:int))
              ((int_abs:int->int) (n:int))
          ==> (m:int) div (n:int) = (q:int)
          ==> (m:int) div (n:int) = (q:int) /\
              (m:int) rem (n:int) = (r:int) [14] by CONV_TAC INT_RING;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),6,5,4,11,10,9,13,14;
        ~((m:int) div (n:int) = (q:int))
        ==> (m:int) div (n:int) = (q:int) /\
            (m:int) rem (n:int) = (r:int) [15]
        proof
          assume ~((m:int) div (n:int) = (q:int)) [16];
          (int_lt:int->int->bool)
          ((int_abs:int->int)
          ((int_sub:int->int->int) ((m:int) rem (n:int)) (r:int)))
          ((int_abs:int->int) (n:int)) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_INT_ARITH_TAC),6,5,4,11,10,9,16;
          (int_le:int->int->bool) ((int_of_num:num->int)1)
          ((int_abs:int->int)
          ((int_sub:int->int->int) (q:int) ((m:int) div (n:int)))) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_abs:int->int) (n:int)) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_INT_ARITH_TAC),6,5,4,11,10,9,16;
          (int_le:int->int->bool)
          ((int_mul:int->int->int) ((int_of_num:num->int)1)
          ((int_abs:int->int) (n:int)))
          ((int_mul:int->int->int)
           ((int_abs:int->int)
           ((int_sub:int->int->int) (q:int) ((m:int) div (n:int))))
          ((int_abs:int->int) (n:int))) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INT_LE_RMUL),6,5,4,11,10,9,16,18;
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (q:int) (n:int))
          (r:int)
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int)
          ==> (int_lt:int->int->bool) (r:int)
              ((int_abs:int->int) (n:int))
          ==> (m:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
              ((m:int) rem (n:int))
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
              ((m:int) rem (n:int))
          ==> (int_lt:int->int->bool) ((m:int) rem (n:int))
              ((int_abs:int->int) (n:int))
          ==> ~((m:int) div (n:int) = (q:int))
          ==> (int_sub:int->int->int) ((m:int) rem (n:int)) (r:int) =
              (int_mul:int->int->int)
              ((int_sub:int->int->int) (q:int) ((m:int) div (n:int)))
              (n:int) [20] by CONV_TAC INT_RING;
          (int_sub:int->int->int) ((m:int) rem (n:int)) (r:int) =
          (int_mul:int->int->int)
          ((int_sub:int->int->int) (q:int) ((m:int) div (n:int)))
          (n:int) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),6,5,4,11,10,9,16,20;
          (int_abs:int->int)
          ((int_sub:int->int->int) ((m:int) rem (n:int)) (r:int)) =
          (int_abs:int->int)
          ((int_mul:int->int->int)
           ((int_sub:int->int->int) (q:int) ((m:int) div (n:int)))
          (n:int)) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,11,10,9,16,21;
          (int_le:int->int->bool)
          ((int_mul:int->int->int) ((int_of_num:num->int)1)
          ((int_abs:int->int) (n:int)))
          ((int_mul:int->int->int)
           ((int_abs:int->int)
           ((int_sub:int->int->int) (q:int) ((m:int) div (n:int))))
          ((int_abs:int->int) (n:int))) /\
          (int_abs:int->int)
          ((int_sub:int->int->int) ((m:int) rem (n:int)) (r:int)) =
          (int_abs:int->int)
          ((int_mul:int->int->int)
           ((int_sub:int->int->int) (q:int) ((m:int) div (n:int)))
          (n:int)) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,11,10,9,16,19,22;
          ~(int_lt:int->int->bool)
           ((int_abs:int->int)
           ((int_sub:int->int->int) ((m:int) rem (n:int)) (r:int)))
           ((int_abs:int->int) (n:int)) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (INT_ARITH
     (parse_term
        "&1 * abs n <= abs(q - m div n) * abs n /\\\n    abs(m rem n - r) = abs((q - m div n) * n)\n    ==> ~(abs(m rem n - r) < abs n)"))),6,5,4,11,10,9,16,23;
          (int_lt:int->int->bool)
          ((int_abs:int->int)
          ((int_sub:int->int->int) ((m:int) rem (n:int)) (r:int)))
          ((int_abs:int->int) (n:int))
          ==> (m:int) div (n:int) = (q:int) /\
              (m:int) rem (n:int) = (r:int) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~p ==> p ==> q"))),6,5,4,11,10,9,16,24;
          (m:int) div (n:int) = (q:int) /\
          (m:int) rem (n:int) = (r:int) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "abs(m rem n - r) < abs n") MP_TAC),6,5,4,11,10,9,16,17,25;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,5,4,11,10,9,16,26;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m div n = q")),6,5,4,11,10,9,12,15;
      ~((n:int) = (int_of_num:num->int)0)
      ==> (m:int) div (n:int) = (q:int) /\
          (m:int) rem (n:int) = (r:int) [27] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) STRIP_ASSUME_TAC (SPEC (parse_term "m:int")))
     (MATCH_MP INT_DIVISION))),6,5,4,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~((n:int) = (int_of_num:num->int)0)") MP_TAC),6,5,4,7,27;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INT_DIV_UNIQ = Miz3_inline.prove
 (`!m n q r. m = q * n + r /\ &0 <= r /\ r < abs n
             ==> m div n = q`,
  ("@binding:int.ml:1349:4:INT_DIV_UNIQ:0", {miz|!(m:int) (n:int) (q:int) (r:int).
    (m:int) =
    (int_add:int->int->int) ((int_mul:int->int->int) (q:int) (n:int))
    (r:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
    (int_lt:int->int->bool) (r:int) ((int_abs:int->int) (n:int))
    ==> (m:int) div (n:int) = (q:int) [1] by MESON_TAC [INT_DIVMOD_UNIQ];
|miz}));;

let INT_REM_UNIQ = Miz3_inline.prove
 (`!m n q r. m = q * n + r /\ &0 <= r /\ r < abs n
             ==> m rem n = r`,
    ("@binding:int.ml:1354:4:INT_REM_UNIQ:0", {miz|!(m:int) (n:int) (q:int) (r:int).
    (m:int) =
    (int_add:int->int->int) ((int_mul:int->int->int) (q:int) (n:int))
    (r:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
    (int_lt:int->int->bool) (r:int) ((int_abs:int->int) (n:int))
    ==> (m:int) rem (n:int) = (r:int) [1] by MESON_TAC [INT_DIVMOD_UNIQ];
|miz}));;

let INT_DIV_LT,INT_REM_LT = ((Miz3_inline.theorem "@binding:int.ml:1359:4:INT_DIV_LT:0" {miz|!(m:int) (n:int).
    (~((n:int) = (int_of_num:num->int)0)
     ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
    (int_lt:int->int->bool) (m:int) (n:int)
    ==> (m:int) div (n:int) = (int_of_num:num->int)0 [1]
proof
  !(n:int) (m:int).
      ((~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
      ((~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) rem (n:int) = (m:int)) [2]
  proof
    let n m be int;
    (n:int) = (int_of_num:num->int)0
    ==> ((~((n:int) = (int_of_num:num->int)0)
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
         (int_lt:int->int->bool) (m:int) (n:int)
         ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
        ((~((n:int) = (int_of_num:num->int)0)
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
         (int_lt:int->int->bool) (m:int) (n:int)
         ==> (m:int) rem (n:int) = (m:int)) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> ((~((n:int) = (int_of_num:num->int)0)
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
         (int_lt:int->int->bool) (m:int) (n:int)
         ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
        ((~((n:int) = (int_of_num:num->int)0)
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
         (int_lt:int->int->bool) (m:int) (n:int)
         ==> (m:int) rem (n:int) = (m:int)) [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (int_lt:int->int->bool) (m:int) (n:int)
      ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)
      ==> (m:int) div (n:int) = (int_of_num:num->int)0 /\
          (m:int) rem (n:int) = (m:int) [7]
      proof
        assume (int_lt:int->int->bool) (m:int) (n:int) [8];
        assume (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) [9];
        (m:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) ((int_of_num:num->int)0) (n:int))
        (m:int) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
        (int_lt:int->int->bool) (m:int) ((int_abs:int->int) (n:int)) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),6,9,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,9,8,10;
      (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
      (int_lt:int->int->bool) (m:int) (n:int)
      ==> (m:int) div (n:int) = (int_of_num:num->int)0 /\
          (m:int) rem (n:int) = (m:int) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,7;
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) rem (n:int) = (m:int)) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "(p ==> q) /\\ (p ==> r) <=> p ==> q /\\ r")]),6,11;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0]),6,12;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,5;
  !(m:int) (n:int).
      ((~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
      ((~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) rem (n:int) = (m:int)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  (!(m:int) (n:int).
       (~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
  (!(m:int) (n:int).
       (~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) rem (n:int) = (m:int)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),13;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n. (~(n = &0) ==> &0 <= m) /\\ m < n ==> m div n = &0) /\\\n   (!m n. (~(n = &0) ==> &0 <= m) /\\ m < n ==> m rem n = m)") (ACCEPT_TAC o CONJUNCT1)),14;
|miz}),(Miz3_inline.theorem "@binding:int.ml:1359:15:INT_REM_LT:0" {miz|!(m:int) (n:int).
    (~((n:int) = (int_of_num:num->int)0)
     ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
    (int_lt:int->int->bool) (m:int) (n:int)
    ==> (m:int) rem (n:int) = (m:int) [1]
proof
  !(n:int) (m:int).
      ((~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
      ((~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) rem (n:int) = (m:int)) [2]
  proof
    let n m be int;
    (n:int) = (int_of_num:num->int)0
    ==> ((~((n:int) = (int_of_num:num->int)0)
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
         (int_lt:int->int->bool) (m:int) (n:int)
         ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
        ((~((n:int) = (int_of_num:num->int)0)
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
         (int_lt:int->int->bool) (m:int) (n:int)
         ==> (m:int) rem (n:int) = (m:int)) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> ((~((n:int) = (int_of_num:num->int)0)
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
         (int_lt:int->int->bool) (m:int) (n:int)
         ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
        ((~((n:int) = (int_of_num:num->int)0)
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
         (int_lt:int->int->bool) (m:int) (n:int)
         ==> (m:int) rem (n:int) = (m:int)) [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (int_lt:int->int->bool) (m:int) (n:int)
      ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)
      ==> (m:int) div (n:int) = (int_of_num:num->int)0 /\
          (m:int) rem (n:int) = (m:int) [7]
      proof
        assume (int_lt:int->int->bool) (m:int) (n:int) [8];
        assume (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) [9];
        (m:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) ((int_of_num:num->int)0) (n:int))
        (m:int) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
        (int_lt:int->int->bool) (m:int) ((int_abs:int->int) (n:int)) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),6,9,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,9,8,10;
      (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
      (int_lt:int->int->bool) (m:int) (n:int)
      ==> (m:int) div (n:int) = (int_of_num:num->int)0 /\
          (m:int) rem (n:int) = (m:int) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,7;
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) rem (n:int) = (m:int)) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "(p ==> q) /\\ (p ==> r) <=> p ==> q /\\ r")]),6,11;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0]),6,12;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,5;
  !(m:int) (n:int).
      ((~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
      ((~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) rem (n:int) = (m:int)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  (!(m:int) (n:int).
       (~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
  (!(m:int) (n:int).
       (~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) rem (n:int) = (m:int)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),13;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n. (~(n = &0) ==> &0 <= m) /\\ m < n ==> m div n = &0) /\\\n   (!m n. (~(n = &0) ==> &0 <= m) /\\ m < n ==> m rem n = m)") (ACCEPT_TAC o CONJUNCT2)),14;
|miz}));;

let INT_DIV_RNEG,INT_REM_RNEG = ((Miz3_inline.theorem "@binding:int.ml:1367:4:INT_DIV_RNEG:0" {miz|!(m:int) (n:int).
    (m:int) div (int_neg:int->int) (n:int) =
    (int_neg:int->int) ((m:int) div (n:int)) [1]
proof
  !(m:int) (n:int).
      (m:int) div (int_neg:int->int) (n:int) =
      (int_neg:int->int) ((m:int) div (n:int)) /\
      (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int) [2]
  proof
    let m n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (m:int) div (int_neg:int->int) (n:int) =
        (int_neg:int->int) ((m:int) div (n:int)) /\
        (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0; INT_NEG_0]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (m:int) div (int_neg:int->int) (n:int) =
        (int_neg:int->int) ((m:int) div (n:int)) /\
        (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int) [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (~((n:int) = (int_of_num:num->int)0)
       ==> (m:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
           ((m:int) rem (n:int)) /\
           (int_le:int->int->bool) ((int_of_num:num->int)0)
           ((m:int) rem (n:int)) /\
           (int_lt:int->int->bool) ((m:int) rem (n:int))
           ((int_abs:int->int) (n:int)))
      ==> (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int)
           ((int_neg:int->int) ((m:int) div (n:int)))
          ((int_neg:int->int) (n:int)))
          ((m:int) rem (n:int)) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((m:int) rem (n:int)) /\
          (int_lt:int->int->bool) ((m:int) rem (n:int))
          ((int_abs:int->int) ((int_neg:int->int) (n:int))) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),6;
      (m:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int)
       ((int_neg:int->int) ((m:int) div (n:int)))
      ((int_neg:int->int) (n:int)))
      ((m:int) rem (n:int)) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((m:int) rem (n:int)) /\
      (int_lt:int->int->bool) ((m:int) rem (n:int))
      ((int_abs:int->int) ((int_neg:int->int) (n:int))) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "m:int"; parse_term "n:int"] INT_DIVISION)),6,7;
      (m:int) div (int_neg:int->int) (n:int) =
      (int_neg:int->int) ((m:int) div (n:int)) /\
      (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0; INT_NEG_0]),6,9;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,5;
  (!(m:int) (n:int).
       (m:int) div (int_neg:int->int) (n:int) =
       (int_neg:int->int) ((m:int) div (n:int))) /\
  (!(m:int) (n:int).
       (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int)) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n. m div (--n) = --(m div n)) /\\\n   (!m n. m rem (--n) = m rem n)") (ACCEPT_TAC o CONJUNCT1)),10;
|miz}),(Miz3_inline.theorem "@binding:int.ml:1367:17:INT_REM_RNEG:0" {miz|!(m:int) (n:int).
    (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int) [1]
proof
  !(m:int) (n:int).
      (m:int) div (int_neg:int->int) (n:int) =
      (int_neg:int->int) ((m:int) div (n:int)) /\
      (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int) [2]
  proof
    let m n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (m:int) div (int_neg:int->int) (n:int) =
        (int_neg:int->int) ((m:int) div (n:int)) /\
        (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0; INT_NEG_0]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (m:int) div (int_neg:int->int) (n:int) =
        (int_neg:int->int) ((m:int) div (n:int)) /\
        (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int) [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (~((n:int) = (int_of_num:num->int)0)
       ==> (m:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
           ((m:int) rem (n:int)) /\
           (int_le:int->int->bool) ((int_of_num:num->int)0)
           ((m:int) rem (n:int)) /\
           (int_lt:int->int->bool) ((m:int) rem (n:int))
           ((int_abs:int->int) (n:int)))
      ==> (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int)
           ((int_neg:int->int) ((m:int) div (n:int)))
          ((int_neg:int->int) (n:int)))
          ((m:int) rem (n:int)) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((m:int) rem (n:int)) /\
          (int_lt:int->int->bool) ((m:int) rem (n:int))
          ((int_abs:int->int) ((int_neg:int->int) (n:int))) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),6;
      (m:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int)
       ((int_neg:int->int) ((m:int) div (n:int)))
      ((int_neg:int->int) (n:int)))
      ((m:int) rem (n:int)) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((m:int) rem (n:int)) /\
      (int_lt:int->int->bool) ((m:int) rem (n:int))
      ((int_abs:int->int) ((int_neg:int->int) (n:int))) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "m:int"; parse_term "n:int"] INT_DIVISION)),6,7;
      (m:int) div (int_neg:int->int) (n:int) =
      (int_neg:int->int) ((m:int) div (n:int)) /\
      (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0; INT_NEG_0]),6,9;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,5;
  (!(m:int) (n:int).
       (m:int) div (int_neg:int->int) (n:int) =
       (int_neg:int->int) ((m:int) div (n:int))) /\
  (!(m:int) (n:int).
       (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int)) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n. m div (--n) = --(m div n)) /\\\n   (!m n. m rem (--n) = m rem n)") (ACCEPT_TAC o CONJUNCT2)),10;
|miz}));;

let INT_REM_RABS = Miz3_inline.prove
 (`!x y. x rem (abs y) = x rem y`,
  ("@binding:int.ml:1377:4:INT_REM_RABS:0", {miz|!(x:int) (y:int).
    (x:int) rem (int_abs:int->int) (y:int) = (x:int) rem (y:int) [1] by REWRITE_TAC [FORALL_INT_CASES; INT_ABS_NEG; INT_REM_RNEG; INT_ABS_NUM];
|miz}));;

let INT_REM_REM = Miz3_inline.prove
 (`!m n. (m rem n) rem n = m rem n`,
  ("@binding:int.ml:1381:4:INT_REM_REM:0", {miz|!(m:int) (n:int). (m:int) rem (n:int) rem (n:int) = (m:int) rem (n:int) [1]
proof
  let m n be int;
  (n:int) = (int_of_num:num->int)0
  ==> (m:int) rem (n:int) rem (n:int) = (m:int) rem (n:int) [2]
  proof
    assume (n:int) = (int_of_num:num->int)0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_REM_0]),3;
  ~((n:int) = (int_of_num:num->int)0)
  ==> (m:int) rem (n:int) rem (n:int) = (m:int) rem (n:int) [4]
  proof
    assume ~((n:int) = (int_of_num:num->int)0) [5];
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((m:int) rem (n:int)) /\
    (int_lt:int->int->bool) ((m:int) rem (n:int))
    ((int_abs:int->int) (n:int)) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [INT_DIVISION]),5;
    (m:int) rem (n:int) =
    (int_add:int->int->int)
    ((int_mul:int->int->int) ((int_of_num:num->int)0) (n:int))
    ((m:int) rem (n:int)) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((m:int) rem (n:int)) /\
    (int_lt:int->int->bool) ((m:int) rem (n:int))
    ((int_abs:int->int) (n:int)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_MUL_LZERO; INT_ADD_LID]),5,6;
    ?(q:int).
        (m:int) rem (n:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) (q:int) (n:int))
        ((m:int) rem (n:int)) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((m:int) rem (n:int)) /\
        (int_lt:int->int->bool) ((m:int) rem (n:int))
        ((int_abs:int->int) (n:int)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "&0:int")),5,7;
    (m:int) rem (n:int) rem (n:int) = (m:int) rem (n:int) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_REM_UNIQ),5,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_REM_0]),5,9;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),2,4;
|miz}));;

let INT_REM_EQ = Miz3_inline.prove
 (`!m n p. m rem p = n rem p <=> (m == n) (mod p)`,
  ("@binding:int.ml:1389:4:INT_REM_EQ:0", {miz|!(m:int) (n:int) (p:int).
    ((m:int) rem (p:int) = (n:int) rem (p:int)) =
    ((m:int) == (n:int)) ((int_mod:int->int->int->bool) (p:int)) [1]
proof
  let m n p be int;
  (m:int) rem (p:int) = (n:int) rem (p:int)
  ==> (?(d:int).
           (int_sub:int->int->int) (m:int) (n:int) =
           (int_mul:int->int->int) (p:int) (d:int)) [2]
  proof
    assume (m:int) rem (p:int) = (n:int) rem (p:int) [3];
    (int_add:int->int->int)
    ((int_mul:int->int->int) ((n:int) div (p:int)) (p:int))
    ((n:int) rem (p:int)) =
    (n:int)
    ==> (int_add:int->int->int)
        ((int_mul:int->int->int) ((m:int) div (p:int)) (p:int))
        ((n:int) rem (p:int)) =
        (m:int)
    ==> (int_sub:int->int->int) (m:int) (n:int) =
        (int_mul:int->int->int) (p:int)
        ((int_sub:int->int->int) ((m:int) div (p:int))
        ((n:int) div (p:int))) [4]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC INT_RING),3;
    (int_add:int->int->int)
    ((int_mul:int->int->int) ((n:int) div (p:int)) (p:int))
    ((n:int) rem (p:int)) =
    (n:int)
    ==> (int_add:int->int->int)
        ((int_mul:int->int->int) ((m:int) div (p:int)) (p:int))
        ((m:int) rem (p:int)) =
        (m:int)
    ==> (int_sub:int->int->int) (m:int) (n:int) =
        (int_mul:int->int->int) (p:int)
        ((int_sub:int->int->int) ((m:int) div (p:int))
        ((n:int) div (p:int))) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,4;
    (int_add:int->int->int)
    ((int_mul:int->int->int) ((m:int) div (p:int)) (p:int))
    ((m:int) rem (p:int)) =
    (m:int)
    ==> (int_sub:int->int->int) (m:int) (n:int) =
        (int_mul:int->int->int) (p:int)
        ((int_sub:int->int->int) ((m:int) div (p:int))
        ((n:int) div (p:int))) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "n:int"; parse_term "p:int"] INT_DIVISION_SIMP)),3,5;
    (int_sub:int->int->int) (m:int) (n:int) =
    (int_mul:int->int->int) (p:int)
    ((int_sub:int->int->int) ((m:int) div (p:int))
    ((n:int) div (p:int))) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "m:int"; parse_term "p:int"] INT_DIVISION_SIMP)),3,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "m div p - n div p")),3,7;
  !(d:int).
      (m:int) =
      (int_add:int->int->int) ((int_mul:int->int->int) (p:int) (d:int))
      (n:int)
      ==> (m:int) rem (p:int) = (n:int) rem (p:int) [8]
  proof
    let d be int;
    (p:int) = (int_of_num:num->int)0
    ==> (int_add:int->int->int)
        ((int_mul:int->int->int) (p:int) (d:int))
        (n:int) rem
        (p:int) =
        (n:int) rem (p:int) [9]
    proof
      assume (p:int) = (int_of_num:num->int)0 [10];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_REM_0; INT_MUL_LZERO; INT_ADD_LID]),10;
    ~((p:int) = (int_of_num:num->int)0)
    ==> (int_add:int->int->int)
        ((int_mul:int->int->int) (p:int) (d:int))
        (n:int) rem
        (p:int) =
        (n:int) rem (p:int) [11]
    proof
      assume ~((p:int) = (int_of_num:num->int)0) [12];
      (n:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((n:int) div (p:int)) (p:int))
      ((n:int) rem (p:int)) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((n:int) rem (p:int)) /\
      (int_lt:int->int->bool) ((n:int) rem (p:int))
      ((int_abs:int->int) (p:int))
      ==> (int_add:int->int->int)
          ((int_mul:int->int->int) (p:int) (d:int))
          (n:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int)
           ((int_add:int->int->int) ((n:int) div (p:int)) (d:int))
          (p:int))
          ((n:int) rem (p:int)) [13]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC INT_RING),12;
      (~((p:int) = (int_of_num:num->int)0)
       ==> (n:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) ((n:int) div (p:int)) (p:int))
           ((n:int) rem (p:int)) /\
           (int_le:int->int->bool) ((int_of_num:num->int)0)
           ((n:int) rem (p:int)) /\
           (int_lt:int->int->bool) ((n:int) rem (p:int))
           ((int_abs:int->int) (p:int)))
      ==> (int_add:int->int->int)
          ((int_mul:int->int->int) (p:int) (d:int))
          (n:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int)
           ((int_add:int->int->int) ((n:int) div (p:int)) (d:int))
          (p:int))
          ((n:int) rem (p:int)) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((n:int) rem (p:int)) /\
          (int_lt:int->int->bool) ((n:int) rem (p:int))
          ((int_abs:int->int) (p:int)) [14]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC []),12,13;
      (int_add:int->int->int) ((int_mul:int->int->int) (p:int) (d:int))
      (n:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int)
       ((int_add:int->int->int) ((n:int) div (p:int)) (d:int))
      (p:int))
      ((n:int) rem (p:int)) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((n:int) rem (p:int)) /\
      (int_lt:int->int->bool) ((n:int) rem (p:int))
      ((int_abs:int->int) (p:int)) [15]
        by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "n:int"; parse_term "p:int"] INT_DIVISION)),12,14;
      ?(q:int).
          (int_add:int->int->int)
          ((int_mul:int->int->int) (p:int) (d:int))
          (n:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (q:int) (p:int))
          ((n:int) rem (p:int)) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((n:int) rem (p:int)) /\
          (int_lt:int->int->bool) ((n:int) rem (p:int))
          ((int_abs:int->int) (p:int)) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "n div p + d")),12,15;
      (int_add:int->int->int) ((int_mul:int->int->int) (p:int) (d:int))
      (n:int) rem
      (p:int) =
      (n:int) rem (p:int) [17]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_REM_UNIQ),12,16;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_REM_0; INT_MUL_LZERO; INT_ADD_LID]),12,17;
    (int_add:int->int->int) ((int_mul:int->int->int) (p:int) (d:int))
    (n:int) rem
    (p:int) =
    (n:int) rem (p:int) [18]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p:int = &0")),9,11;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN SUBST1_TAC),18;
  (?(d:int).
       (int_sub:int->int->int) (m:int) (n:int) =
       (int_mul:int->int->int) (p:int) (d:int))
  ==> (m:int) rem (p:int) = (n:int) rem (p:int) [19]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM; INT_EQ_SUB_RADD]),8;
  ((m:int) rem (p:int) = (n:int) rem (p:int)) =
  (?(d:int).
       (int_sub:int->int->int) (m:int) (n:int) =
       (int_mul:int->int->int) (p:int) (d:int)) [20]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,19;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_congruent]),20;
|miz}));;

let INT_DIV_ZERO,INT_REM_ZERO = ((Miz3_inline.theorem "@binding:int.ml:1405:4:INT_DIV_ZERO:0" {miz|!(n:int). (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0 [1]
proof
  !(n:int).
      (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0 /\
      (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0 [2]
  proof
    let n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0 /\
        (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0 [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0 /\
        (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0 [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (int_of_num:num->int)0 =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)0) (n:int))
      ((int_of_num:num->int)0) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)0) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_abs:int->int) (n:int)) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),6;
      (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0 /\
      (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0 [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0]),6,8;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,5;
  (!(n:int).
       (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0) /\
  (!(n:int).
       (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "(!n. &0 div n = &0) /\\ (!n. &0 rem n = &0)") (ACCEPT_TAC o CONJUNCT1)),9;
|miz}),(Miz3_inline.theorem "@binding:int.ml:1405:17:INT_REM_ZERO:0" {miz|!(n:int). (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0 [1]
proof
  !(n:int).
      (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0 /\
      (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0 [2]
  proof
    let n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0 /\
        (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0 [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0 /\
        (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0 [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (int_of_num:num->int)0 =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)0) (n:int))
      ((int_of_num:num->int)0) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)0) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_abs:int->int) (n:int)) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),6;
      (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0 /\
      (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0 [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0]),6,8;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,5;
  (!(n:int).
       (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0) /\
  (!(n:int).
       (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "(!n. &0 div n = &0) /\\ (!n. &0 rem n = &0)") (ACCEPT_TAC o CONJUNCT2)),9;
|miz}));;

let INT_REM_EQ_0 = Miz3_inline.prove
 (`!m n. m rem n = &0 <=> n divides m`,
  ("@binding:int.ml:1412:4:INT_REM_EQ_0:0", {miz|!(m:int) (n:int).
    ((m:int) rem (n:int) = (int_of_num:num->int)0) =
    (int_divides:int->int->bool) (n:int) (m:int) [1]
proof
  !(n:int) (m:int).
      ((m:int) rem (n:int) = (int_of_num:num->int)0) =
      (int_divides:int->int->bool) (n:int) (m:int) [2]
  proof
    let n m be int;
    ((m:int) == (int_of_num:num->int)0)
    ((int_mod:int->int->int->bool) (n:int)) =
    (int_divides:int->int->bool) (n:int) (m:int) [3]
      by CONV_TAC INTEGER_RULE;
    ((m:int) rem (n:int) = (int_of_num:num->int)0 rem (n:int)) =
    (int_divides:int->int->bool) (n:int) (m:int) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_REM_EQ]),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (SUBST1_TAC (SYM (SPEC (parse_term "n:int") INT_REM_ZERO))),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INT_MUL_DIV_EQ = Miz3_inline.prove
 (`(!m n. n * m div n = m <=> n divides m) /\
   (!m n. m div n * n = m <=> n divides m)`,
  ("@binding:int.ml:1418:4:INT_MUL_DIV_EQ:0", {miz|(!(m:int) (n:int).
     ((int_mul:int->int->int) (n:int) ((m:int) div (n:int)) = (m:int)) =
     (int_divides:int->int->bool) (n:int) (m:int)) /\
(!(m:int) (n:int).
     ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int) = (m:int)) =
     (int_divides:int->int->bool) (n:int) (m:int)) [1]
proof
  !(n:int) (m:int).
      ((int_mul:int->int->int) (n:int) ((m:int) div (n:int)) = (m:int)) =
      (int_divides:int->int->bool) (n:int) (m:int) /\
      ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int) = (m:int)) =
      (int_divides:int->int->bool) (n:int) (m:int) [2]
  proof
    let n m be int;
    (int_add:int->int->int)
    ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
    ((m:int) rem (n:int)) =
    (m:int)
    ==> ((int_mul:int->int->int) (n:int) ((m:int) div (n:int)) = (m:int)) =
    (m:int) rem (n:int) =
    (int_of_num:num->int)0 /\
    ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int) = (m:int)) =
    (m:int) rem (n:int) =
    (int_of_num:num->int)0 [3] by CONV_TAC INT_RING;
    (int_add:int->int->int)
    ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
    ((m:int) rem (n:int)) =
    (m:int)
    ==> ((int_mul:int->int->int) (n:int) ((m:int) div (n:int)) =
         (m:int)) =
        (int_divides:int->int->bool) (n:int) (m:int) /\
        ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int) =
         (m:int)) =
        (int_divides:int->int->bool) (n:int) (m:int) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_REM_EQ_0]),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "m:int"; parse_term "n:int"] INT_DIVISION_SIMP)),4;
  !(m:int) (n:int).
      ((int_mul:int->int->int) (n:int) ((m:int) div (n:int)) = (m:int)) =
      (int_divides:int->int->bool) (n:int) (m:int) /\
      ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int) = (m:int)) =
      (int_divides:int->int->bool) (n:int) (m:int) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),5;
|miz}));;

let INT_CONG_LREM = Miz3_inline.prove
 (`!x y n. (x rem n == y) (mod n) <=> (x == y) (mod n)`,
  ("@binding:int.ml:1425:4:INT_CONG_LREM:0", {miz|!(x:int) (y:int) (n:int).
    ((x:int) rem (n:int) == (y:int))
    ((int_mod:int->int->int->bool) (n:int)) =
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) [1] by REWRITE_TAC [GSYM INT_REM_EQ; INT_REM_REM];
|miz}));;

let INT_CONG_RREM = Miz3_inline.prove
 (`!x y n. (x == y rem n) (mod n) <=> (x == y) (mod n)`,
  ("@binding:int.ml:1429:4:INT_CONG_RREM:0", {miz|!(x:int) (y:int) (n:int).
    ((x:int) == (y:int) rem (n:int))
    ((int_mod:int->int->int->bool) (n:int)) =
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) [1] by REWRITE_TAC [GSYM INT_REM_EQ; INT_REM_REM];
|miz}));;

let INT_REM_MOD_SELF = Miz3_inline.prove
 (`!m n. (m rem n == m) (mod n)`,
  ("@binding:int.ml:1433:4:INT_REM_MOD_SELF:0", {miz|!(m:int) (n:int).
    ((m:int) rem (n:int) == (m:int))
    ((int_mod:int->int->int->bool) (n:int)) [1]
proof
  !(m:int) (n:int).
      ((m:int) == (m:int)) ((int_mod:int->int->int->bool) (n:int)) [2]
    by CONV_TAC INTEGER_RULE;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_CONG_LREM]),2;
|miz}));;

let INT_REM_REM_MUL = Miz3_inline.prove
 (`(!m n p. m rem (n * p) rem n = m rem n) /\
   (!m n p. m rem (n * p) rem p = m rem p)`,
  ("@binding:int.ml:1437:4:INT_REM_REM_MUL:0", {miz|(!(m:int) (n:int) (p:int).
     (m:int) rem (int_mul:int->int->int) (n:int) (p:int) rem (n:int) =
     (m:int) rem (n:int)) /\
(!(m:int) (n:int) (p:int).
     (m:int) rem (int_mul:int->int->int) (n:int) (p:int) rem (p:int) =
     (m:int) rem (p:int)) [1]
proof
  !(p:int) (m:int) (n:int).
      (m:int) rem (int_mul:int->int->int) (n:int) (p:int) rem (n:int) =
      (m:int) rem (n:int) [2]
  proof
    let p m n be int;
    ((m:int) rem (int_mul:int->int->int) (n:int) (p:int) == (m:int))
    ((int_mod:int->int->int->bool)
    ((int_mul:int->int->int) (n:int) (p:int)))
    ==> ((m:int) rem (int_mul:int->int->int) (n:int) (p:int) == (m:int))
    ((int_mod:int->int->int->bool) (n:int)) [3] by CONV_TAC INTEGER_RULE;
    ((m:int) rem (int_mul:int->int->int) (n:int) (p:int) == (m:int))
    ((int_mod:int->int->int->bool) (n:int)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (ISPECL [parse_term "m:int"; parse_term "n * p:int"] INT_REM_MOD_SELF)),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_REM_EQ]),4;
  !(n:int) (m:int) (p:int).
      (m:int) rem (int_mul:int->int->int) (n:int) (p:int) rem (p:int) =
      (m:int) rem (p:int) [5]
  proof
    let n m p be int;
    ((m:int) rem (int_mul:int->int->int) (n:int) (p:int) == (m:int))
    ((int_mod:int->int->int->bool)
    ((int_mul:int->int->int) (n:int) (p:int)))
    ==> ((m:int) rem (int_mul:int->int->int) (n:int) (p:int) ==
         (m:int))
        ((int_mod:int->int->int->bool) (p:int)) [6]
      by CONV_TAC INTEGER_RULE;
    ((m:int) rem (int_mul:int->int->int) (n:int) (p:int) == (m:int))
    ((int_mod:int->int->int->bool) (p:int)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (ISPECL [parse_term "m:int"; parse_term "n * p:int"] INT_REM_MOD_SELF)),6;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_REM_EQ]),7;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,5;
|miz}));;

let INT_CONG_SOLVE_BOUNDS = Miz3_inline.prove
 (`!a n:int. ~(n = &0) ==> ?x. &0 <= x /\ x < abs n /\ (x == a) (mod n)`,
  ("@binding:int.ml:1445:4:INT_CONG_SOLVE_BOUNDS:0", {miz|!(a:int) (n:int).
    ~((n:int) = (int_of_num:num->int)0)
    ==> (?(x:int).
             (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
             (int_lt:int->int->bool) (x:int)
             ((int_abs:int->int) (n:int)) /\
             ((x:int) == (a:int))
             ((int_mod:int->int->int->bool) (n:int))) [1] by MESON_TAC [INT_DIVISION; INT_REM_MOD_SELF];
|miz}));;

let INT_NEG_REM = Miz3_inline.prove
 (`!n p. --(n rem p) rem p = --n rem p`,
  ("@binding:int.ml:1449:4:INT_NEG_REM:0", {miz|!(n:int) (p:int).
    (int_neg:int->int) ((n:int) rem (p:int)) rem (p:int) =
    (int_neg:int->int) (n:int) rem (p:int) [1]
proof
  let n p be int;
  ((n:int) rem (p:int) == (n:int))
  ((int_mod:int->int->int->bool) (p:int)) [2]
    by REWRITE_TAC [INT_REM_MOD_SELF];
  ((int_neg:int->int) ((n:int) rem (p:int)) ==
   (int_neg:int->int) (n:int))
  ((int_mod:int->int->int->bool) (p:int)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (INTEGER_RULE (parse_term "(a:int == b) (mod n) ==> (--a == --b) (mod n)"))),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_REM_EQ]),3;
|miz}));;

let INT_ADD_REM = Miz3_inline.prove
 (`!m n p. (m rem p + n rem p) rem p = (m + n) rem p`,
  ("@binding:int.ml:1456:4:INT_ADD_REM:0", {miz|!(m:int) (n:int) (p:int).
    (int_add:int->int->int) ((m:int) rem (p:int)) ((n:int) rem (p:int)) rem
    (p:int) =
    (int_add:int->int->int) (m:int) (n:int) rem (p:int) [1]
proof
  let m n p be int;
  ((m:int) rem (p:int) == (m:int))
  ((int_mod:int->int->int->bool) (p:int)) /\
  ((n:int) rem (p:int) == (n:int))
  ((int_mod:int->int->int->bool) (p:int)) [2]
    by REWRITE_TAC [INT_REM_MOD_SELF];
  ((int_add:int->int->int) ((m:int) rem (p:int)) ((n:int) rem (p:int)) ==
   (int_add:int->int->int) (m:int) (n:int))
  ((int_mod:int->int->int->bool) (p:int)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (INTEGER_RULE
     (parse_term
        "(x:int == x') (mod n) /\\ (y == y') (mod n)\n    ==> (x + y == x' + y') (mod n)"))),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_REM_EQ]),3;
|miz}));;

let INT_SUB_REM = Miz3_inline.prove
 (`!m n p. (m rem p - n rem p) rem p = (m - n) rem p`,
  ("@binding:int.ml:1463:4:INT_SUB_REM:0", {miz|!(m:int) (n:int) (p:int).
    (int_sub:int->int->int) ((m:int) rem (p:int)) ((n:int) rem (p:int)) rem
    (p:int) =
    (int_sub:int->int->int) (m:int) (n:int) rem (p:int) [1]
proof
  let m n p be int;
  ((m:int) rem (p:int) == (m:int))
  ((int_mod:int->int->int->bool) (p:int)) /\
  ((n:int) rem (p:int) == (n:int))
  ((int_mod:int->int->int->bool) (p:int)) [2]
    by REWRITE_TAC [INT_REM_MOD_SELF];
  ((int_sub:int->int->int) ((m:int) rem (p:int)) ((n:int) rem (p:int)) ==
   (int_sub:int->int->int) (m:int) (n:int))
  ((int_mod:int->int->int->bool) (p:int)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (INTEGER_RULE
     (parse_term
        "(x:int == x') (mod n) /\\ (y == y') (mod n)\n    ==> (x - y == x' - y') (mod n)"))),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_REM_EQ]),3;
|miz}));;

let INT_MUL_REM = Miz3_inline.prove
 (`!m n p. (m rem p * n rem p) rem p = (m * n) rem p`,
  ("@binding:int.ml:1470:4:INT_MUL_REM:0", {miz|!(m:int) (n:int) (p:int).
    (int_mul:int->int->int) ((m:int) rem (p:int)) ((n:int) rem (p:int)) rem
    (p:int) =
    (int_mul:int->int->int) (m:int) (n:int) rem (p:int) [1]
proof
  let m n p be int;
  ((m:int) rem (p:int) == (m:int))
  ((int_mod:int->int->int->bool) (p:int)) /\
  ((n:int) rem (p:int) == (n:int))
  ((int_mod:int->int->int->bool) (p:int)) [2]
    by REWRITE_TAC [INT_REM_MOD_SELF];
  ((int_mul:int->int->int) ((m:int) rem (p:int)) ((n:int) rem (p:int)) ==
   (int_mul:int->int->int) (m:int) (n:int))
  ((int_mod:int->int->int->bool) (p:int)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (INTEGER_RULE
     (parse_term
        "(x:int == x') (mod n) /\\ (y == y') (mod n)\n    ==> (x * y == x' * y') (mod n)"))),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_REM_EQ]),3;
|miz}));;

let INT_POW_REM = Miz3_inline.prove
 (`!m n p. ((m rem p) pow n) rem p = (m pow n) rem p`,
  ("@binding:int.ml:1477:4:INT_POW_REM:0", {miz|!(m:int) (n:num) (p:int).
    (int_pow:int->num->int) ((m:int) rem (p:int)) (n:num) rem (p:int) =
    (int_pow:int->num->int) (m:int) (n:num) rem (p:int) [1]
proof
  let m be int;
  !(p:int).
      (int_pow:int->num->int) ((m:int) rem (p:int)) 0 rem (p:int) =
      (int_pow:int->num->int) (m:int) 0 rem (p:int) [2]
    by REWRITE_TAC [INT_POW];
  !(n:num).
      (!(p:int).
           (int_pow:int->num->int) ((m:int) rem (p:int)) (n:num) rem
           (p:int) =
           (int_pow:int->num->int) (m:int) (n:num) rem (p:int))
      ==> (!(p:int).
               (int_pow:int->num->int) ((m:int) rem (p:int))
               ((SUC:num->num) (n:num)) rem
               (p:int) =
               (int_pow:int->num->int) (m:int) ((SUC:num->num) (n:num)) rem
               (p:int)) [3]
  proof
    let n be num;
    assume !(p:int).
               (int_pow:int->num->int) ((m:int) rem (p:int)) (n:num) rem
               (p:int) =
               (int_pow:int->num->int) (m:int) (n:num) rem (p:int) [4];
    !(p:int).
        (int_mul:int->int->int) ((m:int) rem (p:int))
        ((int_pow:int->num->int) ((m:int) rem (p:int)) (n:num)) rem
        (p:int) =
        (int_mul:int->int->int) (m:int)
        ((int_pow:int->num->int) (m:int) (n:num)) rem
        (p:int) [5]
    proof
      let p be int;
      (int_mul:int->int->int) ((m:int) rem (p:int))
      ((int_pow:int->num->int) (m:int) (n:num) rem (p:int)) rem
      (p:int) =
      (int_mul:int->int->int) (m:int)
      ((int_pow:int->num->int) (m:int) (n:num)) rem
      (p:int) [6] by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [INT_MUL_REM]),4;
      (int_mul:int->int->int) ((m:int) rem (p:int) rem (p:int))
      ((int_pow:int->num->int) (m:int) (n:num) rem (p:int)) rem
      (p:int) =
      (int_mul:int->int->int) (m:int)
      ((int_pow:int->num->int) (m:int) (n:num)) rem
      (p:int) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_REM_REM]),4,6;
      (int_mul:int->int->int) ((m:int) rem (p:int) rem (p:int))
      ((int_pow:int->num->int) ((m:int) rem (p:int)) (n:num) rem
       (p:int)) rem
      (p:int) =
      (int_mul:int->int->int) (m:int)
      ((int_pow:int->num->int) (m:int) (n:num)) rem
      (p:int) [8] by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM INT_MUL_REM]),4,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_POW]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let INT_OF_NUM_DIV,INT_OF_NUM_REM = ((Miz3_inline.theorem "@binding:int.ml:1484:4:INT_OF_NUM_DIV:0" {miz|!(m:num) (n:num).
    (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
    (int_of_num:num->int)((m:num) DIV (n:num)) [1]
proof
  !(m:num) (n:num).
      (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
      (int_of_num:num->int)((m:num) DIV (n:num)) /\
      (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
      (int_of_num:num->int)((m:num) MOD (n:num)) [2]
  proof
    let m n be num;
    (n:num) = 0
    ==> (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
        (int_of_num:num->int)((m:num) DIV (n:num)) /\
        (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
        (int_of_num:num->int)((m:num) MOD (n:num)) [3]
    proof
      assume (n:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0; DIV_ZERO; MOD_ZERO]),4;
    ~((n:num) = 0)
    ==> (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
        (int_of_num:num->int)((m:num) DIV (n:num)) /\
        (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
        (int_of_num:num->int)((m:num) MOD (n:num)) [5]
    proof
      assume ~((n:num) = 0) [6];
      (m:num) = (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) /\
      (m:num) MOD (n:num) < (n:num) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIVISION),6,6;
      (int_of_num:num->int)(m:num) =
      (int_of_num:num->int)((m:num) DIV (n:num) * (n:num) +
                            (m:num) MOD (n:num)) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)((m:num) MOD (n:num))) /\
      (int_lt:int->int->bool)
      ((int_of_num:num->int)((m:num) MOD (n:num)))
      ((int_of_num:num->int)(n:num)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_POS; INT_OF_NUM_EQ; INT_OF_NUM_LT]),6,7;
      (int_of_num:num->int)(m:num) =
      (int_add:int->int->int)
      ((int_mul:int->int->int)
       ((int_of_num:num->int)((m:num) DIV (n:num)))
      ((int_of_num:num->int)(n:num)))
      ((int_of_num:num->int)((m:num) MOD (n:num))) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)((m:num) MOD (n:num))) /\
      (int_lt:int->int->bool)
      ((int_of_num:num->int)((m:num) MOD (n:num)))
      ((int_abs:int->int) ((int_of_num:num->int)(n:num))) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_ABS_NUM]),6,8;
      (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
      (int_of_num:num->int)((m:num) DIV (n:num)) /\
      (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
      (int_of_num:num->int)((m:num) MOD (n:num)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0; DIV_ZERO; MOD_ZERO]),6,10;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
  (!(m:num) (n:num).
       (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
       (int_of_num:num->int)((m:num) DIV (n:num))) /\
  (!(m:num) (n:num).
       (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
       (int_of_num:num->int)((m:num) MOD (n:num))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n. &m div &n = &(m DIV n)) /\\\n   (!m n. &m rem &n = &(m MOD n))") (ACCEPT_TAC o CONJUNCT1)),11;
|miz}),(Miz3_inline.theorem "@binding:int.ml:1484:19:INT_OF_NUM_REM:0" {miz|!(m:num) (n:num).
    (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
    (int_of_num:num->int)((m:num) MOD (n:num)) [1]
proof
  !(m:num) (n:num).
      (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
      (int_of_num:num->int)((m:num) DIV (n:num)) /\
      (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
      (int_of_num:num->int)((m:num) MOD (n:num)) [2]
  proof
    let m n be num;
    (n:num) = 0
    ==> (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
        (int_of_num:num->int)((m:num) DIV (n:num)) /\
        (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
        (int_of_num:num->int)((m:num) MOD (n:num)) [3]
    proof
      assume (n:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0; DIV_ZERO; MOD_ZERO]),4;
    ~((n:num) = 0)
    ==> (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
        (int_of_num:num->int)((m:num) DIV (n:num)) /\
        (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
        (int_of_num:num->int)((m:num) MOD (n:num)) [5]
    proof
      assume ~((n:num) = 0) [6];
      (m:num) = (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) /\
      (m:num) MOD (n:num) < (n:num) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIVISION),6,6;
      (int_of_num:num->int)(m:num) =
      (int_of_num:num->int)((m:num) DIV (n:num) * (n:num) +
                            (m:num) MOD (n:num)) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)((m:num) MOD (n:num))) /\
      (int_lt:int->int->bool)
      ((int_of_num:num->int)((m:num) MOD (n:num)))
      ((int_of_num:num->int)(n:num)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_POS; INT_OF_NUM_EQ; INT_OF_NUM_LT]),6,7;
      (int_of_num:num->int)(m:num) =
      (int_add:int->int->int)
      ((int_mul:int->int->int)
       ((int_of_num:num->int)((m:num) DIV (n:num)))
      ((int_of_num:num->int)(n:num)))
      ((int_of_num:num->int)((m:num) MOD (n:num))) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)((m:num) MOD (n:num))) /\
      (int_lt:int->int->bool)
      ((int_of_num:num->int)((m:num) MOD (n:num)))
      ((int_abs:int->int) ((int_of_num:num->int)(n:num))) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_ABS_NUM]),6,8;
      (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
      (int_of_num:num->int)((m:num) DIV (n:num)) /\
      (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
      (int_of_num:num->int)((m:num) MOD (n:num)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0; DIV_ZERO; MOD_ZERO]),6,10;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
  (!(m:num) (n:num).
       (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
       (int_of_num:num->int)((m:num) DIV (n:num))) /\
  (!(m:num) (n:num).
       (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
       (int_of_num:num->int)((m:num) MOD (n:num))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n. &m div &n = &(m DIV n)) /\\\n   (!m n. &m rem &n = &(m MOD n))") (ACCEPT_TAC o CONJUNCT2)),11;
|miz}));;

let INT_DIV_REFL,INT_REM_REFL = ((Miz3_inline.theorem "@binding:int.ml:1495:4:INT_DIV_REFL:0" {miz|!(n:int).
    (n:int) div (n:int) =
    (if (n:int) = (int_of_num:num->int)0
     then (int_of_num:num->int)0
     else (int_of_num:num->int)1) [1]
proof
  !(n:int).
      (n:int) div (n:int) =
      (if (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_of_num:num->int)1) /\
      (n:int) rem (n:int) = (int_of_num:num->int)0 [2]
  proof
    let n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (n:int) div (n:int) = (int_of_num:num->int)0 /\
        (n:int) rem (n:int) = (int_of_num:num->int)0 [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [INT_DIV_0; INT_REM_0]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (n:int) div (n:int) = (int_of_num:num->int)1 /\
        (n:int) rem (n:int) = (int_of_num:num->int)0 [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (n:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)1) (n:int))
      ((int_of_num:num->int)0) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)0) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_abs:int->int) (n:int)) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),6;
      (n:int) div (n:int) = (int_of_num:num->int)1 /\
      (n:int) rem (n:int) = (int_of_num:num->int)0 [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),6,8;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  (!(n:int).
       (n:int) div (n:int) =
       (if (n:int) = (int_of_num:num->int)0
        then (int_of_num:num->int)0
        else (int_of_num:num->int)1)) /\
  (!(n:int). (n:int) rem (n:int) = (int_of_num:num->int)0) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n. n div n = if n = &0 then &0 else &1) /\\\n   (!n. n rem n = &0)") (ACCEPT_TAC o CONJUNCT1)),9;
|miz}),(Miz3_inline.theorem "@binding:int.ml:1495:17:INT_REM_REFL:0" {miz|!(n:int). (n:int) rem (n:int) = (int_of_num:num->int)0 [1]
proof
  !(n:int).
      (n:int) div (n:int) =
      (if (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_of_num:num->int)1) /\
      (n:int) rem (n:int) = (int_of_num:num->int)0 [2]
  proof
    let n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (n:int) div (n:int) = (int_of_num:num->int)0 /\
        (n:int) rem (n:int) = (int_of_num:num->int)0 [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [INT_DIV_0; INT_REM_0]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (n:int) div (n:int) = (int_of_num:num->int)1 /\
        (n:int) rem (n:int) = (int_of_num:num->int)0 [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (n:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)1) (n:int))
      ((int_of_num:num->int)0) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)0) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_abs:int->int) (n:int)) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),6;
      (n:int) div (n:int) = (int_of_num:num->int)1 /\
      (n:int) rem (n:int) = (int_of_num:num->int)0 [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),6,8;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  (!(n:int).
       (n:int) div (n:int) =
       (if (n:int) = (int_of_num:num->int)0
        then (int_of_num:num->int)0
        else (int_of_num:num->int)1)) /\
  (!(n:int). (n:int) rem (n:int) = (int_of_num:num->int)0) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n. n div n = if n = &0 then &0 else &1) /\\\n   (!n. n rem n = &0)") (ACCEPT_TAC o CONJUNCT2)),9;
|miz}));;

let INT_DIV_LNEG,INT_REM_LNEG = ((Miz3_inline.theorem "@binding:int.ml:1502:4:INT_DIV_LNEG:0" {miz|!(m:int) (n:int).
    (int_neg:int->int) (m:int) div (n:int) =
    (if (m:int) rem (n:int) = (int_of_num:num->int)0
     then (int_neg:int->int) ((m:int) div (n:int))
     else (int_sub:int->int->int)
          ((int_neg:int->int) ((m:int) div (n:int)))
          ((int_sgn:int->int) (n:int))) [1]
proof
  !(m:int) (n:int).
      (int_neg:int->int) (m:int) div (n:int) =
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_neg:int->int) ((m:int) div (n:int))
       else (int_sub:int->int->int)
            ((int_neg:int->int) ((m:int) div (n:int)))
            ((int_sgn:int->int) (n:int))) /\
      (int_neg:int->int) (m:int) rem (n:int) =
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) [2]
  proof
    let m n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (int_neg:int->int) (m:int) div (n:int) =
        (if (m:int) rem (n:int) = (int_of_num:num->int)0
         then (int_neg:int->int) ((m:int) div (n:int))
         else (int_sub:int->int->int)
              ((int_neg:int->int) ((m:int) div (n:int)))
              ((int_sgn:int->int) (n:int))) /\
        (int_neg:int->int) (m:int) rem (n:int) =
        (if (m:int) rem (n:int) = (int_of_num:num->int)0
         then (int_of_num:num->int)0
         else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
              ((m:int) rem (n:int))) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
      (int_of_num:num->int)0 =
      (if (m:int) = (int_of_num:num->int)0
       then (int_neg:int->int) ((int_of_num:num->int)0)
       else (int_sub:int->int->int)
            ((int_neg:int->int) ((int_of_num:num->int)0))
            ((int_of_num:num->int)0)) /\
      (int_neg:int->int) (m:int) =
      (if (m:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int)
            ((int_abs:int->int) ((int_of_num:num->int)0))
            (m:int)) [5] by MIZ3_HOL_CONTEXT [""] (INT_ARITH_TAC),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0; INT_SGN_0]),4,5;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (int_neg:int->int) (m:int) div (n:int) =
        (if (m:int) rem (n:int) = (int_of_num:num->int)0
         then (int_neg:int->int) ((m:int) div (n:int))
         else (int_sub:int->int->int)
              ((int_neg:int->int) ((m:int) div (n:int)))
              ((int_sgn:int->int) (n:int))) /\
        (int_neg:int->int) (m:int) rem (n:int) =
        (if (m:int) rem (n:int) = (int_of_num:num->int)0
         then (int_of_num:num->int)0
         else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
              ((m:int) rem (n:int))) [6]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [7];
      (m:int) rem (n:int) = (int_of_num:num->int)0
      ==> (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
          ((m:int) rem (n:int)) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((m:int) rem (n:int)) /\
          (int_lt:int->int->bool) ((m:int) rem (n:int))
          ((int_abs:int->int) (n:int))
      ==> (int_neg:int->int) (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int)
           ((int_neg:int->int) ((m:int) div (n:int)))
          (n:int))
          (if (T:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          (if (T:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_lt:int->int->bool)
          (if (T:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int)))
          ((int_abs:int->int) (n:int)) [8]
      proof
        assume (m:int) rem (n:int) = (int_of_num:num->int)0 [9];
        (m:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
        ((int_of_num:num->int)0) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_of_num:num->int)0) /\
        (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_abs:int->int) (n:int))
        ==> (int_neg:int->int) (m:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int)
             ((int_neg:int->int) ((m:int) div (n:int)))
            (n:int))
            ((int_of_num:num->int)0) /\
            (int_le:int->int->bool) ((int_of_num:num->int)0)
            ((int_of_num:num->int)0) /\
            (int_lt:int->int->bool) ((int_of_num:num->int)0)
            ((int_abs:int->int) (n:int)) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_INT_ARITH_TAC),7,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [INT_SGN_ABS_ALT;
  INT_ARITH
    (parse_term "--m:int = (--x - y) * z + w <=> m = x * z + y * z - w")]),7,9,10;
      ~((m:int) rem (n:int) = (int_of_num:num->int)0)
      ==> (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
          ((m:int) rem (n:int)) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((m:int) rem (n:int)) /\
          (int_lt:int->int->bool) ((m:int) rem (n:int))
          ((int_abs:int->int) (n:int))
      ==> (int_neg:int->int) (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int)
           ((int_sub:int->int->int)
            ((int_neg:int->int) ((m:int) div (n:int)))
           ((int_sgn:int->int) (n:int)))
          (n:int))
          (if (F:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          (if (F:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_lt:int->int->bool)
          (if (F:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int)))
          ((int_abs:int->int) (n:int)) [11]
      proof
        assume ~((m:int) rem (n:int) = (int_of_num:num->int)0) [12];
        (m:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
        ((m:int) rem (n:int)) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((m:int) rem (n:int)) /\
        (int_lt:int->int->bool) ((m:int) rem (n:int))
        ((int_abs:int->int) (n:int))
        ==> (m:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
            ((int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int)))) /\
            (int_le:int->int->bool) ((int_of_num:num->int)0)
            ((int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) /\
            (int_lt:int->int->bool)
            ((int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int)))
            ((int_abs:int->int) (n:int)) [13]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_INT_ARITH_TAC),7,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [INT_SGN_ABS_ALT;
  INT_ARITH
    (parse_term "--m:int = (--x - y) * z + w <=> m = x * z + y * z - w")]),7,12,13;
      (m:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
      ((m:int) rem (n:int)) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((m:int) rem (n:int)) /\
      (int_lt:int->int->bool) ((m:int) rem (n:int))
      ((int_abs:int->int) (n:int))
      ==> (int_neg:int->int) (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int)
           (if (m:int) rem (n:int) = (int_of_num:num->int)0
            then (int_neg:int->int) ((m:int) div (n:int))
            else (int_sub:int->int->int)
                 ((int_neg:int->int) ((m:int) div (n:int)))
                 ((int_sgn:int->int) (n:int)))
          (n:int))
          (if (m:int) rem (n:int) = (int_of_num:num->int)0
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          (if (m:int) rem (n:int) = (int_of_num:num->int)0
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_lt:int->int->bool)
          (if (m:int) rem (n:int) = (int_of_num:num->int)0
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int)))
          ((int_abs:int->int) (n:int)) [14]
        by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),7,8,11;
      (int_neg:int->int) (m:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int)
       (if (m:int) rem (n:int) = (int_of_num:num->int)0
        then (int_neg:int->int) ((m:int) div (n:int))
        else (int_sub:int->int->int)
             ((int_neg:int->int) ((m:int) div (n:int)))
             ((int_sgn:int->int) (n:int)))
      (n:int))
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) /\
      (int_lt:int->int->bool)
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int)))
      ((int_abs:int->int) (n:int)) [15]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "m:int"))) (MATCH_MP INT_DIVISION))),7,14;
      (int_neg:int->int) (m:int) div (n:int) =
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_neg:int->int) ((m:int) div (n:int))
       else (int_sub:int->int->int)
            ((int_neg:int->int) ((m:int) div (n:int)))
            ((int_sgn:int->int) (n:int))) /\
      (int_neg:int->int) (m:int) rem (n:int) =
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),7,15;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),7,16;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,6;
  (!(m:int) (n:int).
       (int_neg:int->int) (m:int) div (n:int) =
       (if (m:int) rem (n:int) = (int_of_num:num->int)0
        then (int_neg:int->int) ((m:int) div (n:int))
        else (int_sub:int->int->int)
             ((int_neg:int->int) ((m:int) div (n:int)))
             ((int_sgn:int->int) (n:int)))) /\
  (!(m:int) (n:int).
       (int_neg:int->int) (m:int) rem (n:int) =
       (if (m:int) rem (n:int) = (int_of_num:num->int)0
        then (int_of_num:num->int)0
        else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
             ((m:int) rem (n:int)))) [17]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n. --m div n =\n          if m rem n = &0 then --(m div n) else --(m div n) - int_sgn n) /\\\n   (!m n. --m rem n =\n          if m rem n = &0 then &0 else abs n - m rem n)") (ACCEPT_TAC o CONJUNCT1)),17;
|miz}),(Miz3_inline.theorem "@binding:int.ml:1502:17:INT_REM_LNEG:0" {miz|!(m:int) (n:int).
    (int_neg:int->int) (m:int) rem (n:int) =
    (if (m:int) rem (n:int) = (int_of_num:num->int)0
     then (int_of_num:num->int)0
     else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
          ((m:int) rem (n:int))) [1]
proof
  !(m:int) (n:int).
      (int_neg:int->int) (m:int) div (n:int) =
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_neg:int->int) ((m:int) div (n:int))
       else (int_sub:int->int->int)
            ((int_neg:int->int) ((m:int) div (n:int)))
            ((int_sgn:int->int) (n:int))) /\
      (int_neg:int->int) (m:int) rem (n:int) =
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) [2]
  proof
    let m n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (int_neg:int->int) (m:int) div (n:int) =
        (if (m:int) rem (n:int) = (int_of_num:num->int)0
         then (int_neg:int->int) ((m:int) div (n:int))
         else (int_sub:int->int->int)
              ((int_neg:int->int) ((m:int) div (n:int)))
              ((int_sgn:int->int) (n:int))) /\
        (int_neg:int->int) (m:int) rem (n:int) =
        (if (m:int) rem (n:int) = (int_of_num:num->int)0
         then (int_of_num:num->int)0
         else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
              ((m:int) rem (n:int))) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
      (int_of_num:num->int)0 =
      (if (m:int) = (int_of_num:num->int)0
       then (int_neg:int->int) ((int_of_num:num->int)0)
       else (int_sub:int->int->int)
            ((int_neg:int->int) ((int_of_num:num->int)0))
            ((int_of_num:num->int)0)) /\
      (int_neg:int->int) (m:int) =
      (if (m:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int)
            ((int_abs:int->int) ((int_of_num:num->int)0))
            (m:int)) [5] by MIZ3_HOL_CONTEXT [""] (INT_ARITH_TAC),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0; INT_SGN_0]),4,5;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (int_neg:int->int) (m:int) div (n:int) =
        (if (m:int) rem (n:int) = (int_of_num:num->int)0
         then (int_neg:int->int) ((m:int) div (n:int))
         else (int_sub:int->int->int)
              ((int_neg:int->int) ((m:int) div (n:int)))
              ((int_sgn:int->int) (n:int))) /\
        (int_neg:int->int) (m:int) rem (n:int) =
        (if (m:int) rem (n:int) = (int_of_num:num->int)0
         then (int_of_num:num->int)0
         else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
              ((m:int) rem (n:int))) [6]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [7];
      (m:int) rem (n:int) = (int_of_num:num->int)0
      ==> (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
          ((m:int) rem (n:int)) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((m:int) rem (n:int)) /\
          (int_lt:int->int->bool) ((m:int) rem (n:int))
          ((int_abs:int->int) (n:int))
      ==> (int_neg:int->int) (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int)
           ((int_neg:int->int) ((m:int) div (n:int)))
          (n:int))
          (if (T:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          (if (T:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_lt:int->int->bool)
          (if (T:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int)))
          ((int_abs:int->int) (n:int)) [8]
      proof
        assume (m:int) rem (n:int) = (int_of_num:num->int)0 [9];
        (m:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
        ((int_of_num:num->int)0) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_of_num:num->int)0) /\
        (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_abs:int->int) (n:int))
        ==> (int_neg:int->int) (m:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int)
             ((int_neg:int->int) ((m:int) div (n:int)))
            (n:int))
            ((int_of_num:num->int)0) /\
            (int_le:int->int->bool) ((int_of_num:num->int)0)
            ((int_of_num:num->int)0) /\
            (int_lt:int->int->bool) ((int_of_num:num->int)0)
            ((int_abs:int->int) (n:int)) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_INT_ARITH_TAC),7,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [INT_SGN_ABS_ALT;
  INT_ARITH
    (parse_term "--m:int = (--x - y) * z + w <=> m = x * z + y * z - w")]),7,9,10;
      ~((m:int) rem (n:int) = (int_of_num:num->int)0)
      ==> (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
          ((m:int) rem (n:int)) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((m:int) rem (n:int)) /\
          (int_lt:int->int->bool) ((m:int) rem (n:int))
          ((int_abs:int->int) (n:int))
      ==> (int_neg:int->int) (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int)
           ((int_sub:int->int->int)
            ((int_neg:int->int) ((m:int) div (n:int)))
           ((int_sgn:int->int) (n:int)))
          (n:int))
          (if (F:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          (if (F:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_lt:int->int->bool)
          (if (F:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int)))
          ((int_abs:int->int) (n:int)) [11]
      proof
        assume ~((m:int) rem (n:int) = (int_of_num:num->int)0) [12];
        (m:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
        ((m:int) rem (n:int)) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((m:int) rem (n:int)) /\
        (int_lt:int->int->bool) ((m:int) rem (n:int))
        ((int_abs:int->int) (n:int))
        ==> (m:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
            ((int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int)))) /\
            (int_le:int->int->bool) ((int_of_num:num->int)0)
            ((int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) /\
            (int_lt:int->int->bool)
            ((int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int)))
            ((int_abs:int->int) (n:int)) [13]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_INT_ARITH_TAC),7,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [INT_SGN_ABS_ALT;
  INT_ARITH
    (parse_term "--m:int = (--x - y) * z + w <=> m = x * z + y * z - w")]),7,12,13;
      (m:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
      ((m:int) rem (n:int)) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((m:int) rem (n:int)) /\
      (int_lt:int->int->bool) ((m:int) rem (n:int))
      ((int_abs:int->int) (n:int))
      ==> (int_neg:int->int) (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int)
           (if (m:int) rem (n:int) = (int_of_num:num->int)0
            then (int_neg:int->int) ((m:int) div (n:int))
            else (int_sub:int->int->int)
                 ((int_neg:int->int) ((m:int) div (n:int)))
                 ((int_sgn:int->int) (n:int)))
          (n:int))
          (if (m:int) rem (n:int) = (int_of_num:num->int)0
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          (if (m:int) rem (n:int) = (int_of_num:num->int)0
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_lt:int->int->bool)
          (if (m:int) rem (n:int) = (int_of_num:num->int)0
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int)))
          ((int_abs:int->int) (n:int)) [14]
        by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),7,8,11;
      (int_neg:int->int) (m:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int)
       (if (m:int) rem (n:int) = (int_of_num:num->int)0
        then (int_neg:int->int) ((m:int) div (n:int))
        else (int_sub:int->int->int)
             ((int_neg:int->int) ((m:int) div (n:int)))
             ((int_sgn:int->int) (n:int)))
      (n:int))
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) /\
      (int_lt:int->int->bool)
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int)))
      ((int_abs:int->int) (n:int)) [15]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "m:int"))) (MATCH_MP INT_DIVISION))),7,14;
      (int_neg:int->int) (m:int) div (n:int) =
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_neg:int->int) ((m:int) div (n:int))
       else (int_sub:int->int->int)
            ((int_neg:int->int) ((m:int) div (n:int)))
            ((int_sgn:int->int) (n:int))) /\
      (int_neg:int->int) (m:int) rem (n:int) =
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),7,15;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),7,16;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,6;
  (!(m:int) (n:int).
       (int_neg:int->int) (m:int) div (n:int) =
       (if (m:int) rem (n:int) = (int_of_num:num->int)0
        then (int_neg:int->int) ((m:int) div (n:int))
        else (int_sub:int->int->int)
             ((int_neg:int->int) ((m:int) div (n:int)))
             ((int_sgn:int->int) (n:int)))) /\
  (!(m:int) (n:int).
       (int_neg:int->int) (m:int) rem (n:int) =
       (if (m:int) rem (n:int) = (int_of_num:num->int)0
        then (int_of_num:num->int)0
        else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
             ((m:int) rem (n:int)))) [17]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n. --m div n =\n          if m rem n = &0 then --(m div n) else --(m div n) - int_sgn n) /\\\n   (!m n. --m rem n =\n          if m rem n = &0 then &0 else abs n - m rem n)") (ACCEPT_TAC o CONJUNCT2)),17;
|miz}));;

let INT_DIV_NEG2 = Miz3_inline.prove
 (`!m n. --m div --n = if m rem n = &0 then m div n else m div n + int_sgn n`,
  ("@binding:int.ml:1517:4:INT_DIV_NEG2:0", {miz|!(m:int) (n:int).
    (int_neg:int->int) (m:int) div (int_neg:int->int) (n:int) =
    (if (m:int) rem (n:int) = (int_of_num:num->int)0
     then (m:int) div (n:int)
     else (int_add:int->int->int) ((m:int) div (n:int))
          ((int_sgn:int->int) (n:int))) [1]
proof
  !(m:int) (n:int).
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_neg:int->int)
            ((int_neg:int->int) ((m:int) div (n:int)))
       else (int_sub:int->int->int)
            ((int_neg:int->int)
            ((int_neg:int->int) ((m:int) div (n:int))))
            ((int_neg:int->int) ((int_sgn:int->int) (n:int)))) =
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (m:int) div (n:int)
       else (int_add:int->int->int) ((m:int) div (n:int))
            ((int_sgn:int->int) (n:int))) [2] by INT_ARITH_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_DIV_RNEG; INT_DIV_LNEG; INT_SGN_NEG; INT_REM_RNEG]),2;
|miz}));;

let INT_REM_NEG2 = Miz3_inline.prove
 (`!m n. --m rem --n = if m rem n = &0 then &0 else abs n - m rem n`,
  ("@binding:int.ml:1522:4:INT_REM_NEG2:0", {miz|!(m:int) (n:int).
    (int_neg:int->int) (m:int) rem (int_neg:int->int) (n:int) =
    (if (m:int) rem (n:int) = (int_of_num:num->int)0
     then (int_of_num:num->int)0
     else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
          ((m:int) rem (n:int))) [1]
proof
  !(m:int) (n:int).
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int)
            ((int_abs:int->int) ((int_neg:int->int) (n:int)))
            ((m:int) rem (n:int))) =
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) [2] by INT_ARITH_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_REM_LNEG; INT_REM_RNEG]),2;
|miz}));;

let INT_DIV_1,INT_REM_1 = ((Miz3_inline.theorem "@binding:int.ml:1526:4:INT_DIV_1:0" {miz|!(n:int). (n:int) div (int_of_num:num->int)1 = (n:int) [1]
proof
  !(n:int).
      (n:int) div (int_of_num:num->int)1 = (n:int) /\
      (n:int) rem (int_of_num:num->int)1 = (int_of_num:num->int)0 [2]
  proof
    let n be int;
    (n:int) =
    (int_add:int->int->int)
    ((int_mul:int->int->int) (n:int) ((int_of_num:num->int)1))
    ((int_of_num:num->int)0) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_of_num:num->int)0) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_abs:int->int) ((int_of_num:num->int)1)) [3] by INT_ARITH_TAC;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),3;
  (!(n:int). (n:int) div (int_of_num:num->int)1 = (n:int)) /\
  (!(n:int).
       (n:int) rem (int_of_num:num->int)1 = (int_of_num:num->int)0) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "(!n. n div &1 = n) /\\\n   (!n. n rem &1 = &0)") (ACCEPT_TAC o CONJUNCT1)),4;
|miz}),(Miz3_inline.theorem "@binding:int.ml:1526:14:INT_REM_1:0" {miz|!(n:int). (n:int) rem (int_of_num:num->int)1 = (int_of_num:num->int)0 [1]
proof
  !(n:int).
      (n:int) div (int_of_num:num->int)1 = (n:int) /\
      (n:int) rem (int_of_num:num->int)1 = (int_of_num:num->int)0 [2]
  proof
    let n be int;
    (n:int) =
    (int_add:int->int->int)
    ((int_mul:int->int->int) (n:int) ((int_of_num:num->int)1))
    ((int_of_num:num->int)0) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_of_num:num->int)0) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_abs:int->int) ((int_of_num:num->int)1)) [3] by INT_ARITH_TAC;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),3;
  (!(n:int). (n:int) div (int_of_num:num->int)1 = (n:int)) /\
  (!(n:int).
       (n:int) rem (int_of_num:num->int)1 = (int_of_num:num->int)0) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "(!n. n div &1 = n) /\\\n   (!n. n rem &1 = &0)") (ACCEPT_TAC o CONJUNCT2)),4;
|miz}));;

let INT_DIV_MUL,INT_REM_MUL = ((Miz3_inline.theorem "@binding:int.ml:1532:4:INT_DIV_MUL:0" {miz|(!(m:int) (n:int).
     ~((n:int) = (int_of_num:num->int)0)
     ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) = (m:int)) /\
(!(m:int) (n:int).
     ~((m:int) = (int_of_num:num->int)0)
     ==> (int_mul:int->int->int) (m:int) (n:int) div (m:int) = (n:int)) [1]
proof
  ((!(m:int) (n:int).
        ~((n:int) = (int_of_num:num->int)0)
        ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
            (m:int))
   ==> (!(m:int) (n:int).
            ~((m:int) = (int_of_num:num->int)0)
            ==> (int_mul:int->int->int) (m:int) (n:int) div (m:int) =
                (n:int))) /\
  ((!(m:int) (n:int).
        (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
        (int_of_num:num->int)0)
   ==> (!(m:int) (n:int).
            (int_mul:int->int->int) (m:int) (n:int) rem (m:int) =
            (int_of_num:num->int)0)) [2] by MESON_TAC [INT_MUL_SYM];
  !(m:int) (n:int).
      (~((n:int) = (int_of_num:num->int)0)
       ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
           (m:int)) /\
      (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
      (int_of_num:num->int)0 [3]
  proof
    let m n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (~((n:int) = (int_of_num:num->int)0)
         ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
             (m:int)) /\
        (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
        (int_of_num:num->int)0 [4]
    proof
      assume (n:int) = (int_of_num:num->int)0 [5];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_REM_0; INT_MUL_RZERO]),5;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (~((n:int) = (int_of_num:num->int)0)
         ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
             (m:int)) /\
        (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
        (int_of_num:num->int)0 [6]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [7];
      (int_mul:int->int->int) (m:int) (n:int) =
      (int_add:int->int->int) ((int_mul:int->int->int) (m:int) (n:int))
      ((int_of_num:num->int)0) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)0) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_abs:int->int) (n:int)) [8]
        by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),7;
      (int_mul:int->int->int) (m:int) (n:int) div (n:int) = (m:int) /\
      (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
      (int_of_num:num->int)0 [9]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),7,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_REM_0; INT_MUL_RZERO]),7,9;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),4,6;
  (!(m:int) (n:int).
       ~((n:int) = (int_of_num:num->int)0)
       ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
           (m:int)) /\
  (!(m:int) (n:int).
       (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
       (int_of_num:num->int)0) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),3;
  (((!(m:int) (n:int).
         ~((n:int) = (int_of_num:num->int)0)
         ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
             (m:int))
    ==> (!(m:int) (n:int).
             ~((m:int) = (int_of_num:num->int)0)
             ==> (int_mul:int->int->int) (m:int) (n:int) div (m:int) =
                 (n:int))) /\
   ((!(m:int) (n:int).
         (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
         (int_of_num:num->int)0)
    ==> (!(m:int) (n:int).
             (int_mul:int->int->int) (m:int) (n:int) rem (m:int) =
             (int_of_num:num->int)0))) /\
  (!(m:int) (n:int).
       ~((n:int) = (int_of_num:num->int)0)
       ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
           (m:int)) /\
  (!(m:int) (n:int).
       (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
       (int_of_num:num->int)0) [11]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,10;
  ((!(m:int) (n:int).
        ~((n:int) = (int_of_num:num->int)0)
        ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
            (m:int)) /\
   (!(m:int) (n:int).
        ~((m:int) = (int_of_num:num->int)0)
        ==> (int_mul:int->int->int) (m:int) (n:int) div (m:int) =
            (n:int))) /\
  (!(m:int) (n:int).
       (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
       (int_of_num:num->int)0) /\
  (!(m:int) (n:int).
       (int_mul:int->int->int) (m:int) (n:int) rem (m:int) =
       (int_of_num:num->int)0) [12]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "((p ==> p') /\\ (q ==> q')) /\\ p /\\ q ==> (p /\\ p') /\\ (q /\\ q')"))),11;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "((!m n. ~(n = &0) ==> (m * n) div n = m) /\\\n    (!m n. ~(m = &0) ==> (m * n) div m = n)) /\\\n   ((!m n. (m * n) rem n = &0) /\\\n    (!m n. (m * n) rem m = &0))") (ACCEPT_TAC o CONJUNCT1)),12;
|miz}),(Miz3_inline.theorem "@binding:int.ml:1532:16:INT_REM_MUL:0" {miz|(!(m:int) (n:int).
     (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
     (int_of_num:num->int)0) /\
(!(m:int) (n:int).
     (int_mul:int->int->int) (m:int) (n:int) rem (m:int) =
     (int_of_num:num->int)0) [1]
proof
  ((!(m:int) (n:int).
        ~((n:int) = (int_of_num:num->int)0)
        ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
            (m:int))
   ==> (!(m:int) (n:int).
            ~((m:int) = (int_of_num:num->int)0)
            ==> (int_mul:int->int->int) (m:int) (n:int) div (m:int) =
                (n:int))) /\
  ((!(m:int) (n:int).
        (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
        (int_of_num:num->int)0)
   ==> (!(m:int) (n:int).
            (int_mul:int->int->int) (m:int) (n:int) rem (m:int) =
            (int_of_num:num->int)0)) [2] by MESON_TAC [INT_MUL_SYM];
  !(m:int) (n:int).
      (~((n:int) = (int_of_num:num->int)0)
       ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
           (m:int)) /\
      (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
      (int_of_num:num->int)0 [3]
  proof
    let m n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (~((n:int) = (int_of_num:num->int)0)
         ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
             (m:int)) /\
        (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
        (int_of_num:num->int)0 [4]
    proof
      assume (n:int) = (int_of_num:num->int)0 [5];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_REM_0; INT_MUL_RZERO]),5;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (~((n:int) = (int_of_num:num->int)0)
         ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
             (m:int)) /\
        (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
        (int_of_num:num->int)0 [6]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [7];
      (int_mul:int->int->int) (m:int) (n:int) =
      (int_add:int->int->int) ((int_mul:int->int->int) (m:int) (n:int))
      ((int_of_num:num->int)0) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)0) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_abs:int->int) (n:int)) [8]
        by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),7;
      (int_mul:int->int->int) (m:int) (n:int) div (n:int) = (m:int) /\
      (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
      (int_of_num:num->int)0 [9]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),7,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_REM_0; INT_MUL_RZERO]),7,9;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),4,6;
  (!(m:int) (n:int).
       ~((n:int) = (int_of_num:num->int)0)
       ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
           (m:int)) /\
  (!(m:int) (n:int).
       (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
       (int_of_num:num->int)0) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),3;
  (((!(m:int) (n:int).
         ~((n:int) = (int_of_num:num->int)0)
         ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
             (m:int))
    ==> (!(m:int) (n:int).
             ~((m:int) = (int_of_num:num->int)0)
             ==> (int_mul:int->int->int) (m:int) (n:int) div (m:int) =
                 (n:int))) /\
   ((!(m:int) (n:int).
         (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
         (int_of_num:num->int)0)
    ==> (!(m:int) (n:int).
             (int_mul:int->int->int) (m:int) (n:int) rem (m:int) =
             (int_of_num:num->int)0))) /\
  (!(m:int) (n:int).
       ~((n:int) = (int_of_num:num->int)0)
       ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
           (m:int)) /\
  (!(m:int) (n:int).
       (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
       (int_of_num:num->int)0) [11]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,10;
  ((!(m:int) (n:int).
        ~((n:int) = (int_of_num:num->int)0)
        ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
            (m:int)) /\
   (!(m:int) (n:int).
        ~((m:int) = (int_of_num:num->int)0)
        ==> (int_mul:int->int->int) (m:int) (n:int) div (m:int) =
            (n:int))) /\
  (!(m:int) (n:int).
       (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
       (int_of_num:num->int)0) /\
  (!(m:int) (n:int).
       (int_mul:int->int->int) (m:int) (n:int) rem (m:int) =
       (int_of_num:num->int)0) [12]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "((p ==> p') /\\ (q ==> q')) /\\ p /\\ q ==> (p /\\ p') /\\ (q /\\ q')"))),11;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "((!m n. ~(n = &0) ==> (m * n) div n = m) /\\\n    (!m n. ~(m = &0) ==> (m * n) div m = n)) /\\\n   ((!m n. (m * n) rem n = &0) /\\\n    (!m n. (m * n) rem m = &0))") (ACCEPT_TAC o CONJUNCT2)),12;
|miz}));;

let INT_DIV_LT_EQ = Miz3_inline.prove
 (`!a b c. &0 < a ==> (b div a < c <=> b < a * c)`,
  ("@binding:int.ml:1544:4:INT_DIV_LT_EQ:0", {miz|!(a:int) (b:int) (c:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (a:int)
    ==> (int_lt:int->int->bool) ((b:int) div (a:int)) (c:int) =
        (int_lt:int->int->bool) (b:int)
        ((int_mul:int->int->int) (a:int) (c:int)) [1]
proof
  !(n:num) (b:int) (c:int).
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)(n:num))
      ==> (int_lt:int->int->bool)
          ((b:int) div (int_of_num:num->int)(n:num))
          (c:int) =
          (int_lt:int->int->bool) (b:int)
          ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
          (c:int)) [2]
  proof
    let n be num;
    0 < (n:num)
    ==> (!(b:int) (c:int).
             (int_lt:int->int->bool)
             ((b:int) div (int_of_num:num->int)(n:num))
             (c:int) =
             (int_lt:int->int->bool) (b:int)
             ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
             (c:int))) [3]
    proof
      assume 0 < (n:num) [4];
      !(n':num) (n'':num).
          ((n':num) DIV (n:num) < (n'':num)) =
          ((n':num) < (n:num) * (n'':num)) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [RDIV_LT_EQ; LE_1]),4;
      !(n':num).
          (!(n'':num).
               (int_lt:int->int->bool)
               ((int_of_num:num->int)((n':num) DIV (n:num)))
               ((int_of_num:num->int)(n'':num)) =
               (int_lt:int->int->bool) ((int_of_num:num->int)(n':num))
               ((int_of_num:num->int)((n:num) * (n'':num)))) /\
          (!(n'':num).
               (int_lt:int->int->bool)
               ((int_of_num:num->int)((n':num) DIV (n:num)))
               ((int_neg:int->int) ((int_of_num:num->int)(n'':num))) =
               (int_lt:int->int->bool) ((int_of_num:num->int)(n':num))
               ((int_neg:int->int)
               ((int_of_num:num->int)((n:num) * (n'':num))))) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_OF_NUM_LT; INT_ARITH (parse_term "~(&m:int < -- &n)")]),4,5;
      !(n':num).
          (!(n'':num).
               (int_lt:int->int->bool)
               ((int_of_num:num->int)((n':num) DIV (n:num)))
               ((int_of_num:num->int)(n'':num)) =
               (int_lt:int->int->bool) ((int_of_num:num->int)(n':num))
               ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
               ((int_of_num:num->int)(n'':num)))) /\
          (!(n'':num).
               (int_lt:int->int->bool)
               ((int_of_num:num->int)((n':num) DIV (n:num)))
               ((int_neg:int->int) ((int_of_num:num->int)(n'':num))) =
               (int_lt:int->int->bool) ((int_of_num:num->int)(n':num))
               ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
               ((int_neg:int->int) ((int_of_num:num->int)(n'':num))))) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_MUL_RNEG; INT_OF_NUM_MUL]),4,6;
      !(n':num) (c:int).
          (int_lt:int->int->bool)
          ((int_of_num:num->int)(n':num) div
           (int_of_num:num->int)(n:num))
          (c:int) =
          (int_lt:int->int->bool) ((int_of_num:num->int)(n':num))
          ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
          (c:int)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_OF_NUM_DIV; FORALL_INT_CASES]),4,7;
      (!(n':num) (c:int).
           (int_lt:int->int->bool)
           ((int_of_num:num->int)(n':num) div
            (int_of_num:num->int)(n:num))
           (c:int) =
           (int_lt:int->int->bool) ((int_of_num:num->int)(n':num))
           ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
           (c:int)))
      ==> (!(n':num) (c:int).
               (int_lt:int->int->bool)
               ((int_neg:int->int) ((int_of_num:num->int)(n':num)) div
                (int_of_num:num->int)(n:num))
               (c:int) =
               (int_lt:int->int->bool)
               ((int_neg:int->int) ((int_of_num:num->int)(n':num)))
               ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
               (c:int))) [9]
      proof
        assume !(n':num) (c:int).
                   (int_lt:int->int->bool)
                   ((int_of_num:num->int)(n':num) div
                    (int_of_num:num->int)(n:num))
                   (c:int) =
                   (int_lt:int->int->bool)
                   ((int_of_num:num->int)(n':num))
                   ((int_mul:int->int->int)
                    ((int_of_num:num->int)(n:num))
                   (c:int)) [10];
        !(m:num) (c:int).
            (int_lt:int->int->bool)
            ((int_neg:int->int) ((int_of_num:num->int)(m:num)) div
             (int_of_num:num->int)(n:num))
            (c:int) =
            (int_lt:int->int->bool)
            ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
            ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
            (c:int)) [11]
        proof
          let m be num;
          (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
          (int_of_num:num->int)0
          ==> (!(c:int).
                   (int_lt:int->int->bool)
                   ((int_neg:int->int)
                   ((int_of_num:num->int)(m:num) div
                    (int_of_num:num->int)(n:num)))
                   (c:int) =
                   (int_lt:int->int->bool)
                   ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
                   ((int_mul:int->int->int)
                    ((int_of_num:num->int)(n:num))
                   (c:int))) [12]
          proof
            assume (int_of_num:num->int)(m:num) rem
                   (int_of_num:num->int)(n:num) =
                   (int_of_num:num->int)0 [13];
            !(r:int) (q:int).
                (int_of_num:num->int)(m:num) rem
                (int_of_num:num->int)(n:num) =
                (r:int)
                ==> (int_of_num:num->int)(m:num) div
                    (int_of_num:num->int)(n:num) =
                    (q:int)
                ==> (r:int) = (int_of_num:num->int)0
                ==> (~((int_of_num:num->int)(n:num) =
                       (int_of_num:num->int)0)
                     ==> (int_of_num:num->int)(m:num) =
                         (int_add:int->int->int)
                         ((int_mul:int->int->int) (q:int)
                         ((int_of_num:num->int)(n:num)))
                         (r:int) /\
                         (int_le:int->int->bool)
                         ((int_of_num:num->int)0)
                         (r:int) /\
                         (int_lt:int->int->bool) (r:int)
                         ((int_abs:int->int)
                         ((int_of_num:num->int)(n:num))))
                ==> (!(c:int).
                         (int_lt:int->int->bool)
                         ((int_neg:int->int) (q:int))
                         (c:int) =
                         (int_lt:int->int->bool)
                         ((int_neg:int->int)
                         ((int_of_num:num->int)(m:num)))
                         ((int_mul:int->int->int)
                          ((int_of_num:num->int)(n:num))
                         (c:int))) [14]
            proof
              let r q be int;
              assume (int_of_num:num->int)(m:num) rem
                     (int_of_num:num->int)(n:num) =
                     (r:int) [15];
              assume (int_of_num:num->int)(m:num) div
                     (int_of_num:num->int)(n:num) =
                     (q:int) [16];
              assume (r:int) = (int_of_num:num->int)0 [17];
              (int_of_num:num->int)(m:num) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) (q:int)
              ((int_of_num:num->int)(n:num)))
              ((int_of_num:num->int)0) /\
              (int_le:int->int->bool) ((int_of_num:num->int)0)
              ((int_of_num:num->int)0) /\
              (int_lt:int->int->bool) ((int_of_num:num->int)0)
              ((int_abs:int->int) ((int_of_num:num->int)(n:num)))
              ==> (!(c:int).
                       (int_lt:int->int->bool)
                       ((int_neg:int->int) (q:int))
                       (c:int) =
                       (int_lt:int->int->bool)
                       ((int_neg:int->int)
                       ((int_add:int->int->int)
                        ((int_mul:int->int->int) (q:int)
                        ((int_of_num:num->int)(n:num)))
                       ((int_of_num:num->int)0)))
                       ((int_mul:int->int->int)
                        ((int_of_num:num->int)(n:num))
                       (c:int))) [18]
              proof
                assume (int_of_num:num->int)(m:num) =
                       (int_add:int->int->int)
                       ((int_mul:int->int->int) (q:int)
                       ((int_of_num:num->int)(n:num)))
                       ((int_of_num:num->int)0) /\
                       (int_le:int->int->bool) ((int_of_num:num->int)0)
                       ((int_of_num:num->int)0) /\
                       (int_lt:int->int->bool) ((int_of_num:num->int)0)
                       ((int_abs:int->int)
                       ((int_of_num:num->int)(n:num))) [19];
                !(c:int).
                    (int_lt:int->int->bool)
                    ((int_neg:int->int) (q:int))
                    (c:int) =
                    (int_lt:int->int->bool)
                    ((int_mul:int->int->int)
                     ((int_of_num:num->int)(n:num))
                    ((int_neg:int->int) (q:int)))
                    ((int_mul:int->int->int)
                     ((int_of_num:num->int)(n:num))
                    (c:int)) [20]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [INT_LT_LMUL_EQ; INT_OF_NUM_LT]),4,10,17,16,15,19;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_ARITH (parse_term "--(q * &n + &0:int) = &n * --q")]),4,10,17,16,15,19,20;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INT_OF_NUM_EQ; LE_1]),4,10,17,16,15,18;
            (~((int_of_num:num->int)(n:num) = (int_of_num:num->int)0)
             ==> (int_of_num:num->int)(m:num) =
                 (int_add:int->int->int)
                 ((int_mul:int->int->int)
                  ((int_of_num:num->int)(m:num) div
                   (int_of_num:num->int)(n:num))
                 ((int_of_num:num->int)(n:num)))
                 ((int_of_num:num->int)(m:num) rem
                  (int_of_num:num->int)(n:num)) /\
                 (int_le:int->int->bool) ((int_of_num:num->int)0)
                 ((int_of_num:num->int)(m:num) rem
                  (int_of_num:num->int)(n:num)) /\
                 (int_lt:int->int->bool)
                 ((int_of_num:num->int)(m:num) rem
                  (int_of_num:num->int)(n:num))
                 ((int_abs:int->int) ((int_of_num:num->int)(n:num))))
            ==> (!(c:int).
                     (int_lt:int->int->bool)
                     ((int_neg:int->int)
                     ((int_of_num:num->int)(m:num) div
                      (int_of_num:num->int)(n:num)))
                     (c:int) =
                     (int_lt:int->int->bool)
                     ((int_neg:int->int)
                     ((int_of_num:num->int)(m:num)))
                     ((int_mul:int->int->int)
                      ((int_of_num:num->int)(n:num))
                     (c:int))) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY ABBREV_TAC [parse_term "q = &m div &n"; parse_term "r = &m rem &n"]),4,10,13,14;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPECL [parse_term "&m:int"; parse_term "&n:int"] INT_DIVISION)),4,10,13,21;
          ~((int_of_num:num->int)(m:num) rem
            (int_of_num:num->int)(n:num) =
            (int_of_num:num->int)0)
          ==> (!(c:int).
                   (int_lt:int->int->bool)
                   ((int_sub:int->int->int)
                    ((int_neg:int->int)
                    ((int_of_num:num->int)(m:num) div
                     (int_of_num:num->int)(n:num)))
                   ((int_sgn:int->int) ((int_of_num:num->int)(n:num))))
                   (c:int) =
                   (int_lt:int->int->bool)
                   ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
                   ((int_mul:int->int->int)
                    ((int_of_num:num->int)(n:num))
                   (c:int))) [22]
          proof
            assume ~((int_of_num:num->int)(m:num) rem
                     (int_of_num:num->int)(n:num) =
                     (int_of_num:num->int)0) [23];
            !(c:int).
                ~((int_of_num:num->int)(m:num) =
                  (int_mul:int->int->int)
                  ((int_of_num:num->int)(n:num))
                  ((int_neg:int->int) (c:int))) [24]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [INT_REM_MUL]),4,10,23;
            !(c:int).
                ~(int_lt:int->int->bool) ((int_of_num:num->int)(m:num))
                 ((int_mul:int->int->int)
                  ((int_of_num:num->int)(n:num))
                 ((int_neg:int->int) (c:int))) =
                (int_lt:int->int->bool)
                ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
                ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
                (c:int)) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [INT_ARITH
     (parse_term "(~(m:int < n * --c) <=> --m < n * c) <=> ~(m = n * --c)")]),4,10,23,24;
            !(c:int).
                (int_le:int->int->bool)
                ((int_neg:int->int)
                ((int_of_num:num->int)(m:num) div
                 (int_of_num:num->int)(n:num)))
                (c:int) =
                (int_lt:int->int->bool)
                ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
                ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
                (c:int)) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_ARITH (parse_term "--a:int <= b <=> ~(a < --b)")]),4,10,23,25;
            !(c:int).
                (int_lt:int->int->bool)
                ((int_sub:int->int->int)
                 ((int_neg:int->int)
                 ((int_of_num:num->int)(m:num) div
                  (int_of_num:num->int)(n:num)))
                ((int_of_num:num->int)1))
                (c:int) =
                (int_lt:int->int->bool)
                ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
                ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
                (c:int)) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_LT_SUB_RADD; GSYM INT_LE_DISCRETE]),4,10,23,26;
            !(c:int).
                (int_lt:int->int->bool)
                ((int_sub:int->int->int)
                 ((int_neg:int->int)
                 ((int_of_num:num->int)(m:num) div
                  (int_of_num:num->int)(n:num)))
                ((int_sgn:int->int) ((int_of_num:num->int)(n:num))))
                (c:int) =
                (int_lt:int->int->bool)
                ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
                ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
                (c:int)) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [INT_SGN; INT_OF_NUM_LT; LE_1]),4,10,23,27;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,10,23,28;
          !(c:int).
              (int_lt:int->int->bool)
              (if (int_of_num:num->int)(m:num) rem
                  (int_of_num:num->int)(n:num) =
                  (int_of_num:num->int)0
               then (int_neg:int->int)
                    ((int_of_num:num->int)(m:num) div
                     (int_of_num:num->int)(n:num))
               else (int_sub:int->int->int)
                    ((int_neg:int->int)
                    ((int_of_num:num->int)(m:num) div
                     (int_of_num:num->int)(n:num)))
                    ((int_sgn:int->int) ((int_of_num:num->int)(n:num))))
              (c:int) =
              (int_lt:int->int->bool)
              ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
              ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
              (c:int)) [29]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,10,12,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INT_DIV_LNEG]),4,10,29;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "m:num")),4,10,11;
      (!(n':num) (c:int).
           (int_lt:int->int->bool)
           ((int_of_num:num->int)(n':num) div
            (int_of_num:num->int)(n:num))
           (c:int) =
           (int_lt:int->int->bool) ((int_of_num:num->int)(n':num))
           ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
           (c:int))) /\
      ((!(n':num) (c:int).
            (int_lt:int->int->bool)
            ((int_of_num:num->int)(n':num) div
             (int_of_num:num->int)(n:num))
            (c:int) =
            (int_lt:int->int->bool) ((int_of_num:num->int)(n':num))
            ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
            (c:int)))
       ==> (!(n':num) (c:int).
                (int_lt:int->int->bool)
                ((int_neg:int->int) ((int_of_num:num->int)(n':num)) div
                 (int_of_num:num->int)(n:num))
                (c:int) =
                (int_lt:int->int->bool)
                ((int_neg:int->int) ((int_of_num:num->int)(n':num)))
                ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
                (c:int)))) [30]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,8,9;
      (!(n':num) (c:int).
           (int_lt:int->int->bool)
           ((int_of_num:num->int)(n':num) div
            (int_of_num:num->int)(n:num))
           (c:int) =
           (int_lt:int->int->bool) ((int_of_num:num->int)(n':num))
           ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
           (c:int))) /\
      (!(n':num) (c:int).
           (int_lt:int->int->bool)
           ((int_neg:int->int) ((int_of_num:num->int)(n':num)) div
            (int_of_num:num->int)(n:num))
           (c:int) =
           (int_lt:int->int->bool)
           ((int_neg:int->int) ((int_of_num:num->int)(n':num)))
           ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
           (c:int))) [31]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (TAUT (parse_term "p /\\ (p ==> q) ==> p /\\ q"))),4,30;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC I [FORALL_INT_CASES]),4,31;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM; INT_OF_NUM_LT]),3;
  (!(n:num) (b:int) (c:int).
       (int_lt:int->int->bool) ((int_of_num:num->int)0)
       ((int_of_num:num->int)(n:num))
       ==> (int_lt:int->int->bool)
           ((b:int) div (int_of_num:num->int)(n:num))
           (c:int) =
           (int_lt:int->int->bool) (b:int)
           ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
           (c:int))) /\
  (!(n:num) (b:int) (c:int).
       (int_lt:int->int->bool) ((int_of_num:num->int)0)
       ((int_neg:int->int) ((int_of_num:num->int)(n:num)))
       ==> (int_lt:int->int->bool)
           ((b:int) div
            (int_neg:int->int) ((int_of_num:num->int)(n:num)))
           (c:int) =
           (int_lt:int->int->bool) (b:int)
           ((int_mul:int->int->int)
            ((int_neg:int->int) ((int_of_num:num->int)(n:num)))
           (c:int))) [32]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ARITH (parse_term "~(&0:int < -- &n)")]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [FORALL_INT_CASES]),32;
|miz}));;

let INT_LE_DIV_EQ = Miz3_inline.prove
 (`!a b c. &0 < a ==> (c <= b div a <=> a * c <= b)`,
  ("@binding:int.ml:1571:4:INT_LE_DIV_EQ:0", {miz|!(a:int) (b:int) (c:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (a:int)
    ==> (int_le:int->int->bool) (c:int) ((b:int) div (a:int)) =
        (int_le:int->int->bool)
        ((int_mul:int->int->int) (a:int) (c:int))
        (b:int) [1] by SIMP_TAC [GSYM INT_NOT_LT; INT_DIV_LT_EQ];
|miz}));;

let INT_DIV_LE_EQ = Miz3_inline.prove
 (`!a b c. &0 < a ==> (b div a <= c <=> b < a * (c + &1))`,
  ("@binding:int.ml:1575:4:INT_DIV_LE_EQ:0", {miz|!(a:int) (b:int) (c:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (a:int)
    ==> (int_le:int->int->bool) ((b:int) div (a:int)) (c:int) =
        (int_lt:int->int->bool) (b:int)
        ((int_mul:int->int->int) (a:int)
        ((int_add:int->int->int) (c:int) ((int_of_num:num->int)1))) [1] by SIMP_TAC [INT_LE_DISCRETE; INT_DIV_LT_EQ];
|miz}));;

let INT_LT_DIV_EQ = Miz3_inline.prove
 (`!a b c. &0 < a ==> (c < b div a <=> a * (c + &1) <= b)`,
  ("@binding:int.ml:1579:4:INT_LT_DIV_EQ:0", {miz|!(a:int) (b:int) (c:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (a:int)
    ==> (int_lt:int->int->bool) (c:int) ((b:int) div (a:int)) =
        (int_le:int->int->bool)
        ((int_mul:int->int->int) (a:int)
        ((int_add:int->int->int) (c:int) ((int_of_num:num->int)1)))
        (b:int) [1] by SIMP_TAC [GSYM INT_NOT_LE; INT_DIV_LE_EQ];
|miz}));;

let INT_DIV_LE = Miz3_inline.prove
 (`!m n. abs(m div n) <= abs m`,
  ("@binding:int.ml:1583:4:INT_DIV_LE:0", {miz|!(m:int) (n:int).
    (int_le:int->int->bool) ((int_abs:int->int) ((m:int) div (n:int)))
    ((int_abs:int->int) (m:int)) [1]
proof
  !(n:num) (m:int).
      (int_le:int->int->bool)
      ((int_abs:int->int) ((m:int) div (int_of_num:num->int)(n:num)))
      ((int_abs:int->int) (m:int)) [2]
  proof
    let n be num;
    (n:num) = 0
    ==> (!(m:int).
             (int_le:int->int->bool)
             ((int_abs:int->int)
             ((m:int) div (int_of_num:num->int)(n:num)))
             ((int_abs:int->int) (m:int))) [3]
    proof
      assume (n:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_0; INT_ABS_NUM; INT_ABS_POS]),4;
    ~((n:num) = 0)
    ==> (!(m:int).
             (int_le:int->int->bool)
             ((int_abs:int->int)
             ((m:int) div (int_of_num:num->int)(n:num)))
             ((int_abs:int->int) (m:int))) [5]
    proof
      assume ~((n:num) = 0) [6];
      !(m:int).
          (int_le:int->int->bool)
          ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
          ((int_neg:int->int) ((int_abs:int->int) (m:int))))
          (m:int) /\
          (int_lt:int->int->bool) (m:int)
          ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
          ((int_add:int->int->int) ((int_abs:int->int) (m:int))
          ((int_of_num:num->int)1))) [7]
      proof
        let m be int;
        (int_le:int->int->bool) ((int_of_num:num->int)1)
        ((int_of_num:num->int)(n:num)) [8]
          by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [INT_OF_NUM_LE; LE_1]),6;
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_abs:int->int) (m:int)) /\
        (int_le:int->int->bool) ((int_of_num:num->int)1)
        ((int_of_num:num->int)(n:num)) [9]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_ABS_POS]),6,8;
        (int_le:int->int->bool)
        ((int_mul:int->int->int) ((int_abs:int->int) (m:int))
        ((int_of_num:num->int)1))
        ((int_mul:int->int->int) ((int_abs:int->int) (m:int))
        ((int_of_num:num->int)(n:num))) [10]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_LE_LMUL),6,9;
        (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_of_num:num->int)(n:num)) /\
        (int_le:int->int->bool)
        ((int_mul:int->int->int) ((int_abs:int->int) (m:int))
        ((int_of_num:num->int)1))
        ((int_mul:int->int->int) ((int_abs:int->int) (m:int))
        ((int_of_num:num->int)(n:num))) [11]
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INT_OF_NUM_LT; LE_1]),6,10;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (INT_ARITH
     (parse_term
        "&0:int < n /\\ abs m * &1 <= abs m * n\n    ==> n * --abs m <= m /\\ m < n * (abs m + &1)"))),6,11;
      !(m:int).
          (int_le:int->int->bool)
          ((int_neg:int->int) ((int_abs:int->int) (m:int)))
          ((m:int) div (int_of_num:num->int)(n:num)) /\
          (int_le:int->int->bool)
          ((m:int) div (int_of_num:num->int)(n:num))
          ((int_abs:int->int) (m:int)) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INT_LE_DIV_EQ; INT_DIV_LE_EQ; INT_OF_NUM_LT; LE_1]),6,7;
      !(m:int).
          (int_le:int->int->bool)
          ((int_abs:int->int)
          ((m:int) div (int_of_num:num->int)(n:num)))
          ((int_abs:int->int) (m:int)) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [INT_ARITH (parse_term "abs(x:int) <= a <=> --a <= x /\\ x <= a")]),6,12;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_ABS_NUM; INT_ABS_POS]),6,13;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
  !(m:int) (n:num).
      (int_le:int->int->bool)
      ((int_abs:int->int) ((m:int) div (int_of_num:num->int)(n:num)))
      ((int_abs:int->int) (m:int)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [SWAP_FORALL_THM]),2;
  !(m:int).
      (!(n:num).
           (int_le:int->int->bool)
           ((int_abs:int->int)
           ((m:int) div (int_of_num:num->int)(n:num)))
           ((int_abs:int->int) (m:int))) /\
      (!(n:num).
           (int_le:int->int->bool)
           ((int_abs:int->int)
           ((m:int) div
            (int_neg:int->int) ((int_of_num:num->int)(n:num))))
           ((int_abs:int->int) (m:int))) [15]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_DIV_RNEG; INT_ABS_NEG]),14;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC BINDER_CONV [FORALL_INT_CASES]),15;
|miz}));;

let INT_DIV_DIV,INT_REM_MUL_REM = ((Miz3_inline.theorem "@binding:int.ml:1599:4:INT_DIV_DIV:0" {miz|!(m:int) (n:int) (p:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
    ==> (m:int) div (n:int) div (p:int) =
        (m:int) div (int_mul:int->int->int) (n:int) (p:int) [1]
proof
  !(p:int) (m:int) (n:int).
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) div (n:int) div (p:int) =
           (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
           ((m:int) rem (n:int))) [2]
  proof
    let p m n be int;
    (n:int) = (int_of_num:num->int)0
    ==> ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
         ==> (m:int) div (n:int) div (p:int) =
             (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
        ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
         ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (n:int)
             (((m:int) div (n:int)) rem (p:int)))
             ((m:int) rem (n:int))) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [INT_MUL_LZERO; INT_DIV_0; INT_REM_0; INT_DIV_ZERO; INT_ADD_LID; INT_LE_LT]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
         ==> (m:int) div (n:int) div (p:int) =
             (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
        ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
         ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (n:int)
             (((m:int) div (n:int)) rem (p:int)))
             ((m:int) rem (n:int))) [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
      ==> ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
           ==> (m:int) div (n:int) div (p:int) =
               (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
          ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
           ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
               (int_add:int->int->int)
               ((int_mul:int->int->int) (n:int)
               (((m:int) div (n:int)) rem (p:int)))
               ((m:int) rem (n:int))) [7]
      proof
        assume (int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int) [8];
        (p:int) = (int_of_num:num->int)0
        ==> (m:int) div (n:int) div (p:int) =
            (m:int) div (int_mul:int->int->int) (n:int) (p:int) /\
            (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int) (n:int)
            (((m:int) div (n:int)) rem (p:int)))
            ((m:int) rem (n:int)) [9]
        proof
          assume (p:int) = (int_of_num:num->int)0 [10];
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (n:int) ((m:int) div (n:int)))
          ((int_sub:int->int->int) (m:int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (INT_ARITH_TAC),6,8,10;
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (n:int) ((m:int) div (n:int)))
          ((m:int) rem (n:int)) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_REM_DIV]),6,8,10,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_MUL_RZERO; INT_DIV_0; INT_REM_0]),6,8,10,12;
        ~((p:int) = (int_of_num:num->int)0)
        ==> (m:int) div (n:int) div (p:int) =
            (m:int) div (int_mul:int->int->int) (n:int) (p:int) /\
            (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int) (n:int)
            (((m:int) div (n:int)) rem (p:int)))
            ((m:int) rem (n:int)) [13]
        proof
          assume ~((p:int) = (int_of_num:num->int)0) [14];
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int) div (p:int))
          ((int_mul:int->int->int) (n:int) (p:int)))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           ((int_sub:int->int->int) ((m:int) div (n:int))
           ((int_mul:int->int->int) ((m:int) div (n:int) div (p:int))
           (p:int))))
          ((int_sub:int->int->int) (m:int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int)))) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (INT_ARITH_TAC),6,8,14;
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int) div (p:int))
          ((int_mul:int->int->int) (n:int) (p:int)))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int))) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_REM_DIV]),6,8,14,15;
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int))) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [INT_LE_ADD; INT_LE_MUL; INT_LT_IMP_LE; INT_DIVISION]),6,8,14;
          (int_lt:int->int->bool) (((m:int) div (n:int)) rem (p:int))
          ((int_abs:int->int) (p:int)) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [INT_DIVISION]),6,8,14;
          (int_le:int->int->bool)
          ((int_mul:int->int->int) (n:int)
          (((m:int) div (n:int)) rem (p:int)))
          ((int_mul:int->int->int) (n:int)
          ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
          ((int_of_num:num->int)1))) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [INT_LE_LMUL_EQ; INT_LE_SUB_LADD; GSYM INT_LT_DISCRETE]),6,8,14,18;
          (int_le:int->int->bool)
          ((int_mul:int->int->int) (n:int)
          (((m:int) div (n:int)) rem (p:int)))
          ((int_mul:int->int->int) (n:int)
          ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
          ((int_of_num:num->int)1))) /\
          (int_lt:int->int->bool) ((m:int) rem (n:int)) (n:int) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [INT_LT_REM]),6,8,14,19;
          (int_lt:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
           ((int_of_num:num->int)1)))
          (n:int)) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_LET_ADD2),6,8,14,20;
          (int_le:int->int->bool) (n:int) ((int_abs:int->int) (n:int)) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_abs:int->int) (p:int)) [22]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (INT_ARITH_TAC),6,8,14;
          (int_le:int->int->bool)
          ((int_mul:int->int->int) (n:int)
          ((int_abs:int->int) (p:int)))
          ((int_mul:int->int->int) ((int_abs:int->int) (n:int))
          ((int_abs:int->int) (p:int))) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_LE_RMUL),6,8,14,22;
          (int_le:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
           ((int_of_num:num->int)1)))
          (n:int))
          ((int_abs:int->int)
          ((int_mul:int->int->int) (n:int) (p:int))) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [INT_ARITH (parse_term "n * (p - &1) + n:int = n * p"); INT_ABS_MUL]),6,8,14,23;
          (int_lt:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
           ((int_of_num:num->int)1)))
          (n:int)) /\
          (int_le:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
           ((int_of_num:num->int)1)))
          (n:int))
          ((int_abs:int->int)
          ((int_mul:int->int->int) (n:int) (p:int))) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),6,8,14,21,24;
          (int_lt:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)))
          ((int_abs:int->int)
          ((int_mul:int->int->int) (n:int) (p:int))) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC INT_LTE_TRANS (parse_term "n * (abs p - &1) + n:int")),6,8,14,25;
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int) div (p:int))
          ((int_mul:int->int->int) (n:int) (p:int)))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int))) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int))) /\
          (int_lt:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)))
          ((int_abs:int->int)
          ((int_mul:int->int->int) (n:int) (p:int))) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT CONJ_TAC),6,8,14,16,17,26;
          (m:int) div (int_mul:int->int->int) (n:int) (p:int) =
          (m:int) div (n:int) div (p:int) /\
          (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (n:int)
          (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,8,14,27;
          (m:int) div (n:int) div (p:int) =
          (m:int) div (int_mul:int->int->int) (n:int) (p:int) /\
          (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (n:int)
          (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ]),6,8,14,28;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_MUL_RZERO; INT_DIV_0; INT_REM_0]),6,8,14,29;
        (m:int) div (n:int) div (p:int) =
        (m:int) div (int_mul:int->int->int) (n:int) (p:int) /\
        (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) (n:int)
        (((m:int) div (n:int)) rem (p:int)))
        ((m:int) rem (n:int)) [30]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "p:int = &0")),6,8,9,13;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,8,30;
      ~(int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
      ==> ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
           ==> (m:int) div (n:int) div (p:int) =
               (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
          ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
           ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
               (int_add:int->int->int)
               ((int_mul:int->int->int) (n:int)
               (((m:int) div (n:int)) rem (p:int)))
               ((m:int) rem (n:int))) [31]
      proof
        assume ~(int_lt:int->int->bool) ((int_of_num:num->int)0)
                (n:int) [32];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),6,32;
      ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) div (n:int) div (p:int) =
           (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
      ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
           ((m:int) rem (n:int))) [33]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "&0:int < n")),6,7,31;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INT_MUL_LZERO; INT_DIV_0; INT_REM_0; INT_DIV_ZERO; INT_ADD_LID; INT_LE_LT]),6,33;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,5;
  !(m:int) (n:int) (p:int).
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) div (n:int) div (p:int) =
           (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
           ((m:int) rem (n:int))) [34]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  (!(m:int) (n:int) (p:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) div (n:int) div (p:int) =
           (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
  (!(m:int) (n:int) (p:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
           ((m:int) rem (n:int))) [35]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),34;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n p. &0 <= n ==> (m div n) div p = m div (n * p)) /\\\n   (!m n p. &0 <= n ==> m rem (n * p) = n * (m div n) rem p + m rem n)") (ACCEPT_TAC o CONJUNCT1)),35;
|miz}),(Miz3_inline.theorem "@binding:int.ml:1599:16:INT_REM_MUL_REM:0" {miz|!(m:int) (n:int) (p:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
    ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) (n:int)
        (((m:int) div (n:int)) rem (p:int)))
        ((m:int) rem (n:int)) [1]
proof
  !(p:int) (m:int) (n:int).
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) div (n:int) div (p:int) =
           (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
           ((m:int) rem (n:int))) [2]
  proof
    let p m n be int;
    (n:int) = (int_of_num:num->int)0
    ==> ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
         ==> (m:int) div (n:int) div (p:int) =
             (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
        ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
         ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (n:int)
             (((m:int) div (n:int)) rem (p:int)))
             ((m:int) rem (n:int))) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [INT_MUL_LZERO; INT_DIV_0; INT_REM_0; INT_DIV_ZERO; INT_ADD_LID; INT_LE_LT]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
         ==> (m:int) div (n:int) div (p:int) =
             (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
        ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
         ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (n:int)
             (((m:int) div (n:int)) rem (p:int)))
             ((m:int) rem (n:int))) [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
      ==> ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
           ==> (m:int) div (n:int) div (p:int) =
               (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
          ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
           ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
               (int_add:int->int->int)
               ((int_mul:int->int->int) (n:int)
               (((m:int) div (n:int)) rem (p:int)))
               ((m:int) rem (n:int))) [7]
      proof
        assume (int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int) [8];
        (p:int) = (int_of_num:num->int)0
        ==> (m:int) div (n:int) div (p:int) =
            (m:int) div (int_mul:int->int->int) (n:int) (p:int) /\
            (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int) (n:int)
            (((m:int) div (n:int)) rem (p:int)))
            ((m:int) rem (n:int)) [9]
        proof
          assume (p:int) = (int_of_num:num->int)0 [10];
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (n:int) ((m:int) div (n:int)))
          ((int_sub:int->int->int) (m:int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (INT_ARITH_TAC),6,8,10;
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (n:int) ((m:int) div (n:int)))
          ((m:int) rem (n:int)) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_REM_DIV]),6,8,10,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_MUL_RZERO; INT_DIV_0; INT_REM_0]),6,8,10,12;
        ~((p:int) = (int_of_num:num->int)0)
        ==> (m:int) div (n:int) div (p:int) =
            (m:int) div (int_mul:int->int->int) (n:int) (p:int) /\
            (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int) (n:int)
            (((m:int) div (n:int)) rem (p:int)))
            ((m:int) rem (n:int)) [13]
        proof
          assume ~((p:int) = (int_of_num:num->int)0) [14];
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int) div (p:int))
          ((int_mul:int->int->int) (n:int) (p:int)))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           ((int_sub:int->int->int) ((m:int) div (n:int))
           ((int_mul:int->int->int) ((m:int) div (n:int) div (p:int))
           (p:int))))
          ((int_sub:int->int->int) (m:int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int)))) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (INT_ARITH_TAC),6,8,14;
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int) div (p:int))
          ((int_mul:int->int->int) (n:int) (p:int)))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int))) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_REM_DIV]),6,8,14,15;
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int))) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [INT_LE_ADD; INT_LE_MUL; INT_LT_IMP_LE; INT_DIVISION]),6,8,14;
          (int_lt:int->int->bool) (((m:int) div (n:int)) rem (p:int))
          ((int_abs:int->int) (p:int)) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [INT_DIVISION]),6,8,14;
          (int_le:int->int->bool)
          ((int_mul:int->int->int) (n:int)
          (((m:int) div (n:int)) rem (p:int)))
          ((int_mul:int->int->int) (n:int)
          ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
          ((int_of_num:num->int)1))) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [INT_LE_LMUL_EQ; INT_LE_SUB_LADD; GSYM INT_LT_DISCRETE]),6,8,14,18;
          (int_le:int->int->bool)
          ((int_mul:int->int->int) (n:int)
          (((m:int) div (n:int)) rem (p:int)))
          ((int_mul:int->int->int) (n:int)
          ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
          ((int_of_num:num->int)1))) /\
          (int_lt:int->int->bool) ((m:int) rem (n:int)) (n:int) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [INT_LT_REM]),6,8,14,19;
          (int_lt:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
           ((int_of_num:num->int)1)))
          (n:int)) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_LET_ADD2),6,8,14,20;
          (int_le:int->int->bool) (n:int) ((int_abs:int->int) (n:int)) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_abs:int->int) (p:int)) [22]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (INT_ARITH_TAC),6,8,14;
          (int_le:int->int->bool)
          ((int_mul:int->int->int) (n:int)
          ((int_abs:int->int) (p:int)))
          ((int_mul:int->int->int) ((int_abs:int->int) (n:int))
          ((int_abs:int->int) (p:int))) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_LE_RMUL),6,8,14,22;
          (int_le:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
           ((int_of_num:num->int)1)))
          (n:int))
          ((int_abs:int->int)
          ((int_mul:int->int->int) (n:int) (p:int))) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [INT_ARITH (parse_term "n * (p - &1) + n:int = n * p"); INT_ABS_MUL]),6,8,14,23;
          (int_lt:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
           ((int_of_num:num->int)1)))
          (n:int)) /\
          (int_le:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
           ((int_of_num:num->int)1)))
          (n:int))
          ((int_abs:int->int)
          ((int_mul:int->int->int) (n:int) (p:int))) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),6,8,14,21,24;
          (int_lt:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)))
          ((int_abs:int->int)
          ((int_mul:int->int->int) (n:int) (p:int))) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC INT_LTE_TRANS (parse_term "n * (abs p - &1) + n:int")),6,8,14,25;
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int) div (p:int))
          ((int_mul:int->int->int) (n:int) (p:int)))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int))) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int))) /\
          (int_lt:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)))
          ((int_abs:int->int)
          ((int_mul:int->int->int) (n:int) (p:int))) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT CONJ_TAC),6,8,14,16,17,26;
          (m:int) div (int_mul:int->int->int) (n:int) (p:int) =
          (m:int) div (n:int) div (p:int) /\
          (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (n:int)
          (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,8,14,27;
          (m:int) div (n:int) div (p:int) =
          (m:int) div (int_mul:int->int->int) (n:int) (p:int) /\
          (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (n:int)
          (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ]),6,8,14,28;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_MUL_RZERO; INT_DIV_0; INT_REM_0]),6,8,14,29;
        (m:int) div (n:int) div (p:int) =
        (m:int) div (int_mul:int->int->int) (n:int) (p:int) /\
        (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) (n:int)
        (((m:int) div (n:int)) rem (p:int)))
        ((m:int) rem (n:int)) [30]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "p:int = &0")),6,8,9,13;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,8,30;
      ~(int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
      ==> ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
           ==> (m:int) div (n:int) div (p:int) =
               (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
          ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
           ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
               (int_add:int->int->int)
               ((int_mul:int->int->int) (n:int)
               (((m:int) div (n:int)) rem (p:int)))
               ((m:int) rem (n:int))) [31]
      proof
        assume ~(int_lt:int->int->bool) ((int_of_num:num->int)0)
                (n:int) [32];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),6,32;
      ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) div (n:int) div (p:int) =
           (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
      ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
           ((m:int) rem (n:int))) [33]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "&0:int < n")),6,7,31;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INT_MUL_LZERO; INT_DIV_0; INT_REM_0; INT_DIV_ZERO; INT_ADD_LID; INT_LE_LT]),6,33;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,5;
  !(m:int) (n:int) (p:int).
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) div (n:int) div (p:int) =
           (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
           ((m:int) rem (n:int))) [34]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  (!(m:int) (n:int) (p:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) div (n:int) div (p:int) =
           (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
  (!(m:int) (n:int) (p:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
           ((m:int) rem (n:int))) [35]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),34;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n p. &0 <= n ==> (m div n) div p = m div (n * p)) /\\\n   (!m n p. &0 <= n ==> m rem (n * p) = n * (m div n) rem p + m rem n)") (ACCEPT_TAC o CONJUNCT2)),35;
|miz}));;

let INT_DIV_EQ_0 = Miz3_inline.prove
 (`!m n. m div n = &0 <=> n = &0 \/ &0 <= m /\ m < abs n`,
  ("@binding:int.ml:1621:4:INT_DIV_EQ_0:0", {miz|!(m:int) (n:int).
    ((m:int) div (n:int) = (int_of_num:num->int)0) =
    ((n:int) = (int_of_num:num->int)0 \/
     (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
     (int_lt:int->int->bool) (m:int) ((int_abs:int->int) (n:int))) [1]
proof
  !(m:int) (n:num).
      ((m:int) div (int_of_num:num->int)(n:num) =
       (int_of_num:num->int)0) =
      ((int_of_num:num->int)(n:num) = (int_of_num:num->int)0 \/
       (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
       (int_lt:int->int->bool) (m:int)
       ((int_abs:int->int) ((int_of_num:num->int)(n:num)))) [2]
  proof
    let m be int;
    let n be num;
    (n:num) = 0
    ==> ((m:int) div (int_of_num:num->int)(n:num) =
         (int_of_num:num->int)0) =
        ((int_of_num:num->int)(n:num) = (int_of_num:num->int)0 \/
         (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
         (int_lt:int->int->bool) (m:int)
         ((int_abs:int->int) ((int_of_num:num->int)(n:num)))) [3]
    proof
      assume (n:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_0; INT_OF_NUM_EQ; INT_ABS_NUM]),4;
    ~((n:num) = 0)
    ==> ((m:int) div (int_of_num:num->int)(n:num) =
         (int_of_num:num->int)0) =
        ((int_of_num:num->int)(n:num) = (int_of_num:num->int)0 \/
         (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
         (int_lt:int->int->bool) (m:int)
         ((int_abs:int->int) ((int_of_num:num->int)(n:num)))) [5]
    proof
      assume ~((n:num) = 0) [6];
      ((m:int) div (int_of_num:num->int)(n:num) =
       (int_of_num:num->int)0) =
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
       (int_lt:int->int->bool) (m:int) ((int_of_num:num->int)(n:num))) [7] by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [GSYM INT_LE_ANTISYM;
  INT_DIV_LE_EQ;
  INT_LE_DIV_EQ;
  CONJ_SYM;
  INT_OF_NUM_LT;
  LE_1;
  INT_ADD_LID;
  INT_MUL_RZERO;
  INT_MUL_RID]),6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_OF_NUM_EQ; INT_ABS_NUM]),6,7;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
  !(m:int).
      (!(n:num).
           ((m:int) div (int_of_num:num->int)(n:num) =
            (int_of_num:num->int)0) =
           ((int_of_num:num->int)(n:num) = (int_of_num:num->int)0 \/
            (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
            (int_lt:int->int->bool) (m:int)
            ((int_abs:int->int) ((int_of_num:num->int)(n:num))))) /\
      (!(n:num).
           ((m:int) div
            (int_neg:int->int) ((int_of_num:num->int)(n:num)) =
            (int_of_num:num->int)0) =
           ((int_neg:int->int) ((int_of_num:num->int)(n:num)) =
            (int_of_num:num->int)0 \/
            (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
            (int_lt:int->int->bool) (m:int)
            ((int_abs:int->int)
            ((int_neg:int->int) ((int_of_num:num->int)(n:num)))))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_DIV_RNEG; INT_NEG_EQ_0; INT_ABS_NEG]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC BINDER_CONV [FORALL_INT_CASES]),8;
|miz}));;

let INT_REM_EQ_SELF = Miz3_inline.prove
 (`!m n. m rem n = m <=> n = &0 \/ &0 <= m /\ m < abs n`,
  ("@binding:int.ml:1630:4:INT_REM_EQ_SELF:0", {miz|!(m:int) (n:int).
    ((m:int) rem (n:int) = (m:int)) =
    ((n:int) = (int_of_num:num->int)0 \/
     (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
     (int_lt:int->int->bool) (m:int) ((int_abs:int->int) (n:int))) [1]
proof
  !(m:int) (n:int).
      (((n:int) = (int_of_num:num->int)0 \/
        (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
        (int_lt:int->int->bool) (m:int) ((int_abs:int->int) (n:int))) \/
       (n:int) = (int_of_num:num->int)0) =
      ((n:int) = (int_of_num:num->int)0 \/
       (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
       (int_lt:int->int->bool) (m:int) ((int_abs:int->int) (n:int))) [2]
    by INT_ARITH_TAC;
  !(m:int) (n:int).
      ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int) =
       (int_of_num:num->int)0) =
      ((n:int) = (int_of_num:num->int)0 \/
       (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
       (int_lt:int->int->bool) (m:int) ((int_abs:int->int) (n:int))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_DIV_EQ_0; INT_ENTIRE]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_REM_DIV; INT_ARITH (parse_term "m - x:int = m <=> x = &0")]),3;
|miz}));;

let INT_REM_UNIQUE = Miz3_inline.prove
 (`!m n p. m rem n = p <=>
           (n = &0 /\ m = p \/ &0 <= p /\ p < abs n) /\ (m == p) (mod n)`,
  ("@binding:int.ml:1635:4:INT_REM_UNIQUE:0", {miz|!(m:int) (n:int) (p:int).
    ((m:int) rem (n:int) = (p:int)) =
    (((n:int) = (int_of_num:num->int)0 /\ (m:int) = (p:int) \/
      (int_le:int->int->bool) ((int_of_num:num->int)0) (p:int) /\
      (int_lt:int->int->bool) (p:int) ((int_abs:int->int) (n:int))) /\
     ((m:int) == (p:int)) ((int_mod:int->int->int->bool) (n:int))) [1]
proof
  !(m:int) (p:int) (n:int).
      ((m:int) rem (n:int) = (p:int)) =
      (((n:int) = (int_of_num:num->int)0 /\ (m:int) = (p:int) \/
        (int_le:int->int->bool) ((int_of_num:num->int)0) (p:int) /\
        (int_lt:int->int->bool) (p:int) ((int_abs:int->int) (n:int))) /\
       ((m:int) == (p:int)) ((int_mod:int->int->int->bool) (n:int))) [2]
  proof
    let m p n be int;
    (n:int) = (int_of_num:num->int)0
    ==> ((m:int) rem (n:int) = (p:int)) =
        (((n:int) = (int_of_num:num->int)0 /\ (m:int) = (p:int) \/
          (int_le:int->int->bool) ((int_of_num:num->int)0) (p:int) /\
          (int_lt:int->int->bool) (p:int) ((int_abs:int->int) (n:int))) /\
         ((m:int) == (p:int)) ((int_mod:int->int->int->bool) (n:int))) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
      ((m:int) = (p:int)) =
      ((m:int) = (p:int) /\
       ((m:int) == (p:int))
       ((int_mod:int->int->int->bool) ((int_of_num:num->int)0))) [5]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC INTEGER_RULE),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_REM_0; INT_ABS_0; INT_LET_ANTISYM]),4,5;
    ~((n:int) = (int_of_num:num->int)0)
    ==> ((m:int) rem (n:int) = (p:int)) =
        (((n:int) = (int_of_num:num->int)0 /\ (m:int) = (p:int) \/
          (int_le:int->int->bool) ((int_of_num:num->int)0) (p:int) /\
          (int_lt:int->int->bool) (p:int) ((int_abs:int->int) (n:int))) /\
         ((m:int) == (p:int)) ((int_mod:int->int->int->bool) (n:int))) [6]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [7];
      ((m:int) == (m:int) rem (n:int))
      ((int_mod:int->int->int->bool) (n:int)) [8]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [GSYM INT_REM_EQ; INT_REM_REM]),7;
      ((n:int) = (int_of_num:num->int)0 /\
       (m:int) = (m:int) rem (n:int) \/
       (int_le:int->int->bool) ((int_of_num:num->int)0)
       ((m:int) rem (n:int)) /\
       (int_lt:int->int->bool) ((m:int) rem (n:int))
       ((int_abs:int->int) (n:int))) /\
      ((m:int) == (m:int) rem (n:int))
      ((int_mod:int->int->int->bool) (n:int)) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INT_DIVISION]),7,8;
      (m:int) rem (n:int) = (p:int)
      ==> ((n:int) = (int_of_num:num->int)0 /\ (m:int) = (p:int) \/
           (int_le:int->int->bool) ((int_of_num:num->int)0) (p:int) /\
           (int_lt:int->int->bool) (p:int) ((int_abs:int->int) (n:int))) /\
          ((m:int) == (p:int)) ((int_mod:int->int->int->bool) (n:int)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),7,9;
      ((n:int) = (int_of_num:num->int)0 /\ (m:int) = (p:int) \/
       (int_le:int->int->bool) ((int_of_num:num->int)0) (p:int) /\
       (int_lt:int->int->bool) (p:int) ((int_abs:int->int) (n:int))) /\
      ((m:int) == (p:int)) ((int_mod:int->int->int->bool) (n:int))
      ==> (m:int) rem (n:int) = (p:int) [11]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [GSYM INT_REM_EQ; INT_REM_EQ_SELF]),7;
    qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),7,10,11;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INT_DIV_REM = Miz3_inline.prove
 (`!m n p. &0 <= n ==> (m div n) rem p = (m rem (n * p)) div n`,
  ("@binding:int.ml:1646:4:INT_DIV_REM:0", {miz|!(m:int) (n:int) (p:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
    ==> ((m:int) div (n:int)) rem (p:int) =
        ((m:int) rem (int_mul:int->int->int) (n:int) (p:int)) div
        (n:int) [1]
proof
  !(m:int) (p:int) (n:int).
      (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
      ==> ((m:int) div (n:int)) rem (p:int) =
          ((m:int) rem (int_mul:int->int->int) (n:int) (p:int)) div
          (n:int) [2]
  proof
    let m p n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
    ==> ((m:int) div (n:int)) rem (p:int) =
        ((m:int) rem (int_mul:int->int->int) (n:int) (p:int)) div
        (n:int) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_LE_LT; INT_DIV_0; INT_REM_ZERO]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
    ==> ((m:int) div (n:int)) rem (p:int) =
        ((m:int) rem (int_mul:int->int->int) (n:int) (p:int)) div
        (n:int) [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
      ==> ((m:int) div (n:int)) rem (p:int) =
          ((m:int) rem (int_mul:int->int->int) (n:int) (p:int)) div
          (n:int) [7]
      proof
        assume (int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int) [8];
        (int_add:int->int->int)
        ((int_mul:int->int->int) (n:int)
        (((m:int) div (n:int)) rem (p:int)))
        ((m:int) rem (n:int)) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) (((m:int) div (n:int)) rem (p:int))
        (n:int))
        ((m:int) rem (n:int)) [9]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [INT_ADD_AC; INT_MUL_AC]),6,8;
        (int_add:int->int->int)
        ((int_mul:int->int->int) (n:int)
        (((m:int) div (n:int)) rem (p:int)))
        ((m:int) rem (n:int)) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) (((m:int) div (n:int)) rem (p:int))
        (n:int))
        ((m:int) rem (n:int)) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((m:int) rem (n:int)) /\
        (int_lt:int->int->bool) ((m:int) rem (n:int))
        ((int_abs:int->int) (n:int)) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INT_DIVISION]),6,8,9;
        ?(r:int).
            (int_add:int->int->int)
            ((int_mul:int->int->int) (n:int)
            (((m:int) div (n:int)) rem (p:int)))
            ((m:int) rem (n:int)) =
            (int_add:int->int->int)
            ((int_mul:int->int->int)
             (((m:int) div (n:int)) rem (p:int))
            (n:int))
            (r:int) /\
            (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
            (int_lt:int->int->bool) (r:int)
            ((int_abs:int->int) (n:int)) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "m rem n")),6,8,10;
        (int_add:int->int->int)
        ((int_mul:int->int->int) (n:int)
        (((m:int) div (n:int)) rem (p:int)))
        ((m:int) rem (n:int)) div
        (n:int) =
        ((m:int) div (n:int)) rem (p:int) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC INT_DIV_UNIQ),6,8,11;
        ((m:int) div (n:int)) rem (p:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) (n:int)
        (((m:int) div (n:int)) rem (p:int)))
        ((m:int) rem (n:int)) div
        (n:int) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC SYM_CONV),6,8,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INT_REM_MUL_REM; INT_LT_IMP_LE]),6,8,13;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_LE_LT; INT_DIV_0; INT_REM_ZERO]),6,7;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INT_REM_REM_LE = Miz3_inline.prove
 (`!m n p. ~(n = &0) /\ abs n <= abs p ==> m rem n rem p = m rem n`,
  ("@binding:int.ml:1655:4:INT_REM_REM_LE:0", {miz|!(m:int) (n:int) (p:int).
    ~((n:int) = (int_of_num:num->int)0) /\
    (int_le:int->int->bool) ((int_abs:int->int) (n:int))
    ((int_abs:int->int) (p:int))
    ==> (m:int) rem (n:int) rem (p:int) = (m:int) rem (n:int) [1]
proof
  !(p:int) (m:int) (n:int).
      (int_le:int->int->bool) ((int_abs:int->int) (n:int))
      ((int_abs:int->int) (p:int))
      ==> ~((n:int) = (int_of_num:num->int)0)
      ==> (m:int) rem (n:int) rem (p:int) = (m:int) rem (n:int) [2]
  proof
    let p m n be int;
    assume (int_le:int->int->bool) ((int_abs:int->int) (n:int))
           ((int_abs:int->int) (p:int)) [3];
    assume ~((n:int) = (int_of_num:num->int)0) [4];
    (p:int) = (int_of_num:num->int)0
    ==> (p:int) = (int_of_num:num->int)0 \/
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((m:int) rem (n:int)) /\
        (int_lt:int->int->bool) ((m:int) rem (n:int))
        ((int_abs:int->int) (p:int)) [5]
    proof
      assume (p:int) = (int_of_num:num->int)0 [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_REM_POS_EQ]),4,3,6;
    ~((p:int) = (int_of_num:num->int)0)
    ==> (p:int) = (int_of_num:num->int)0 \/
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((m:int) rem (n:int)) /\
        (int_lt:int->int->bool) ((m:int) rem (n:int))
        ((int_abs:int->int) (p:int)) [7]
    proof
      assume ~((p:int) = (int_of_num:num->int)0) [8];
      (int_lt:int->int->bool) ((m:int) rem (n:int))
      ((int_abs:int->int) (n:int)) /\
      (int_le:int->int->bool) ((int_abs:int->int) (n:int))
      ((int_abs:int->int) (p:int)) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [INT_DIVISION]),4,3,8;
      (int_lt:int->int->bool) ((m:int) rem (n:int))
      ((int_abs:int->int) (p:int)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC INT_LTE_TRANS (parse_term "abs n:int")),4,3,8,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_REM_POS_EQ]),4,3,8,10;
    (p:int) = (int_of_num:num->int)0 \/
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((m:int) rem (n:int)) /\
    (int_lt:int->int->bool) ((m:int) rem (n:int))
    ((int_abs:int->int) (p:int)) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "p:int = &0")),4,3,5,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INT_REM_EQ_SELF]),4,3,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let INT_LE_DIV = Miz3_inline.prove
 (`!m n. &0 <= m /\ &0 <= n ==> &0 <= m div n`,
  ("@binding:int.ml:1661:4:INT_LE_DIV:0", {miz|!(m:int) (n:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((m:int) div (n:int)) [1]
proof
  !(n:num) (n':num).
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)(n:num) div (int_of_num:num->int)(n':num)) [2]
    by REWRITE_TAC [INT_OF_NUM_DIV; INT_POS];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_FORALL_POS; IMP_CONJ; RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let INT_LT_DIV = Miz3_inline.prove
 (`!m n. &0 < n /\ n <= m ==> &0 < m div n`,
  ("@binding:int.ml:1666:4:INT_LT_DIV:0", {miz|!(m:int) (n:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int) /\
    (int_le:int->int->bool) (n:int) (m:int)
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((m:int) div (n:int)) [1]
proof
  !(m:int) (n:int).
      (int_le:int->int->bool) (n:int) (m:int)
      ==> (int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
      ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
          ((m:int) div (n:int)) [2]
  proof
    let m n be int;
    assume (int_le:int->int->bool) (n:int) (m:int) [3];
    assume (int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int) [4];
    (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_INT_ARITH_TAC),4,3;
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((m:int) div (n:int)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC INT_LE_DIV),4,3,5;
    ~((n:int) = (int_of_num:num->int)0 \/
      (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
      (int_lt:int->int->bool) (m:int) ((int_abs:int->int) (n:int))) [7]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_INT_ARITH_TAC),4,3;
    ~((m:int) div (n:int) = (int_of_num:num->int)0) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INT_DIV_EQ_0]),4,3,7;
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((m:int) div (n:int)) /\
    ~((m:int) div (n:int) = (int_of_num:num->int)0) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,6,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INT_ARITH (parse_term "&0:int < x <=> &0 <= x /\\ ~(x = &0)")]),4,3,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let INT_REM_LE_EQ = Miz3_inline.prove
 (`!m n. m rem n <= m <=> n = &0 \/ &0 <= m`,
  ("@binding:int.ml:1674:4:INT_REM_LE_EQ:0", {miz|!(m:int) (n:int).
    (int_le:int->int->bool) ((m:int) rem (n:int)) (m:int) =
    ((n:int) = (int_of_num:num->int)0 \/
     (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) [1]
proof
  !(n:int) (m:int).
      (int_le:int->int->bool) ((m:int) rem (n:int)) (m:int) =
      ((n:int) = (int_of_num:num->int)0 \/
       (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) [2]
  proof
    let n m be int;
    (n:int) = (int_of_num:num->int)0
    ==> (int_le:int->int->bool) ((m:int) rem (n:int)) (m:int) =
        ((n:int) = (int_of_num:num->int)0 \/
         (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [INT_REM_0; INT_LE_REFL]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (int_le:int->int->bool) ((m:int) rem (n:int)) (m:int) =
        ((n:int) = (int_of_num:num->int)0 \/
         (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (int_le:int->int->bool) ((m:int) rem (n:int)) (m:int)
      ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [INT_REM_POS; INT_LE_TRANS]),6;
      !(n:num) (n':num).
          (int_le:int->int->bool)
          ((int_of_num:num->int)(n':num) rem
           (int_of_num:num->int)(n:num))
          ((int_of_num:num->int)(n':num)) [8]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [INT_OF_NUM_CLAUSES; INT_OF_NUM_REM; MOD_LE]),6;
      !(n:int) (m:int).
          (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)
          ==> (int_le:int->int->bool)
              ((m:int) rem (int_abs:int->int) (n:int))
              (m:int) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM INT_FORALL_POS; GSYM INT_FORALL_ABS]),6,8;
      (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)
      ==> (int_le:int->int->bool)
          ((m:int) rem (int_abs:int->int) (n:int))
          (m:int) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY (fun t -> SPEC_TAC (t, t)) [parse_term "m:int"; parse_term "n:int"]),6,9;
      (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)
      ==> (int_le:int->int->bool) ((m:int) rem (n:int)) (m:int) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM INT_REM_RABS]),6,10;
      (int_le:int->int->bool) ((m:int) rem (n:int)) (m:int) =
      (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) [12]
        by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),6,7,11;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INT_REM_0; INT_LE_REFL]),6,12;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INT_REM_LE = Miz3_inline.prove
 (`!m n p. (n = &0 \/ &0 <= m) /\ m <= p ==> m rem n <= p`,
  ("@binding:int.ml:1684:4:INT_REM_LE:0", {miz|!(m:int) (n:int) (p:int).
    ((n:int) = (int_of_num:num->int)0 \/
     (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
    (int_le:int->int->bool) (m:int) (p:int)
    ==> (int_le:int->int->bool) ((m:int) rem (n:int)) (p:int) [1] by MESON_TAC [INT_REM_LE_EQ; INT_LE_TRANS];
|miz}));;

let INT_REM_MUL_ADD = Miz3_inline.prove
 (`(!m n p. (m * n + p) rem n = p rem n) /\
   (!m n p. (n * m + p) rem n = p rem n) /\
   (!m n p. (p + m * n) rem n = p rem n) /\
   (!m n p. (p + n * m) rem n = p rem n)`,
  ("@binding:int.ml:1688:4:INT_REM_MUL_ADD:0", {miz|(!(m:int) (n:int) (p:int).
     (int_add:int->int->int) ((int_mul:int->int->int) (m:int) (n:int))
     (p:int) rem
     (n:int) =
     (p:int) rem (n:int)) /\
(!(m:int) (n:int) (p:int).
     (int_add:int->int->int) ((int_mul:int->int->int) (n:int) (m:int))
     (p:int) rem
     (n:int) =
     (p:int) rem (n:int)) /\
(!(m:int) (n:int) (p:int).
     (int_add:int->int->int) (p:int)
     ((int_mul:int->int->int) (m:int) (n:int)) rem
     (n:int) =
     (p:int) rem (n:int)) /\
(!(m:int) (n:int) (p:int).
     (int_add:int->int->int) (p:int)
     ((int_mul:int->int->int) (n:int) (m:int)) rem
     (n:int) =
     (p:int) rem (n:int)) [1]
proof
  (!(m:int) (n:int) (p:int).
       (int_add:int->int->int)
       ((int_mul:int->int->int) (m:int) (n:int) rem (n:int))
       ((p:int) rem (n:int)) rem
       (n:int) =
       (p:int) rem (n:int)) /\
  (!(m:int) (n:int) (p:int).
       (int_add:int->int->int)
       ((int_mul:int->int->int) (n:int) (m:int) rem (n:int))
       ((p:int) rem (n:int)) rem
       (n:int) =
       (p:int) rem (n:int)) /\
  (!(m:int) (n:int) (p:int).
       (int_add:int->int->int) ((p:int) rem (n:int))
       ((int_mul:int->int->int) (m:int) (n:int) rem (n:int)) rem
       (n:int) =
       (p:int) rem (n:int)) /\
  (!(m:int) (n:int) (p:int).
       (int_add:int->int->int) ((p:int) rem (n:int))
       ((int_mul:int->int->int) (n:int) (m:int) rem (n:int)) rem
       (n:int) =
       (p:int) rem (n:int)) [2]
    by REWRITE_TAC [INT_REM_MUL; INT_ADD_LID; INT_ADD_RID; INT_REM_REM];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM INT_ADD_REM]),2;
|miz}));;

let INT_DIV_MUL_ADD = Miz3_inline.prove
 (`(!m n p. ~(n = &0) ==> (m * n + p) div n = m + p div n) /\
   (!m n p. ~(n = &0) ==> (n * m + p) div n = m + p div n) /\
   (!m n p. ~(n = &0) ==> (p + m * n) div n = p div n + m) /\
   (!m n p. ~(n = &0) ==> (p + n * m) div n = p div n + m)`,
  ("@binding:int.ml:1696:4:INT_DIV_MUL_ADD:0", {miz|(!(m:int) (n:int) (p:int).
     ~((n:int) = (int_of_num:num->int)0)
     ==> (int_add:int->int->int)
         ((int_mul:int->int->int) (m:int) (n:int))
         (p:int) div
         (n:int) =
         (int_add:int->int->int) (m:int) ((p:int) div (n:int))) /\
(!(m:int) (n:int) (p:int).
     ~((n:int) = (int_of_num:num->int)0)
     ==> (int_add:int->int->int)
         ((int_mul:int->int->int) (n:int) (m:int))
         (p:int) div
         (n:int) =
         (int_add:int->int->int) (m:int) ((p:int) div (n:int))) /\
(!(m:int) (n:int) (p:int).
     ~((n:int) = (int_of_num:num->int)0)
     ==> (int_add:int->int->int) (p:int)
         ((int_mul:int->int->int) (m:int) (n:int)) div
         (n:int) =
         (int_add:int->int->int) ((p:int) div (n:int)) (m:int)) /\
(!(m:int) (n:int) (p:int).
     ~((n:int) = (int_of_num:num->int)0)
     ==> (int_add:int->int->int) (p:int)
         ((int_mul:int->int->int) (n:int) (m:int)) div
         (n:int) =
         (int_add:int->int->int) ((p:int) div (n:int)) (m:int)) [1]
proof
  !(m:int) (p:int) (n:int).
      ~((n:int) = (int_of_num:num->int)0)
      ==> (int_add:int->int->int)
          ((int_mul:int->int->int) (m:int) (n:int))
          (p:int) div
          (n:int) =
          (int_add:int->int->int) (m:int) ((p:int) div (n:int)) [2]
  proof
    let m p n be int;
    assume ~((n:int) = (int_of_num:num->int)0) [3];
    (p:int) =
    (int_add:int->int->int)
    ((int_mul:int->int->int) ((p:int) div (n:int)) (n:int))
    ((p:int) rem (n:int)) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((p:int) rem (n:int)) /\
    (int_lt:int->int->bool) ((p:int) rem (n:int))
    ((int_abs:int->int) (n:int))
    ==> (int_add:int->int->int)
        ((int_mul:int->int->int) (m:int) (n:int))
        (p:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int)
         ((int_add:int->int->int) (m:int) ((p:int) div (n:int)))
        (n:int))
        ((p:int) rem (n:int)) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((p:int) rem (n:int)) /\
        (int_lt:int->int->bool) ((p:int) rem (n:int))
        ((int_abs:int->int) (n:int)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),3;
    (~((n:int) = (int_of_num:num->int)0)
     ==> (p:int) =
         (int_add:int->int->int)
         ((int_mul:int->int->int) ((p:int) div (n:int)) (n:int))
         ((p:int) rem (n:int)) /\
         (int_le:int->int->bool) ((int_of_num:num->int)0)
         ((p:int) rem (n:int)) /\
         (int_lt:int->int->bool) ((p:int) rem (n:int))
         ((int_abs:int->int) (n:int)))
    ==> (int_add:int->int->int)
        ((int_mul:int->int->int) (m:int) (n:int))
        (p:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int)
         ((int_add:int->int->int) (m:int) ((p:int) div (n:int)))
        (n:int))
        ((p:int) rem (n:int)) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((p:int) rem (n:int)) /\
        (int_lt:int->int->bool) ((p:int) rem (n:int))
        ((int_abs:int->int) (n:int)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,4;
    (int_add:int->int->int) ((int_mul:int->int->int) (m:int) (n:int))
    (p:int) =
    (int_add:int->int->int)
    ((int_mul:int->int->int)
     ((int_add:int->int->int) (m:int) ((p:int) div (n:int)))
    (n:int))
    ((p:int) rem (n:int)) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((p:int) rem (n:int)) /\
    (int_lt:int->int->bool) ((p:int) rem (n:int))
    ((int_abs:int->int) (n:int)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "p:int"; parse_term "n:int"] INT_DIVISION)),3,5;
    ?(r:int).
        (int_add:int->int->int)
        ((int_mul:int->int->int) (m:int) (n:int))
        (p:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int)
         ((int_add:int->int->int) (m:int) ((p:int) div (n:int)))
        (n:int))
        (r:int) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
        (int_lt:int->int->bool) (r:int) ((int_abs:int->int) (n:int)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "p rem n")),3,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIV_UNIQ),3,7;
  !(m:int) (p:int) (n:int).
      ~((n:int) = (int_of_num:num->int)0)
      ==> (int_add:int->int->int)
          ((int_mul:int->int->int) (n:int) (m:int))
          (p:int) div
          (n:int) =
          (int_add:int->int->int) (m:int) ((p:int) div (n:int)) [8]
  proof
    let m p n be int;
    assume ~((n:int) = (int_of_num:num->int)0) [9];
    (p:int) =
    (int_add:int->int->int)
    ((int_mul:int->int->int) ((p:int) div (n:int)) (n:int))
    ((p:int) rem (n:int)) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((p:int) rem (n:int)) /\
    (int_lt:int->int->bool) ((p:int) rem (n:int))
    ((int_abs:int->int) (n:int))
    ==> (int_add:int->int->int)
        ((int_mul:int->int->int) (n:int) (m:int))
        (p:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int)
         ((int_add:int->int->int) (m:int) ((p:int) div (n:int)))
        (n:int))
        ((p:int) rem (n:int)) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((p:int) rem (n:int)) /\
        (int_lt:int->int->bool) ((p:int) rem (n:int))
        ((int_abs:int->int) (n:int)) [10]
      by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),9;
    (~((n:int) = (int_of_num:num->int)0)
     ==> (p:int) =
         (int_add:int->int->int)
         ((int_mul:int->int->int) ((p:int) div (n:int)) (n:int))
         ((p:int) rem (n:int)) /\
         (int_le:int->int->bool) ((int_of_num:num->int)0)
         ((p:int) rem (n:int)) /\
         (int_lt:int->int->bool) ((p:int) rem (n:int))
         ((int_abs:int->int) (n:int)))
    ==> (int_add:int->int->int)
        ((int_mul:int->int->int) (n:int) (m:int))
        (p:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int)
         ((int_add:int->int->int) (m:int) ((p:int) div (n:int)))
        (n:int))
        ((p:int) rem (n:int)) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((p:int) rem (n:int)) /\
        (int_lt:int->int->bool) ((p:int) rem (n:int))
        ((int_abs:int->int) (n:int)) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),9,10;
    (int_add:int->int->int) ((int_mul:int->int->int) (n:int) (m:int))
    (p:int) =
    (int_add:int->int->int)
    ((int_mul:int->int->int)
     ((int_add:int->int->int) (m:int) ((p:int) div (n:int)))
    (n:int))
    ((p:int) rem (n:int)) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((p:int) rem (n:int)) /\
    (int_lt:int->int->bool) ((p:int) rem (n:int))
    ((int_abs:int->int) (n:int)) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "p:int"; parse_term "n:int"] INT_DIVISION)),9,11;
    ?(r:int).
        (int_add:int->int->int)
        ((int_mul:int->int->int) (n:int) (m:int))
        (p:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int)
         ((int_add:int->int->int) (m:int) ((p:int) div (n:int)))
        (n:int))
        (r:int) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
        (int_lt:int->int->bool) (r:int) ((int_abs:int->int) (n:int)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "p rem n")),9,12;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIV_UNIQ),9,13;
  !(p:int) (n:int) (m:int).
      ~((n:int) = (int_of_num:num->int)0)
      ==> (int_add:int->int->int) (p:int)
          ((int_mul:int->int->int) (m:int) (n:int)) div
          (n:int) =
          (int_add:int->int->int) ((p:int) div (n:int)) (m:int) [14]
  proof
    let p n m be int;
    assume ~((n:int) = (int_of_num:num->int)0) [15];
    (p:int) =
    (int_add:int->int->int)
    ((int_mul:int->int->int) ((p:int) div (n:int)) (n:int))
    ((p:int) rem (n:int)) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((p:int) rem (n:int)) /\
    (int_lt:int->int->bool) ((p:int) rem (n:int))
    ((int_abs:int->int) (n:int))
    ==> (int_add:int->int->int) (p:int)
        ((int_mul:int->int->int) (m:int) (n:int)) =
        (int_add:int->int->int)
        ((int_mul:int->int->int)
         ((int_add:int->int->int) ((p:int) div (n:int)) (m:int))
        (n:int))
        ((p:int) rem (n:int)) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((p:int) rem (n:int)) /\
        (int_lt:int->int->bool) ((p:int) rem (n:int))
        ((int_abs:int->int) (n:int)) [16]
      by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),15;
    (~((n:int) = (int_of_num:num->int)0)
     ==> (p:int) =
         (int_add:int->int->int)
         ((int_mul:int->int->int) ((p:int) div (n:int)) (n:int))
         ((p:int) rem (n:int)) /\
         (int_le:int->int->bool) ((int_of_num:num->int)0)
         ((p:int) rem (n:int)) /\
         (int_lt:int->int->bool) ((p:int) rem (n:int))
         ((int_abs:int->int) (n:int)))
    ==> (int_add:int->int->int) (p:int)
        ((int_mul:int->int->int) (m:int) (n:int)) =
        (int_add:int->int->int)
        ((int_mul:int->int->int)
         ((int_add:int->int->int) ((p:int) div (n:int)) (m:int))
        (n:int))
        ((p:int) rem (n:int)) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((p:int) rem (n:int)) /\
        (int_lt:int->int->bool) ((p:int) rem (n:int))
        ((int_abs:int->int) (n:int)) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),15,16;
    (int_add:int->int->int) (p:int)
    ((int_mul:int->int->int) (m:int) (n:int)) =
    (int_add:int->int->int)
    ((int_mul:int->int->int)
     ((int_add:int->int->int) ((p:int) div (n:int)) (m:int))
    (n:int))
    ((p:int) rem (n:int)) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((p:int) rem (n:int)) /\
    (int_lt:int->int->bool) ((p:int) rem (n:int))
    ((int_abs:int->int) (n:int)) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "p:int"; parse_term "n:int"] INT_DIVISION)),15,17;
    ?(r:int).
        (int_add:int->int->int) (p:int)
        ((int_mul:int->int->int) (m:int) (n:int)) =
        (int_add:int->int->int)
        ((int_mul:int->int->int)
         ((int_add:int->int->int) ((p:int) div (n:int)) (m:int))
        (n:int))
        (r:int) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
        (int_lt:int->int->bool) (r:int) ((int_abs:int->int) (n:int)) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "p rem n")),15,18;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIV_UNIQ),15,19;
  !(p:int) (n:int) (m:int).
      ~((n:int) = (int_of_num:num->int)0)
      ==> (int_add:int->int->int) (p:int)
          ((int_mul:int->int->int) (n:int) (m:int)) div
          (n:int) =
          (int_add:int->int->int) ((p:int) div (n:int)) (m:int) [20]
  proof
    let p n m be int;
    assume ~((n:int) = (int_of_num:num->int)0) [21];
    (p:int) =
    (int_add:int->int->int)
    ((int_mul:int->int->int) ((p:int) div (n:int)) (n:int))
    ((p:int) rem (n:int)) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((p:int) rem (n:int)) /\
    (int_lt:int->int->bool) ((p:int) rem (n:int))
    ((int_abs:int->int) (n:int))
    ==> (int_add:int->int->int) (p:int)
        ((int_mul:int->int->int) (n:int) (m:int)) =
        (int_add:int->int->int)
        ((int_mul:int->int->int)
         ((int_add:int->int->int) ((p:int) div (n:int)) (m:int))
        (n:int))
        ((p:int) rem (n:int)) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((p:int) rem (n:int)) /\
        (int_lt:int->int->bool) ((p:int) rem (n:int))
        ((int_abs:int->int) (n:int)) [22]
      by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),21;
    (~((n:int) = (int_of_num:num->int)0)
     ==> (p:int) =
         (int_add:int->int->int)
         ((int_mul:int->int->int) ((p:int) div (n:int)) (n:int))
         ((p:int) rem (n:int)) /\
         (int_le:int->int->bool) ((int_of_num:num->int)0)
         ((p:int) rem (n:int)) /\
         (int_lt:int->int->bool) ((p:int) rem (n:int))
         ((int_abs:int->int) (n:int)))
    ==> (int_add:int->int->int) (p:int)
        ((int_mul:int->int->int) (n:int) (m:int)) =
        (int_add:int->int->int)
        ((int_mul:int->int->int)
         ((int_add:int->int->int) ((p:int) div (n:int)) (m:int))
        (n:int))
        ((p:int) rem (n:int)) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((p:int) rem (n:int)) /\
        (int_lt:int->int->bool) ((p:int) rem (n:int))
        ((int_abs:int->int) (n:int)) [23]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),21,22;
    (int_add:int->int->int) (p:int)
    ((int_mul:int->int->int) (n:int) (m:int)) =
    (int_add:int->int->int)
    ((int_mul:int->int->int)
     ((int_add:int->int->int) ((p:int) div (n:int)) (m:int))
    (n:int))
    ((p:int) rem (n:int)) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((p:int) rem (n:int)) /\
    (int_lt:int->int->bool) ((p:int) rem (n:int))
    ((int_abs:int->int) (n:int)) [24]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "p:int"; parse_term "n:int"] INT_DIVISION)),21,23;
    ?(r:int).
        (int_add:int->int->int) (p:int)
        ((int_mul:int->int->int) (n:int) (m:int)) =
        (int_add:int->int->int)
        ((int_mul:int->int->int)
         ((int_add:int->int->int) ((p:int) div (n:int)) (m:int))
        (n:int))
        (r:int) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
        (int_lt:int->int->bool) (r:int) ((int_abs:int->int) (n:int)) [25]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "p rem n")),21,24;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIV_UNIQ),21,25;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT STRIP_TAC),2,8,14,20;
|miz}));;

let INT_CONG_DIV2 = Miz3_inline.prove
 (`!a b m n.
      (a == b) (mod (m * n)) ==> (a div m == b div m) (mod n)`,
  ("@binding:int.ml:1706:4:INT_CONG_DIV2:0", {miz|!(a:int) (b:int) (m:int) (n:int).
    ((a:int) == (b:int))
    ((int_mod:int->int->int->bool)
    ((int_mul:int->int->int) (m:int) (n:int)))
    ==> ((a:int) div (m:int) == (b:int) div (m:int))
        ((int_mod:int->int->int->bool) (n:int)) [1]
proof
  !(a:int) (b:int) (n:num) (n':int).
      ((a:int) == (b:int))
      ((int_mod:int->int->int->bool)
      ((int_mul:int->int->int) ((int_of_num:num->int)(n:num)) (n':int)))
      ==> ((a:int) div (int_of_num:num->int)(n:num) ==
           (b:int) div (int_of_num:num->int)(n:num))
          ((int_mod:int->int->int->bool) (n':int)) [2]
    by SIMP_TAC [GSYM INT_REM_EQ; INT_DIV_REM; INT_POS];
  !(a:int) (b:int).
      (!(n:num) (n':int).
           ((a:int) == (b:int))
           ((int_mod:int->int->int->bool)
           ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
           (n':int)))
           ==> ((a:int) div (int_of_num:num->int)(n:num) ==
                (b:int) div (int_of_num:num->int)(n:num))
               ((int_mod:int->int->int->bool) (n':int))) /\
      (!(n:num) (n':int).
           ((a:int) == (b:int))
           ((int_mod:int->int->int->bool)
           ((int_mul:int->int->int)
            ((int_neg:int->int) ((int_of_num:num->int)(n:num)))
           (n':int)))
           ==> ((a:int) div
                (int_neg:int->int) ((int_of_num:num->int)(n:num)) ==
                (b:int) div
                (int_neg:int->int) ((int_of_num:num->int)(n:num)))
               ((int_mod:int->int->int->bool) (n':int))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [INT_DIV_RNEG;
  INT_MUL_LNEG;
  INTEGER_RULE (parse_term "(--a:int == --b) (mod n) <=> (a == b) (mod n)");
  INTEGER_RULE (parse_term "(a:int == b) (mod(--n)) <=> (a == b) (mod n)")]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC (funpow 2 BINDER_CONV) [FORALL_INT_CASES]),3;
|miz}));;

let INT_REM_2_CASES = Miz3_inline.prove
 (`!n. n rem &2 = &0 \/ n rem &2 = &1`,
  ("@binding:int.ml:1715:4:INT_REM_2_CASES:0", {miz|!(n:int).
    (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0 \/
    (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 [1]
proof
  let n be int;
  (~((int_of_num:num->int)2 = (int_of_num:num->int)0)
   ==> (n:int) =
       (int_add:int->int->int)
       ((int_mul:int->int->int) ((n:int) div (int_of_num:num->int)2)
       ((int_of_num:num->int)2))
       ((n:int) rem (int_of_num:num->int)2) /\
       (int_le:int->int->bool) ((int_of_num:num->int)0)
       ((n:int) rem (int_of_num:num->int)2) /\
       (int_lt:int->int->bool) ((n:int) rem (int_of_num:num->int)2)
       ((int_abs:int->int) ((int_of_num:num->int)2)))
  ==> (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0 \/
      (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 [2]
    by INT_ARITH_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "n:int"; parse_term "&2:int"] INT_DIVISION)),2;
|miz}));;

let NOT_INT_REM_2 = Miz3_inline.prove
 (`(!n. ~(n rem &2 = &0) <=> n rem &2 = &1) /\
   (!n. ~(n rem &2 = &1) <=> n rem &2 = &0)`,
  ("@binding:int.ml:1720:4:NOT_INT_REM_2:0", {miz|(!(n:int).
     ~((n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
     (n:int) rem (int_of_num:num->int)2 =
     (int_of_num:num->int)1) /\
(!(n:int).
     ~((n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1) =
     (n:int) rem (int_of_num:num->int)2 =
     (int_of_num:num->int)0) [1]
proof
  !(n:int).
      (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0 \/
      (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
      ==> ~((n:int) rem (int_of_num:num->int)2 =
            (int_of_num:num->int)0) =
          (n:int) rem (int_of_num:num->int)2 =
          (int_of_num:num->int)1 /\
          ~((n:int) rem (int_of_num:num->int)2 =
            (int_of_num:num->int)1) =
          (n:int) rem (int_of_num:num->int)2 =
          (int_of_num:num->int)0 [2] by INT_ARITH_TAC;
  (!(n:int).
       (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0 \/
       (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1)
  ==> (!(n:int).
           ~((n:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)0) =
           (n:int) rem (int_of_num:num->int)2 =
           (int_of_num:num->int)1 /\
           ~((n:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)1) =
           (n:int) rem (int_of_num:num->int)2 =
           (int_of_num:num->int)0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_FORALL),2;
  !(n:int).
      ~((n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
      (n:int) rem (int_of_num:num->int)2 =
      (int_of_num:num->int)1 /\
      ~((n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1) =
      (n:int) rem (int_of_num:num->int)2 =
      (int_of_num:num->int)0 [4]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC INT_REM_2_CASES),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),4;
|miz}));;

let INT_REM_2_DIVIDES = Miz3_inline.prove
 (`(!n. n rem &2 = &0 <=> &2 divides n) /\
   (!n. n rem &2 = &1 <=> ~(&2 divides n))`,
  ("@binding:int.ml:1726:4:INT_REM_2_DIVIDES:0", {miz|(!(n:int).
     ((n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
     (int_divides:int->int->bool) ((int_of_num:num->int)2) (n:int)) /\
(!(n:int).
     ((n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1) =
     ~(int_divides:int->int->bool) ((int_of_num:num->int)2) (n:int)) [1]
proof
  (!(n:int).
       ((n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
       (int_divides:int->int->bool) ((int_of_num:num->int)2) (n:int)) /\
  (!(n:int).
       ~((n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
       ~(int_divides:int->int->bool) ((int_of_num:num->int)2) (n:int)) [2]
    by REWRITE_TAC [INT_REM_EQ_0];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM (CONJUNCT1 NOT_INT_REM_2)]),2;
|miz}));;

let INT_REM_2_EXPAND = Miz3_inline.prove
 (`!x. x rem &2 = if &2 divides x then &0 else &1`,
  ("@binding:int.ml:1732:4:INT_REM_2_EXPAND:0", {miz|!(x:int).
    (x:int) rem (int_of_num:num->int)2 =
    (if (int_divides:int->int->bool) ((int_of_num:num->int)2) (x:int)
     then (int_of_num:num->int)0
     else (int_of_num:num->int)1) [1] by MESON_TAC [INT_REM_2_DIVIDES];
|miz}));;

let INT_REM_2_NEG = Miz3_inline.prove
 (`!x. --x rem &2 = x rem &2`,
  ("@binding:int.ml:1736:4:INT_REM_2_NEG:0", {miz|!(x:int).
    (int_neg:int->int) (x:int) rem (int_of_num:num->int)2 =
    (x:int) rem (int_of_num:num->int)2 [1]
proof
  let x be int;
  (if (int_divides:int->int->bool) ((int_of_num:num->int)2)
      ((int_neg:int->int) (x:int))
   then (int_of_num:num->int)0
   else (int_of_num:num->int)1) =
  (if (int_divides:int->int->bool) ((int_of_num:num->int)2) (x:int)
   then (int_of_num:num->int)0
   else (int_of_num:num->int)1) [2]
    by REWRITE_TAC [INTEGER_RULE (parse_term "(a:int) divides --x <=> a divides x")];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_REM_2_EXPAND]),2;
|miz}));;

let INT_DIVIDES_DIV_SELF = Miz3_inline.prove
 (`!n d. d divides n ==> n div d divides n`,
  ("@binding:int.ml:1741:4:INT_DIVIDES_DIV_SELF:0", {miz|!(n:int) (d:int).
    (int_divides:int->int->bool) (d:int) (n:int)
    ==> (int_divides:int->int->bool) ((n:int) div (d:int)) (n:int) [1] by MESON_TAC [INT_MUL_DIV_EQ; int_divides];
|miz}));;

let INT_DIV_BY_DIV = Miz3_inline.prove
 (`!m n:int. ~(n = &0) /\ m divides n ==> n div (n div m) = m`,
  ("@binding:int.ml:1745:4:INT_DIV_BY_DIV:0", {miz|!(m:int) (n:int).
    ~((n:int) = (int_of_num:num->int)0) /\
    (int_divides:int->int->bool) (m:int) (n:int)
    ==> (n:int) div ((n:int) div (m:int)) = (m:int) [1] by MESON_TAC
  [INT_DIVIDES_DIV_SELF;
  INT_MUL_DIV_EQ;
  INT_RING (parse_term "a * x:int = n /\\ a * y = n /\\ ~(n = &0) ==> x = y")];
|miz}));;

let INT_DIVIDES_DIV_DIVIDES = Miz3_inline.prove
 (`!n d e. d divides n /\ (n = &0 ==> e = &0)
           ==> (n div d divides e <=> n divides d * e)`,
  ("@binding:int.ml:1750:4:INT_DIVIDES_DIV_DIVIDES:0", {miz|!(n:int) (d:int) (e:int).
    (int_divides:int->int->bool) (d:int) (n:int) /\
    ((n:int) = (int_of_num:num->int)0
     ==> (e:int) = (int_of_num:num->int)0)
    ==> (int_divides:int->int->bool) ((n:int) div (d:int)) (e:int) =
        (int_divides:int->int->bool) (n:int)
        ((int_mul:int->int->int) (d:int) (e:int)) [1]
proof
  let n d e be int;
  (e:int) = (int_of_num:num->int)0
  ==> (int_mul:int->int->int) (d:int) ((n:int) div (d:int)) = (n:int) /\
      ((n:int) = (int_of_num:num->int)0
       ==> (e:int) = (int_of_num:num->int)0)
  ==> (int_divides:int->int->bool) ((n:int) div (d:int)) (e:int) =
      (int_divides:int->int->bool) (n:int)
      ((int_mul:int->int->int) (d:int) (e:int)) [2]
  proof
    assume (e:int) = (int_of_num:num->int)0 [3];
    (int_mul:int->int->int) (d:int) ((n:int) div (d:int)) = (n:int)
    ==> (int_divides:int->int->bool) ((n:int) div (d:int))
        ((int_of_num:num->int)0) =
        (int_divides:int->int->bool) (n:int)
        ((int_mul:int->int->int) (d:int) ((int_of_num:num->int)0)) [4]
      by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,4;
  ~((e:int) = (int_of_num:num->int)0)
  ==> (int_mul:int->int->int) (d:int) ((n:int) div (d:int)) = (n:int) /\
      ((n:int) = (int_of_num:num->int)0
       ==> (e:int) = (int_of_num:num->int)0)
  ==> (int_divides:int->int->bool) ((n:int) div (d:int)) (e:int) =
      (int_divides:int->int->bool) (n:int)
      ((int_mul:int->int->int) (d:int) (e:int)) [5]
  proof
    assume ~((e:int) = (int_of_num:num->int)0) [6];
    (int_mul:int->int->int) (d:int) ((n:int) div (d:int)) = (n:int) /\
    ~((n:int) = (int_of_num:num->int)0)
    ==> (int_divides:int->int->bool) ((n:int) div (d:int)) (e:int) =
        (int_divides:int->int->bool) (n:int)
        ((int_mul:int->int->int) (d:int) (e:int)) [7]
      by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,7;
  (int_mul:int->int->int) (d:int) ((n:int) div (d:int)) = (n:int) /\
  ((n:int) = (int_of_num:num->int)0
   ==> (e:int) = (int_of_num:num->int)0)
  ==> (int_divides:int->int->bool) ((n:int) div (d:int)) (e:int) =
      (int_divides:int->int->bool) (n:int)
      ((int_mul:int->int->int) (d:int) (e:int)) [8]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "e:int = &0")),2,5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [GSYM (CONJUNCT1 INT_MUL_DIV_EQ)]),8;
|miz}));;

let INT_DIVIDES_DIVIDES_DIV = Miz3_inline.prove
 (`!n d e. d divides n ==> (e divides (n div d) <=> (d * e) divides n)`,
  ("@binding:int.ml:1757:4:INT_DIVIDES_DIVIDES_DIV:0", {miz|!(n:int) (d:int) (e:int).
    (int_divides:int->int->bool) (d:int) (n:int)
    ==> (int_divides:int->int->bool) (e:int) ((n:int) div (d:int)) =
        (int_divides:int->int->bool)
        ((int_mul:int->int->int) (d:int) (e:int))
        (n:int) [1]
proof
  !(d:int) (e:int) (n:int).
      (int_divides:int->int->bool) (d:int) (n:int)
      ==> (int_divides:int->int->bool) (e:int) ((n:int) div (d:int)) =
          (int_divides:int->int->bool)
          ((int_mul:int->int->int) (d:int) (e:int))
          (n:int) [2]
  proof
    let d e n be int;
    (d:int) = (int_of_num:num->int)0
    ==> (int_mul:int->int->int) (d:int) ((n:int) div (d:int)) = (n:int)
    ==> (int_divides:int->int->bool) (e:int) ((n:int) div (d:int)) =
        (int_divides:int->int->bool)
        ((int_mul:int->int->int) (d:int) (e:int))
        (n:int) [3]
    proof
      assume (d:int) = (int_of_num:num->int)0 [4];
      (int_mul:int->int->int) ((int_of_num:num->int)0)
      ((int_of_num:num->int)0) =
      (n:int)
      ==> (int_divides:int->int->bool) (e:int) ((int_of_num:num->int)0) =
          (int_divides:int->int->bool)
          ((int_mul:int->int->int) ((int_of_num:num->int)0) (e:int))
          (n:int) [5] by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_ZERO; INT_DIV_0]),4,5;
    ~((d:int) = (int_of_num:num->int)0)
    ==> (int_mul:int->int->int) (d:int) ((n:int) div (d:int)) = (n:int)
    ==> (int_divides:int->int->bool) (e:int) ((n:int) div (d:int)) =
        (int_divides:int->int->bool)
        ((int_mul:int->int->int) (d:int) (e:int))
        (n:int) [6]
    proof
      assume ~((d:int) = (int_of_num:num->int)0) [7];
      (int_mul:int->int->int) (d:int) ((n:int) div (d:int)) = (n:int)
      ==> (int_divides:int->int->bool) (e:int) ((n:int) div (d:int)) =
          (int_divides:int->int->bool)
          ((int_mul:int->int->int) (d:int) (e:int))
          (n:int) [8] by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_ZERO; INT_DIV_0]),7,8;
    (int_mul:int->int->int) (d:int) ((n:int) div (d:int)) = (n:int)
    ==> (int_divides:int->int->bool) (e:int) ((n:int) div (d:int)) =
        (int_divides:int->int->bool)
        ((int_mul:int->int->int) (d:int) (e:int))
        (n:int) [9]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "d:int = &0")),3,6;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM (CONJUNCT1 INT_MUL_DIV_EQ)]),9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INT_DIVIDES_DIVIDES_DIV_EQ = Miz3_inline.prove
 (`!n d e. d divides n /\ e divides (n div d) <=> (d * e) divides n`,
  ("@binding:int.ml:1764:4:INT_DIVIDES_DIVIDES_DIV_EQ:0", {miz|!(n:int) (d:int) (e:int).
    ((int_divides:int->int->bool) (d:int) (n:int) /\
     (int_divides:int->int->bool) (e:int) ((n:int) div (d:int))) =
    (int_divides:int->int->bool)
    ((int_mul:int->int->int) (d:int) (e:int))
    (n:int) [1]
proof
  !(d:int) (e:int) (n:int).
      ((int_divides:int->int->bool) (d:int) (n:int) /\
       (int_divides:int->int->bool) (e:int) ((n:int) div (d:int))) =
      (int_divides:int->int->bool)
      ((int_mul:int->int->int) (d:int) (e:int))
      (n:int) [2]
  proof
    let d e n be int;
    (int_divides:int->int->bool) ((int_mul:int->int->int) (d:int) (e:int))
    (n:int)
    ==> (int_divides:int->int->bool) (d:int) (n:int) [3] by INTEGER_TAC;
    ((int_divides:int->int->bool)
     ((int_mul:int->int->int) (d:int) (e:int))
     (n:int)
     ==> (int_divides:int->int->bool) (d:int) (n:int)) /\
    ((int_divides:int->int->bool) (d:int) (n:int)
     ==> (int_divides:int->int->bool) (e:int) ((n:int) div (d:int)) =
         (int_divides:int->int->bool)
         ((int_mul:int->int->int) (d:int) (e:int))
         (n:int)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_DIVIDES_DIVIDES_DIV]),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(r ==> p) /\\ (p ==> (q <=> r)) ==> (p /\\ q <=> r)"))),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Arithmetic operations also on div and rem, hence the whole lot.           *)
(* ------------------------------------------------------------------------- *)

let INT_DIV_CONV,INT_REM_CONV =
  let pth = prove
   (`q * n + r = m ==> &0 <= r ==> r < abs n ==> m div n = q /\ m rem n = r`,
    MESON_TAC[INT_DIVMOD_UNIQ])
  and m = `m:int` and n = `n:int` and q = `q:int` and r = `r:int`
  and dtm = `(div)` and mtm = `(rem)` in
  let emod_num x y =
    let r = mod_num x y in
    if r </ num 0 then r +/ abs_num y else r in
  let equo_num x y = quo_num (x -/ emod_num x y) y in
  let INT_DIVMOD_CONV x y =
    let k = equo_num x y
    and l = emod_num x y in
    let th0 = INST [mk_intconst x,m; mk_intconst y,n;
                    mk_intconst k,q; mk_intconst l,r] pth in
    let tm0 = lhand(lhand(concl th0)) in
    let th1 = (LAND_CONV INT_MUL_CONV THENC INT_ADD_CONV) tm0 in
    let th2 = MP th0 th1 in
    let tm2 = lhand(concl th2) in
    let th3 = MP th2 (EQT_ELIM(INT_LE_CONV tm2)) in
    let tm3 = lhand(concl th3) in
    MP th3 (EQT_ELIM((RAND_CONV INT_ABS_CONV THENC INT_LT_CONV) tm3)) in
  (fun tm -> try let l,r = dest_binop dtm tm in
                 CONJUNCT1(INT_DIVMOD_CONV (dest_intconst l) (dest_intconst r))
             with Failure _ -> failwith "INT_DIV_CONV"),
  (fun tm -> try let l,r = dest_binop mtm tm in
                 CONJUNCT2(INT_DIVMOD_CONV (dest_intconst l) (dest_intconst r))
             with Failure _ -> failwith "INT_MOD_CONV");;

let int_red_conv_list =
    [`x <= y`,INT_LE_CONV;
     `x < y`,INT_LT_CONV;
     `x >= y`,INT_GE_CONV;
     `x > y`,INT_GT_CONV;
     `x:int = y`,INT_EQ_CONV;
     `--x`,CHANGED_CONV INT_NEG_CONV;
     `int_sgn(x)`,INT_SGN_CONV;
     `abs(x)`,INT_ABS_CONV;
     `x + y`,INT_ADD_CONV;
     `x - y`,INT_SUB_CONV;
     `x * y`,INT_MUL_CONV;
     `x div y`,INT_DIV_CONV;
     `x rem y`,INT_REM_CONV;
     `x pow n`,INT_POW_CONV;
     `max x y`,INT_MAX_CONV;
     `min x y`,INT_MIN_CONV];;

let INT_RED_CONV =
  let gconv_net = itlist (uncurry net_of_conv) int_red_conv_list
    (basic_net()) in
  REWRITES_CONV gconv_net;;

let INT_REDUCE_CONV = DEPTH_CONV INT_RED_CONV;;

let int_compute_add_convs =
  let convlist = map (fun pat,the_conv ->
    let c,args = strip_comb pat in (c,length args,the_conv))
    int_red_conv_list in
  fun (compset:Compute.compset) ->
    itlist (fun newc () -> Compute.add_conv newc compset) convlist ();;

let INT_COMPUTE_CONV =
  let cs = Compute.bool_compset () in
  Compute.set_skip cs `COND: bool -> A -> A -> A` (Some 1);
  int_compute_add_convs cs;
  Compute.WEAK_CBV_CONV cs;;

(* ------------------------------------------------------------------------- *)
(* Integer analogs of the usual even/odd combining theorems EVEN_ADD etc.    *)
(* ------------------------------------------------------------------------- *)

let INT_2_DIVIDES_ADD = Miz3_inline.prove
 (`!m n:int. &2 divides (m + n) <=> (&2 divides m <=> &2 divides n)`,
  ("@binding:int.ml:1845:4:INT_2_DIVIDES_ADD:0", {miz|!(m:int) (n:int).
    (int_divides:int->int->bool) ((int_of_num:num->int)2)
    ((int_add:int->int->int) (m:int) (n:int)) =
    (int_divides:int->int->bool) ((int_of_num:num->int)2) (m:int) =
    (int_divides:int->int->bool) ((int_of_num:num->int)2) (n:int) [1]
proof
  let m n be int;
  (m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0
  ==> ((int_add:int->int->int) ((m:int) rem (int_of_num:num->int)2)
       ((n:int) rem (int_of_num:num->int)2) rem
       (int_of_num:num->int)2 =
       (int_of_num:num->int)0) =
      ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
      (n:int) rem (int_of_num:num->int)2 =
      (int_of_num:num->int)0 [2]
  proof
    assume (m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0 [3];
    (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0
    ==> ((int_add:int->int->int) ((m:int) rem (int_of_num:num->int)2)
         ((n:int) rem (int_of_num:num->int)2) rem
         (int_of_num:num->int)2 =
         (int_of_num:num->int)0) =
        ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
        (n:int) rem (int_of_num:num->int)2 =
        (int_of_num:num->int)0 [4]
    proof
      assume (n:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)0 [5];
      (int_add:int->int->int) ((int_of_num:num->int)0)
      ((int_of_num:num->int)0) rem
      (int_of_num:num->int)2 =
      (int_of_num:num->int)0 [6]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC INT_REDUCE_CONV),3,5;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,5,6;
    (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
    ==> ((int_add:int->int->int) ((m:int) rem (int_of_num:num->int)2)
         ((n:int) rem (int_of_num:num->int)2) rem
         (int_of_num:num->int)2 =
         (int_of_num:num->int)0) =
        ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
        (n:int) rem (int_of_num:num->int)2 =
        (int_of_num:num->int)0 [7]
    proof
      assume (n:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)1 [8];
      ((int_add:int->int->int) ((int_of_num:num->int)0)
       ((int_of_num:num->int)1) rem
       (int_of_num:num->int)2 =
       (int_of_num:num->int)0) =
      (int_of_num:num->int)1 =
      (int_of_num:num->int)0 [9]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC INT_REDUCE_CONV),3,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,8,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_TAC (SPEC (parse_term "n:int") INT_REM_2_CASES)),3,4,7;
  (m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
  ==> ((int_add:int->int->int) ((m:int) rem (int_of_num:num->int)2)
       ((n:int) rem (int_of_num:num->int)2) rem
       (int_of_num:num->int)2 =
       (int_of_num:num->int)0) =
      ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
      (n:int) rem (int_of_num:num->int)2 =
      (int_of_num:num->int)0 [10]
  proof
    assume (m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 [11];
    (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0
    ==> ((int_add:int->int->int) ((m:int) rem (int_of_num:num->int)2)
         ((n:int) rem (int_of_num:num->int)2) rem
         (int_of_num:num->int)2 =
         (int_of_num:num->int)0) =
        ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
        (n:int) rem (int_of_num:num->int)2 =
        (int_of_num:num->int)0 [12]
    proof
      assume (n:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)0 [13];
      ((int_add:int->int->int) ((int_of_num:num->int)1)
       ((int_of_num:num->int)0) rem
       (int_of_num:num->int)2 =
       (int_of_num:num->int)0) =
      (int_of_num:num->int)1 =
      (int_of_num:num->int)0 [14]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC INT_REDUCE_CONV),11,13;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),11,13,14;
    (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
    ==> ((int_add:int->int->int) ((m:int) rem (int_of_num:num->int)2)
         ((n:int) rem (int_of_num:num->int)2) rem
         (int_of_num:num->int)2 =
         (int_of_num:num->int)0) =
        ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
        (n:int) rem (int_of_num:num->int)2 =
        (int_of_num:num->int)0 [15]
    proof
      assume (n:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)1 [16];
      (int_add:int->int->int) ((int_of_num:num->int)1)
      ((int_of_num:num->int)1) rem
      (int_of_num:num->int)2 =
      (int_of_num:num->int)0 [17]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC INT_REDUCE_CONV),11,16;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),11,16,17;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_TAC (SPEC (parse_term "n:int") INT_REM_2_CASES)),11,12,15;
  ((int_add:int->int->int) ((m:int) rem (int_of_num:num->int)2)
   ((n:int) rem (int_of_num:num->int)2) rem
   (int_of_num:num->int)2 =
   (int_of_num:num->int)0) =
  ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
  (n:int) rem (int_of_num:num->int)2 =
  (int_of_num:num->int)0 [18]
    by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_TAC (SPEC (parse_term "m:int") INT_REM_2_CASES)),2,10;
  ((int_add:int->int->int) (m:int) (n:int) rem (int_of_num:num->int)2 =
   (int_of_num:num->int)0) =
  ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
  (n:int) rem (int_of_num:num->int)2 =
  (int_of_num:num->int)0 [19]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM INT_ADD_REM]),18;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_REM_2_DIVIDES]),19;
|miz}));;

let INT_2_DIVIDES_SUB = Miz3_inline.prove
 (`!m n:int. &2 divides (m - n) <=> (&2 divides m <=> &2 divides n)`,
  ("@binding:int.ml:1853:4:INT_2_DIVIDES_SUB:0", {miz|!(m:int) (n:int).
    (int_divides:int->int->bool) ((int_of_num:num->int)2)
    ((int_sub:int->int->int) (m:int) (n:int)) =
    (int_divides:int->int->bool) ((int_of_num:num->int)2) (m:int) =
    (int_divides:int->int->bool) ((int_of_num:num->int)2) (n:int) [1]
proof
  let m n be int;
  (m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0
  ==> ((int_sub:int->int->int) ((m:int) rem (int_of_num:num->int)2)
       ((n:int) rem (int_of_num:num->int)2) rem
       (int_of_num:num->int)2 =
       (int_of_num:num->int)0) =
      ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
      (n:int) rem (int_of_num:num->int)2 =
      (int_of_num:num->int)0 [2]
  proof
    assume (m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0 [3];
    (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0
    ==> ((int_sub:int->int->int) ((m:int) rem (int_of_num:num->int)2)
         ((n:int) rem (int_of_num:num->int)2) rem
         (int_of_num:num->int)2 =
         (int_of_num:num->int)0) =
        ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
        (n:int) rem (int_of_num:num->int)2 =
        (int_of_num:num->int)0 [4]
    proof
      assume (n:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)0 [5];
      (int_sub:int->int->int) ((int_of_num:num->int)0)
      ((int_of_num:num->int)0) rem
      (int_of_num:num->int)2 =
      (int_of_num:num->int)0 [6]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC INT_REDUCE_CONV),3,5;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,5,6;
    (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
    ==> ((int_sub:int->int->int) ((m:int) rem (int_of_num:num->int)2)
         ((n:int) rem (int_of_num:num->int)2) rem
         (int_of_num:num->int)2 =
         (int_of_num:num->int)0) =
        ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
        (n:int) rem (int_of_num:num->int)2 =
        (int_of_num:num->int)0 [7]
    proof
      assume (n:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)1 [8];
      ((int_sub:int->int->int) ((int_of_num:num->int)0)
       ((int_of_num:num->int)1) rem
       (int_of_num:num->int)2 =
       (int_of_num:num->int)0) =
      (int_of_num:num->int)1 =
      (int_of_num:num->int)0 [9]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC INT_REDUCE_CONV),3,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,8,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_TAC (SPEC (parse_term "n:int") INT_REM_2_CASES)),3,4,7;
  (m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
  ==> ((int_sub:int->int->int) ((m:int) rem (int_of_num:num->int)2)
       ((n:int) rem (int_of_num:num->int)2) rem
       (int_of_num:num->int)2 =
       (int_of_num:num->int)0) =
      ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
      (n:int) rem (int_of_num:num->int)2 =
      (int_of_num:num->int)0 [10]
  proof
    assume (m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 [11];
    (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0
    ==> ((int_sub:int->int->int) ((m:int) rem (int_of_num:num->int)2)
         ((n:int) rem (int_of_num:num->int)2) rem
         (int_of_num:num->int)2 =
         (int_of_num:num->int)0) =
        ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
        (n:int) rem (int_of_num:num->int)2 =
        (int_of_num:num->int)0 [12]
    proof
      assume (n:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)0 [13];
      ((int_sub:int->int->int) ((int_of_num:num->int)1)
       ((int_of_num:num->int)0) rem
       (int_of_num:num->int)2 =
       (int_of_num:num->int)0) =
      (int_of_num:num->int)1 =
      (int_of_num:num->int)0 [14]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC INT_REDUCE_CONV),11,13;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),11,13,14;
    (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
    ==> ((int_sub:int->int->int) ((m:int) rem (int_of_num:num->int)2)
         ((n:int) rem (int_of_num:num->int)2) rem
         (int_of_num:num->int)2 =
         (int_of_num:num->int)0) =
        ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
        (n:int) rem (int_of_num:num->int)2 =
        (int_of_num:num->int)0 [15]
    proof
      assume (n:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)1 [16];
      (int_sub:int->int->int) ((int_of_num:num->int)1)
      ((int_of_num:num->int)1) rem
      (int_of_num:num->int)2 =
      (int_of_num:num->int)0 [17]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC INT_REDUCE_CONV),11,16;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),11,16,17;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_TAC (SPEC (parse_term "n:int") INT_REM_2_CASES)),11,12,15;
  ((int_sub:int->int->int) ((m:int) rem (int_of_num:num->int)2)
   ((n:int) rem (int_of_num:num->int)2) rem
   (int_of_num:num->int)2 =
   (int_of_num:num->int)0) =
  ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
  (n:int) rem (int_of_num:num->int)2 =
  (int_of_num:num->int)0 [18]
    by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_TAC (SPEC (parse_term "m:int") INT_REM_2_CASES)),2,10;
  ((int_sub:int->int->int) (m:int) (n:int) rem (int_of_num:num->int)2 =
   (int_of_num:num->int)0) =
  ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) =
  (n:int) rem (int_of_num:num->int)2 =
  (int_of_num:num->int)0 [19]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM INT_SUB_REM]),18;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_REM_2_DIVIDES]),19;
|miz}));;

let INT_2_DIVIDES_MUL = Miz3_inline.prove
 (`!m n:int. &2 divides (m * n) <=> &2 divides m \/ &2 divides n`,
  ("@binding:int.ml:1861:4:INT_2_DIVIDES_MUL:0", {miz|!(m:int) (n:int).
    (int_divides:int->int->bool) ((int_of_num:num->int)2)
    ((int_mul:int->int->int) (m:int) (n:int)) =
    ((int_divides:int->int->bool) ((int_of_num:num->int)2) (m:int) \/
     (int_divides:int->int->bool) ((int_of_num:num->int)2) (n:int)) [1]
proof
  let m n be int;
  (m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0
  ==> ((int_mul:int->int->int) ((m:int) rem (int_of_num:num->int)2)
       ((n:int) rem (int_of_num:num->int)2) rem
       (int_of_num:num->int)2 =
       (int_of_num:num->int)0) =
      ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0 \/
       (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) [2]
  proof
    assume (m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0 [3];
    (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0
    ==> ((int_mul:int->int->int) ((m:int) rem (int_of_num:num->int)2)
         ((n:int) rem (int_of_num:num->int)2) rem
         (int_of_num:num->int)2 =
         (int_of_num:num->int)0) =
        ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0 \/
         (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) [4]
    proof
      assume (n:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)0 [5];
      (int_mul:int->int->int) ((int_of_num:num->int)0)
      ((int_of_num:num->int)0) rem
      (int_of_num:num->int)2 =
      (int_of_num:num->int)0 [6]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC INT_REDUCE_CONV),3,5;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,5,6;
    (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
    ==> ((int_mul:int->int->int) ((m:int) rem (int_of_num:num->int)2)
         ((n:int) rem (int_of_num:num->int)2) rem
         (int_of_num:num->int)2 =
         (int_of_num:num->int)0) =
        ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0 \/
         (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) [7]
    proof
      assume (n:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)1 [8];
      (int_mul:int->int->int) ((int_of_num:num->int)0)
      ((int_of_num:num->int)1) rem
      (int_of_num:num->int)2 =
      (int_of_num:num->int)0 [9]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC INT_REDUCE_CONV),3,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,8,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_TAC (SPEC (parse_term "n:int") INT_REM_2_CASES)),3,4,7;
  (m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
  ==> ((int_mul:int->int->int) ((m:int) rem (int_of_num:num->int)2)
       ((n:int) rem (int_of_num:num->int)2) rem
       (int_of_num:num->int)2 =
       (int_of_num:num->int)0) =
      ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0 \/
       (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) [10]
  proof
    assume (m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 [11];
    (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0
    ==> ((int_mul:int->int->int) ((m:int) rem (int_of_num:num->int)2)
         ((n:int) rem (int_of_num:num->int)2) rem
         (int_of_num:num->int)2 =
         (int_of_num:num->int)0) =
        ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0 \/
         (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) [12]
    proof
      assume (n:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)0 [13];
      (int_mul:int->int->int) ((int_of_num:num->int)1)
      ((int_of_num:num->int)0) rem
      (int_of_num:num->int)2 =
      (int_of_num:num->int)0 [14]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC INT_REDUCE_CONV),11,13;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),11,13,14;
    (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
    ==> ((int_mul:int->int->int) ((m:int) rem (int_of_num:num->int)2)
         ((n:int) rem (int_of_num:num->int)2) rem
         (int_of_num:num->int)2 =
         (int_of_num:num->int)0) =
        ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0 \/
         (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) [15]
    proof
      assume (n:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)1 [16];
      ((int_mul:int->int->int) ((int_of_num:num->int)1)
       ((int_of_num:num->int)1) rem
       (int_of_num:num->int)2 =
       (int_of_num:num->int)0) =
      (int_of_num:num->int)1 =
      (int_of_num:num->int)0 [17]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC INT_REDUCE_CONV),11,16;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),11,16,17;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_TAC (SPEC (parse_term "n:int") INT_REM_2_CASES)),11,12,15;
  ((int_mul:int->int->int) ((m:int) rem (int_of_num:num->int)2)
   ((n:int) rem (int_of_num:num->int)2) rem
   (int_of_num:num->int)2 =
   (int_of_num:num->int)0) =
  ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0 \/
   (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) [18]
    by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_TAC (SPEC (parse_term "m:int") INT_REM_2_CASES)),2,10;
  ((int_mul:int->int->int) (m:int) (n:int) rem (int_of_num:num->int)2 =
   (int_of_num:num->int)0) =
  ((m:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0 \/
   (n:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0) [19]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM INT_MUL_REM]),18;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_REM_2_DIVIDES]),19;
|miz}));;

let INT_2_DIVIDES_POW = Miz3_inline.prove
 (`!n k. &2 divides (n pow k) <=> &2 divides n /\ ~(k = 0)`,
  ("@binding:int.ml:1869:4:INT_2_DIVIDES_POW:0", {miz|!(n:int) (k:num).
    (int_divides:int->int->bool) ((int_of_num:num->int)2)
    ((int_pow:int->num->int) (n:int) (k:num)) =
    ((int_divides:int->int->bool) ((int_of_num:num->int)2) (n:int) /\
     ~((k:num) = 0)) [1]
proof
  let n be int;
  (int_of_num:num->int)1 rem (int_of_num:num->int)2 =
  (int_of_num:num->int)1 [2] by CONV_TAC INT_REDUCE_CONV;
  ~(int_divides:int->int->bool) ((int_of_num:num->int)2)
   ((int_of_num:num->int)1) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM (CONJUNCT2 INT_REM_2_DIVIDES)]),2;
  (int_divides:int->int->bool) ((int_of_num:num->int)2)
  ((int_pow:int->num->int) (n:int) 0) =
  ((int_divides:int->int->bool) ((int_of_num:num->int)2) (n:int) /\
   ~(0 = 0)) [4] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_POW]),3;
  !(k:num).
      (int_divides:int->int->bool) ((int_of_num:num->int)2)
      ((int_pow:int->num->int) (n:int) (k:num)) =
      ((int_divides:int->int->bool) ((int_of_num:num->int)2) (n:int) /\
       ~((k:num) = 0))
      ==> (int_divides:int->int->bool) ((int_of_num:num->int)2)
          ((int_pow:int->num->int) (n:int) ((SUC:num->num) (k:num))) =
          ((int_divides:int->int->bool) ((int_of_num:num->int)2)
           (n:int) /\
           ~((SUC:num->num) (k:num) = 0)) [5]
  proof
    let k be num;
    assume (int_divides:int->int->bool) ((int_of_num:num->int)2)
           ((int_pow:int->num->int) (n:int) (k:num)) =
           ((int_divides:int->int->bool) ((int_of_num:num->int)2)
            (n:int) /\
            ~((k:num) = 0)) [6];
    ((int_divides:int->int->bool) ((int_of_num:num->int)2) (n:int) \/
     (int_divides:int->int->bool) ((int_of_num:num->int)2) (n:int) /\
     ~((k:num) = 0)) =
    (int_divides:int->int->bool) ((int_of_num:num->int)2) (n:int) [7]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC TAUT),6;
    (int_divides:int->int->bool) ((int_of_num:num->int)2)
    ((int_mul:int->int->int) (n:int)
    ((int_pow:int->num->int) (n:int) (k:num))) =
    ((int_divides:int->int->bool) ((int_of_num:num->int)2) (n:int) /\
     ~((SUC:num->num) (k:num) = 0)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_2_DIVIDES_MUL; NOT_SUC]),6,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_POW]),6,8;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),4,5;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Pushing and pulling to combine nested rem terms into a single rem.        *)
(* ------------------------------------------------------------------------- *)

let INT_REM_DOWN_CONV =
  let addmul_conv = GEN_REWRITE_CONV I
    [GSYM INT_NEG_REM; GSYM INT_ADD_REM; GSYM INT_SUB_REM;
     GSYM INT_MUL_REM; GSYM INT_POW_REM]
  and mod_conv = GEN_REWRITE_CONV I [INT_REM_REM] in
  let rec downconv tm =
   ((addmul_conv THENC LAND_CONV downconv) ORELSEC
    (mod_conv THENC downconv) ORELSEC
    SUB_CONV downconv) tm
  and upconv =
    GEN_REWRITE_CONV DEPTH_CONV
     [INT_NEG_REM; INT_ADD_REM; INT_SUB_REM; INT_MUL_REM;
      INT_POW_REM; INT_REM_REM] in
  downconv THENC upconv;;

(* ------------------------------------------------------------------------- *)
(* Reduction of (a pow k) rem n keeping intermediates reduced.               *)
(* ------------------------------------------------------------------------- *)

let INT_POW_REM_CONV =
  let pth_0,pth_1 = (CONJ_PAIR o prove)
   (`((&m pow k) rem &n = &(m EXP k MOD n) /\
      (&m pow k) rem (-- &n) = &(m EXP k MOD n)) /\
     ((-- &m pow k) rem &n =
      if EVEN k then &(m EXP k MOD n) else (-- &(m EXP k MOD n)) rem &n) /\
     ((-- &m pow k) rem (-- &n) =
      if EVEN k then &(m EXP k MOD n) else (-- &(m EXP k MOD n)) rem &n)`,
    REWRITE_TAC[INT_REM_RNEG; INT_POW_NEG] THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN REFL_TAC) in
  let conv =
    (GEN_REWRITE_CONV I [pth_0] THENC RAND_CONV EXP_MOD_CONV) ORELSEC
    (GEN_REWRITE_CONV I [pth_1] THENC
     RATOR_CONV(LAND_CONV NUM_EVEN_CONV) THENC
     GEN_REWRITE_CONV I [COND_CLAUSES] THENC
     (RAND_CONV EXP_MOD_CONV ORELSEC
      (LAND_CONV
       (RAND_CONV(RAND_CONV EXP_MOD_CONV THENC TRY_CONV INT_NEG_CONV)) THENC
        INT_REM_CONV))) in
  fun tm ->
    match tm with
      Comb(Comb(Const("rem",_),
                Comb(Comb(Const("int_pow",_),m),k)),n)
      when is_intconst m && is_numeral k && is_intconst n -> conv tm
  | _ -> failwith "INT_POW_REM_CONV";;

(* ------------------------------------------------------------------------- *)
(* Existence of integer gcd, and the Bezout identity.                        *)
(* ------------------------------------------------------------------------- *)

let WF_INT_MEASURE = Miz3_inline.prove
 (`!P m. (!x. &0 <= m(x)) /\ (!x. (!y. m(y) < m(x) ==> P(y)) ==> P(x))
         ==> !x:A. P(x)`,
  ("@binding:int.ml:1932:4:WF_INT_MEASURE:0", {miz|!(P:A->bool) (m:A->int).
    (!(x:A).
         (int_le:int->int->bool) ((int_of_num:num->int)0)
         ((m:A->int) (x:A))) /\
    (!(x:A).
         (!(y:A).
              (int_lt:int->int->bool) ((m:A->int) (y:A))
              ((m:A->int) (x:A))
              ==> (P:A->bool) (y:A))
         ==> (P:A->bool) (x:A))
    ==> (!(x:A). (P:A->bool) (x:A)) [1]
proof
  !(m:A->int) (P:A->bool) (x:A).
      (!(x':A).
           (!(y:A).
                (int_lt:int->int->bool) ((m:A->int) (y:A))
                ((m:A->int) (x':A))
                ==> (P:A->bool) (y:A))
           ==> (P:A->bool) (x':A))
      ==> (!(x':A).
               (int_le:int->int->bool) ((int_of_num:num->int)0)
               ((m:A->int) (x':A)))
      ==> (P:A->bool) (x:A) [2]
  proof
    let m be A->int;
    let P be A->bool;
    let x be A;
    assume !(x:A).
               (!(y:A).
                    (int_lt:int->int->bool) ((m:A->int) (y:A))
                    ((m:A->int) (x:A))
                    ==> (P:A->bool) (y:A))
               ==> (P:A->bool) (x:A) [3];
    assume !(x:A).
               (int_le:int->int->bool) ((int_of_num:num->int)0)
               ((m:A->int) (x:A)) [4];
    !(i:int).
        (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int)
        ==> (!(i':int).
                 (int_le:int->int->bool) ((int_of_num:num->int)0)
                 (i':int)
                 ==> (int_lt:int->int->bool) (i':int) (i:int)
                 ==> (!(x:A).
                          (m:A->int) (x:A) = (i':int)
                          ==> (P:A->bool) (x:A)))
        ==> (!(x:A). (m:A->int) (x:A) = (i:int) ==> (P:A->bool) (x:A)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,3;
    !(n:num).
        (!(m':num).
             (m':num) < (n:num)
             ==> (!(x:A).
                      (m:A->int) (x:A) = (int_of_num:num->int)(m':num)
                      ==> (P:A->bool) (x:A)))
        ==> (!(x:A).
                 (m:A->int) (x:A) = (int_of_num:num->int)(n:num)
                 ==> (P:A->bool) (x:A)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM INT_OF_NUM_LT; INT_FORALL_POS]),4,3,5;
    !(n:num) (x:A).
        (m:A->int) (x:A) = (int_of_num:num->int)(n:num)
        ==> (P:A->bool) (x:A) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC num_WF),4,3,6;
    (!(i:int).
         (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int)
         ==> (!(x':A).
                  (m:A->int) (x':A) = (i:int) ==> (P:A->bool) (x':A)))
    ==> (P:A->bool) (x:A) [8]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,3;
    (!(n:num) (x':A).
         (m:A->int) (x':A) = (int_of_num:num->int)(n:num)
         ==> (P:A->bool) (x':A))
    ==> (P:A->bool) (x:A) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM INT_OF_NUM_LT; INT_FORALL_POS]),4,3,8;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!(n:num) (x:A).\n    (m:A->int) (x:A) = (int_of_num:num->int)(n:num) ==> (P:A->bool) (x:A)")
  MP_TAC),4,3,7,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let WF_INT_MEASURE_2 = Miz3_inline.prove
 (`!P m. (!x y. &0 <= m x y) /\
         (!x y. (!x' y'. m x' y' < m x y ==> P x' y') ==> P x y)
         ==> !x:A y:B. P x y`,
  ("@binding:int.ml:1939:4:WF_INT_MEASURE_2:0", {miz|!(P:A->B->bool) (m:A->B->int).
    (!(x:A) (y:B).
         (int_le:int->int->bool) ((int_of_num:num->int)0)
         ((m:A->B->int) (x:A) (y:B))) /\
    (!(x:A) (y:B).
         (!(x':A) (y':B).
              (int_lt:int->int->bool) ((m:A->B->int) (x':A) (y':B))
              ((m:A->B->int) (x:A) (y:B))
              ==> (P:A->B->bool) (x':A) (y':B))
         ==> (P:A->B->bool) (x:A) (y:B))
    ==> (!(x:A) (y:B). (P:A->B->bool) (x:A) (y:B)) [1] by REWRITE_TAC [FORALL_UNCURRY; GSYM FORALL_PAIR_THM; WF_INT_MEASURE];
|miz}));;

let INT_GCD_EXISTS = Miz3_inline.prove
 (`!a b. ?d. d divides a /\ d divides b /\ ?x y. d = a * x + b * y`,
  ("@binding:int.ml:1945:4:INT_GCD_EXISTS:0", {miz|!(a:int) (b:int).
    ?(d:int).
        (int_divides:int->int->bool) (d:int) (a:int) /\
        (int_divides:int->int->bool) (d:int) (b:int) /\
        (?(x:int) (y:int).
             (d:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (a:int) (x:int))
             ((int_mul:int->int->int) (b:int) (y:int))) [1]
proof
  !(a:int) (b:int).
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_add:int->int->int) ((int_abs:int->int) (a:int))
      ((int_abs:int->int) (b:int))) [2]
  proof
    let a b be int;
  qed by INT_ARITH_TAC;
  !(a:int) (b:int).
      (!(x':int) (y':int).
           (int_lt:int->int->bool)
           ((int_add:int->int->int) ((int_abs:int->int) (x':int))
           ((int_abs:int->int) (y':int)))
           ((int_add:int->int->int) ((int_abs:int->int) (a:int))
           ((int_abs:int->int) (b:int)))
           ==> (?(d:int).
                    (int_divides:int->int->bool) (d:int) (x':int) /\
                    (int_divides:int->int->bool) (d:int) (y':int) /\
                    (?(x:int) (y:int).
                         (d:int) =
                         (int_add:int->int->int)
                         ((int_mul:int->int->int) (x':int) (x:int))
                         ((int_mul:int->int->int) (y':int) (y:int)))))
      ==> (?(d:int).
               (int_divides:int->int->bool) (d:int) (a:int) /\
               (int_divides:int->int->bool) (d:int) (b:int) /\
               (?(x:int) (y:int).
                    (d:int) =
                    (int_add:int->int->int)
                    ((int_mul:int->int->int) (a:int) (x:int))
                    ((int_mul:int->int->int) (b:int) (y:int)))) [3]
  proof
    let a b be int;
    assume !(x':int) (y':int).
               (int_lt:int->int->bool)
               ((int_add:int->int->int) ((int_abs:int->int) (x':int))
               ((int_abs:int->int) (y':int)))
               ((int_add:int->int->int) ((int_abs:int->int) (a:int))
               ((int_abs:int->int) (b:int)))
               ==> (?(d:int).
                        (int_divides:int->int->bool) (d:int) (x':int) /\
                        (int_divides:int->int->bool) (d:int) (y':int) /\
                        (?(x:int) (y:int).
                             (d:int) =
                             (int_add:int->int->int)
                             ((int_mul:int->int->int) (x':int) (x:int))
                             ((int_mul:int->int->int) (y':int) (y:int)))) [4];
    (a:int) = (int_of_num:num->int)0
    ==> (?(d:int).
             (int_divides:int->int->bool) (d:int) (a:int) /\
             (int_divides:int->int->bool) (d:int) (b:int) /\
             (?(x:int) (y:int).
                  (d:int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int) (x:int))
                  ((int_mul:int->int->int) (b:int) (y:int)))) [5]
    proof
      assume (a:int) = (int_of_num:num->int)0 [6];
      ?(d:int).
          (int_divides:int->int->bool) (d:int) (b:int) /\
          (?(y:int). (d:int) = (int_mul:int->int->int) (b:int) (y:int)) [7] by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC
  [INTEGER_RULE (parse_term "(int_divides:int->int->bool) (d:int) (d:int)");
  INT_MUL_RID]),4,6;
      ?(d:int).
          (int_divides:int->int->bool) (d:int) (b:int) /\
          (?(x:int) (y:int).
               (d:int) =
               (int_add:int->int->int)
               ((int_mul:int->int->int) ((int_of_num:num->int)0)
               (x:int))
               ((int_mul:int->int->int) (b:int) (y:int))) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INT_MUL_LZERO; INT_ADD_LID; INT_ADD_RID]),4,6,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [INTEGER_RULE (parse_term "d divides &0")]),4,6,8;
    (b:int) = (int_of_num:num->int)0
    ==> (?(d:int).
             (int_divides:int->int->bool) (d:int) (a:int) /\
             (int_divides:int->int->bool) (d:int) (b:int) /\
             (?(x:int) (y:int).
                  (d:int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int) (x:int))
                  ((int_mul:int->int->int) (b:int) (y:int)))) [9]
    proof
      assume (b:int) = (int_of_num:num->int)0 [10];
      ?(d:int).
          (int_divides:int->int->bool) (d:int) (a:int) /\
          (?(x:int). (d:int) = (int_mul:int->int->int) (a:int) (x:int)) [11] by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC
  [INTEGER_RULE (parse_term "(int_divides:int->int->bool) (d:int) (d:int)");
  INT_MUL_RID]),4,10;
      ?(d:int).
          (int_divides:int->int->bool) (d:int) (a:int) /\
          (?(x:int) (y:int).
               (d:int) =
               (int_add:int->int->int)
               ((int_mul:int->int->int) (a:int) (x:int))
               ((int_mul:int->int->int) ((int_of_num:num->int)0)
               (y:int))) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INT_MUL_LZERO; INT_ADD_LID; INT_ADD_RID]),4,10,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [INTEGER_RULE (parse_term "d divides &0")]),4,10,12;
    (a:int) = (int_of_num:num->int)0 \/
    (b:int) = (int_of_num:num->int)0
    ==> (?(d:int).
             (int_divides:int->int->bool) (d:int) (a:int) /\
             (int_divides:int->int->bool) (d:int) (b:int) /\
             (?(x:int) (y:int).
                  (d:int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int) (x:int))
                  ((int_mul:int->int->int) (b:int) (y:int)))) [13]
      by MIZ3_HOL_BRANCHES [""] 2 (STRIP_TAC),4,5,9;
    !(d:int).
        (int_divides:int->int->bool) (d:int)
        ((int_sub:int->int->int) (a:int) (b:int)) /\
        (int_divides:int->int->bool) (d:int) (b:int) /\
        (?(x:int) (y:int).
             (d:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int)
              ((int_sub:int->int->int) (a:int) (b:int))
             (x:int))
             ((int_mul:int->int->int) (b:int) (y:int)))
        ==> (int_divides:int->int->bool) (d:int) (a:int) /\
            (int_divides:int->int->bool) (d:int) (b:int) /\
            (?(x:int) (y:int).
                 (d:int) =
                 (int_add:int->int->int)
                 ((int_mul:int->int->int) (a:int) (x:int))
                 ((int_mul:int->int->int) (b:int) (y:int))) [14]
      by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),4;
    (?(d:int).
         (int_divides:int->int->bool) (d:int)
         ((int_sub:int->int->int) (a:int) (b:int)) /\
         (int_divides:int->int->bool) (d:int) (b:int) /\
         (?(x:int) (y:int).
              (d:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int)
               ((int_sub:int->int->int) (a:int) (b:int))
              (x:int))
              ((int_mul:int->int->int) (b:int) (y:int))))
    ==> (?(d:int).
             (int_divides:int->int->bool) (d:int) (a:int) /\
             (int_divides:int->int->bool) (d:int) (b:int) /\
             (?(x:int) (y:int).
                  (d:int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int) (x:int))
                  ((int_mul:int->int->int) (b:int) (y:int)))) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),4,14;
    !(d:int).
        (int_divides:int->int->bool) (d:int)
        ((int_add:int->int->int) (a:int) (b:int)) /\
        (int_divides:int->int->bool) (d:int) (b:int) /\
        (?(x:int) (y:int).
             (d:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int)
              ((int_add:int->int->int) (a:int) (b:int))
             (x:int))
             ((int_mul:int->int->int) (b:int) (y:int)))
        ==> (int_divides:int->int->bool) (d:int) (a:int) /\
            (int_divides:int->int->bool) (d:int) (b:int) /\
            (?(x:int) (y:int).
                 (d:int) =
                 (int_add:int->int->int)
                 ((int_mul:int->int->int) (a:int) (x:int))
                 ((int_mul:int->int->int) (b:int) (y:int))) [16]
      by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),4;
    (?(d:int).
         (int_divides:int->int->bool) (d:int)
         ((int_add:int->int->int) (a:int) (b:int)) /\
         (int_divides:int->int->bool) (d:int) (b:int) /\
         (?(x:int) (y:int).
              (d:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int)
               ((int_add:int->int->int) (a:int) (b:int))
              (x:int))
              ((int_mul:int->int->int) (b:int) (y:int))))
    ==> (?(d:int).
             (int_divides:int->int->bool) (d:int) (a:int) /\
             (int_divides:int->int->bool) (d:int) (b:int) /\
             (?(x:int) (y:int).
                  (d:int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int) (x:int))
                  ((int_mul:int->int->int) (b:int) (y:int)))) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),4,16;
    !(d:int).
        (int_divides:int->int->bool) (d:int) (a:int) /\
        (int_divides:int->int->bool) (d:int)
        ((int_sub:int->int->int) (b:int) (a:int)) /\
        (?(x:int) (y:int).
             (d:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (a:int) (x:int))
             ((int_mul:int->int->int)
              ((int_sub:int->int->int) (b:int) (a:int))
             (y:int)))
        ==> (int_divides:int->int->bool) (d:int) (a:int) /\
            (int_divides:int->int->bool) (d:int) (b:int) /\
            (?(x:int) (y:int).
                 (d:int) =
                 (int_add:int->int->int)
                 ((int_mul:int->int->int) (a:int) (x:int))
                 ((int_mul:int->int->int) (b:int) (y:int))) [18]
      by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),4;
    (?(d:int).
         (int_divides:int->int->bool) (d:int) (a:int) /\
         (int_divides:int->int->bool) (d:int)
         ((int_sub:int->int->int) (b:int) (a:int)) /\
         (?(x:int) (y:int).
              (d:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) (a:int) (x:int))
              ((int_mul:int->int->int)
               ((int_sub:int->int->int) (b:int) (a:int))
              (y:int))))
    ==> (?(d:int).
             (int_divides:int->int->bool) (d:int) (a:int) /\
             (int_divides:int->int->bool) (d:int) (b:int) /\
             (?(x:int) (y:int).
                  (d:int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int) (x:int))
                  ((int_mul:int->int->int) (b:int) (y:int)))) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),4,18;
    !(d:int).
        (int_divides:int->int->bool) (d:int) (a:int) /\
        (int_divides:int->int->bool) (d:int)
        ((int_add:int->int->int) (b:int) (a:int)) /\
        (?(x:int) (y:int).
             (d:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (a:int) (x:int))
             ((int_mul:int->int->int)
              ((int_add:int->int->int) (b:int) (a:int))
             (y:int)))
        ==> (int_divides:int->int->bool) (d:int) (a:int) /\
            (int_divides:int->int->bool) (d:int) (b:int) /\
            (?(x:int) (y:int).
                 (d:int) =
                 (int_add:int->int->int)
                 ((int_mul:int->int->int) (a:int) (x:int))
                 ((int_mul:int->int->int) (b:int) (y:int))) [20]
      by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),4;
    (?(d:int).
         (int_divides:int->int->bool) (d:int) (a:int) /\
         (int_divides:int->int->bool) (d:int)
         ((int_add:int->int->int) (b:int) (a:int)) /\
         (?(x:int) (y:int).
              (d:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) (a:int) (x:int))
              ((int_mul:int->int->int)
               ((int_add:int->int->int) (b:int) (a:int))
              (y:int))))
    ==> (?(d:int).
             (int_divides:int->int->bool) (d:int) (a:int) /\
             (int_divides:int->int->bool) (d:int) (b:int) /\
             (?(x:int) (y:int).
                  (d:int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int) (x:int))
                  ((int_mul:int->int->int) (b:int) (y:int)))) [21]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),4,20;
    (int_lt:int->int->bool)
    ((int_add:int->int->int)
     ((int_abs:int->int) ((int_sub:int->int->int) (a:int) (b:int)))
    ((int_abs:int->int) (b:int)))
    ((int_add:int->int->int) ((int_abs:int->int) (a:int))
    ((int_abs:int->int) (b:int))) \/
    (int_lt:int->int->bool)
    ((int_add:int->int->int)
     ((int_abs:int->int) ((int_add:int->int->int) (a:int) (b:int)))
    ((int_abs:int->int) (b:int)))
    ((int_add:int->int->int) ((int_abs:int->int) (a:int))
    ((int_abs:int->int) (b:int))) \/
    (int_lt:int->int->bool)
    ((int_add:int->int->int) ((int_abs:int->int) (a:int))
    ((int_abs:int->int) ((int_sub:int->int->int) (b:int) (a:int))))
    ((int_add:int->int->int) ((int_abs:int->int) (a:int))
    ((int_abs:int->int) (b:int))) \/
    (int_lt:int->int->bool)
    ((int_add:int->int->int) ((int_abs:int->int) (a:int))
    ((int_abs:int->int) ((int_add:int->int->int) (b:int) (a:int))))
    ((int_add:int->int->int) ((int_abs:int->int) (a:int))
    ((int_abs:int->int) (b:int)))
    ==> (?(d:int).
             (int_divides:int->int->bool) (d:int) (a:int) /\
             (int_divides:int->int->bool) (d:int) (b:int) /\
             (?(x:int) (y:int).
                  (d:int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int) (x:int))
                  ((int_mul:int->int->int) (b:int) (y:int)))) [22]
      by MIZ3_HOL_BRANCHES [""] 4 (DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN (ANTE_RES_THEN MP_TAC))),4,15,17,19,21;
    ?(d:int).
        (int_divides:int->int->bool) (d:int) (a:int) /\
        (int_divides:int->int->bool) (d:int) (b:int) /\
        (?(x:int) (y:int).
             (d:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (a:int) (x:int))
             ((int_mul:int->int->int) (b:int) (y:int))) [23]
      by MIZ3_HOL_BRANCHES [""] 2 (exec_tactic "let INT_GCD_EXISTS_CASES =\n  INT_ARITH\n    (parse_term\n       \"((a:int) = (int_of_num:num->int)0 \\\\/ (b:int) = (int_of_num:num->int)0) \\\\/\\n(int_lt:int->int->bool)\\n((int_add:int->int->int)\\n ((int_abs:int->int) ((int_sub:int->int->int) (a:int) (b:int)))\\n((int_abs:int->int) (b:int)))\\n((int_add:int->int->int) ((int_abs:int->int) (a:int))\\n((int_abs:int->int) (b:int))) \\\\/\\n(int_lt:int->int->bool)\\n((int_add:int->int->int)\\n ((int_abs:int->int) ((int_add:int->int->int) (a:int) (b:int)))\\n((int_abs:int->int) (b:int)))\\n((int_add:int->int->int) ((int_abs:int->int) (a:int))\\n((int_abs:int->int) (b:int))) \\\\/\\n(int_lt:int->int->bool)\\n((int_add:int->int->int) ((int_abs:int->int) (a:int))\\n((int_abs:int->int) ((int_sub:int->int->int) (b:int) (a:int))))\\n((int_add:int->int->int) ((int_abs:int->int) (a:int))\\n((int_abs:int->int) (b:int))) \\\\/\\n(int_lt:int->int->bool)\\n((int_add:int->int->int) ((int_abs:int->int) (a:int))\\n((int_abs:int->int) ((int_add:int->int->int) (b:int) (a:int))))\\n((int_add:int->int->int) ((int_abs:int->int) (a:int))\\n((int_abs:int->int) (b:int)))\") in\nDISJ_CASES_THEN MP_TAC INT_GCD_EXISTS_CASES"),4,13,22;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),4,23;
  (!(a:int) (b:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0)
       ((int_add:int->int->int) ((int_abs:int->int) (a:int))
       ((int_abs:int->int) (b:int)))) /\
  (!(a:int) (b:int).
       (!(x':int) (y':int).
            (int_lt:int->int->bool)
            ((int_add:int->int->int) ((int_abs:int->int) (x':int))
            ((int_abs:int->int) (y':int)))
            ((int_add:int->int->int) ((int_abs:int->int) (a:int))
            ((int_abs:int->int) (b:int)))
            ==> (?(d:int).
                     (int_divides:int->int->bool) (d:int) (x':int) /\
                     (int_divides:int->int->bool) (d:int) (y':int) /\
                     (?(x:int) (y:int).
                          (d:int) =
                          (int_add:int->int->int)
                          ((int_mul:int->int->int) (x':int) (x:int))
                          ((int_mul:int->int->int) (y':int) (y:int)))))
       ==> (?(d:int).
                (int_divides:int->int->bool) (d:int) (a:int) /\
                (int_divides:int->int->bool) (d:int) (b:int) /\
                (?(x:int) (y:int).
                     (d:int) =
                     (int_add:int->int->int)
                     ((int_mul:int->int->int) (a:int) (x:int))
                     ((int_mul:int->int->int) (b:int) (y:int))))) [24]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,3;
  (!(a:int) (b:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0)
       ((\(x:int) (y:int).
             (int_add:int->int->int) ((int_abs:int->int) (x:int))
             ((int_abs:int->int) (y:int)))
        (a:int)
       (b:int))) /\
  (!(a:int) (b:int).
       (!(x':int) (y':int).
            (int_lt:int->int->bool)
            ((\(x:int) (y:int).
                  (int_add:int->int->int) ((int_abs:int->int) (x:int))
                  ((int_abs:int->int) (y:int)))
             (x':int)
            (y':int))
            ((\(x:int) (y:int).
                  (int_add:int->int->int) ((int_abs:int->int) (x:int))
                  ((int_abs:int->int) (y:int)))
             (a:int)
            (b:int))
            ==> (?(d:int).
                     (int_divides:int->int->bool) (d:int) (x':int) /\
                     (int_divides:int->int->bool) (d:int) (y':int) /\
                     (?(x:int) (y:int).
                          (d:int) =
                          (int_add:int->int->int)
                          ((int_mul:int->int->int) (x':int) (x:int))
                          ((int_mul:int->int->int) (y':int) (y:int)))))
       ==> (?(d:int).
                (int_divides:int->int->bool) (d:int) (a:int) /\
                (int_divides:int->int->bool) (d:int) (b:int) /\
                (?(x:int) (y:int).
                     (d:int) =
                     (int_add:int->int->int)
                     ((int_mul:int->int->int) (a:int) (x:int))
                     ((int_mul:int->int->int) (b:int) (y:int))))) [25]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),24;
  ?(m:int->int->int).
      (!(a:int) (b:int).
           (int_le:int->int->bool) ((int_of_num:num->int)0)
           ((m:int->int->int) (a:int) (b:int))) /\
      (!(a:int) (b:int).
           (!(x':int) (y':int).
                (int_lt:int->int->bool)
                ((m:int->int->int) (x':int) (y':int))
                ((m:int->int->int) (a:int) (b:int))
                ==> (?(d:int).
                         (int_divides:int->int->bool) (d:int) (x':int) /\
                         (int_divides:int->int->bool) (d:int) (y':int) /\
                         (?(x:int) (y:int).
                              (d:int) =
                              (int_add:int->int->int)
                              ((int_mul:int->int->int) (x':int)
                              (x:int))
                              ((int_mul:int->int->int) (y':int)
                              (y:int)))))
           ==> (?(d:int).
                    (int_divides:int->int->bool) (d:int) (a:int) /\
                    (int_divides:int->int->bool) (d:int) (b:int) /\
                    (?(x:int) (y:int).
                         (d:int) =
                         (int_add:int->int->int)
                         ((int_mul:int->int->int) (a:int) (x:int))
                         ((int_mul:int->int->int) (b:int) (y:int))))) [26]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC
  (parse_term
     "\\(x:int) (y:int).\n    (int_add:int->int->int) ((int_abs:int->int) (x:int))\n    ((int_abs:int->int) (y:int))")),25;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC WF_INT_MEASURE_2),26;
|miz}));;

let INT_GCD_EXISTS_POS = Miz3_inline.prove
 (`!a b. ?d. &0 <= d /\ d divides a /\ d divides b /\ ?x y. d = a * x + b * y`,
  ("@binding:int.ml:1960:4:INT_GCD_EXISTS_POS:0", {miz|!(a:int) (b:int).
    ?(d:int).
        (int_le:int->int->bool) ((int_of_num:num->int)0) (d:int) /\
        (int_divides:int->int->bool) (d:int) (a:int) /\
        (int_divides:int->int->bool) (d:int) (b:int) /\
        (?(x:int) (y:int).
             (d:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (a:int) (x:int))
             ((int_mul:int->int->int) (b:int) (y:int))) [1]
proof
  let a b be int;
  !(d:int).
      (int_divides:int->int->bool) (d:int) (a:int) /\
      (int_divides:int->int->bool) (d:int) (b:int) /\
      (?(x:int) (y:int).
           (d:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (a:int) (x:int))
           ((int_mul:int->int->int) (b:int) (y:int)))
      ==> (?(d':int).
               (int_le:int->int->bool) ((int_of_num:num->int)0)
               (d':int) /\
               (int_divides:int->int->bool) (d':int) (a:int) /\
               (int_divides:int->int->bool) (d':int) (b:int) /\
               (?(x:int) (y:int).
                    (d':int) =
                    (int_add:int->int->int)
                    ((int_mul:int->int->int) (a:int) (x:int))
                    ((int_mul:int->int->int) (b:int) (y:int)))) [2]
  proof
    let d be int;
    assume (int_divides:int->int->bool) (d:int) (a:int) /\
           (int_divides:int->int->bool) (d:int) (b:int) /\
           (?(x:int) (y:int).
                (d:int) =
                (int_add:int->int->int)
                ((int_mul:int->int->int) (a:int) (x:int))
                ((int_mul:int->int->int) (b:int) (y:int))) [3];
    (int_le:int->int->bool) ((int_of_num:num->int)0) (d:int)
    ==> (?(d':int).
             (int_le:int->int->bool) ((int_of_num:num->int)0) (d':int) /\
             (int_divides:int->int->bool) (d':int) (a:int) /\
             (int_divides:int->int->bool) (d':int) (b:int) /\
             (?(x:int) (y:int).
                  (d':int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int) (x:int))
                  ((int_mul:int->int->int) (b:int) (y:int)))) [4]
    proof
      assume (int_le:int->int->bool) ((int_of_num:num->int)0) (d:int) [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [INTEGER_RULE (parse_term "(--d) divides x <=> d divides x");
  INT_ARITH
    (parse_term
       "(int_add:int->int->int)\n((int_mul:int->int->int) (a:int) ((int_neg:int->int) (x:int)))\n((int_mul:int->int->int) (b:int) ((int_neg:int->int) (y:int))) =\n(int_neg:int->int)\n((int_add:int->int->int) ((int_mul:int->int->int) (a:int) (x:int))\n((int_mul:int->int->int) (b:int) (y:int)))")]),3,5;
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_neg:int->int) (d:int))
    ==> (?(d':int).
             (int_le:int->int->bool) ((int_of_num:num->int)0) (d':int) /\
             (int_divides:int->int->bool) (d':int) (a:int) /\
             (int_divides:int->int->bool) (d':int) (b:int) /\
             (?(x:int) (y:int).
                  (d':int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int) (x:int))
                  ((int_mul:int->int->int) (b:int) (y:int)))) [6]
    proof
      assume (int_le:int->int->bool) ((int_of_num:num->int)0)
             ((int_neg:int->int) (d:int)) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [INTEGER_RULE (parse_term "(--d) divides x <=> d divides x");
  INT_ARITH
    (parse_term
       "(int_add:int->int->int)\n((int_mul:int->int->int) (a:int) ((int_neg:int->int) (x:int)))\n((int_mul:int->int->int) (b:int) ((int_neg:int->int) (y:int))) =\n(int_neg:int->int)\n((int_add:int->int->int) ((int_mul:int->int->int) (a:int) (x:int))\n((int_mul:int->int->int) (b:int) (y:int)))")]),3,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_TAC (SPEC (parse_term "d:int") INT_LE_NEGTOTAL)),3,4,6;
qed by MIZ3_HOL_BRANCHES [] 1 (X_CHOOSE_TAC (parse_term "d:int")
  (SPECL [parse_term "a:int"; parse_term "b:int"] INT_GCD_EXISTS)),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence define (positive) integer gcd and lcm operations, with a few        *)
(* basic properties of the latter; most analogous gcd ones get automated.    *)
(* ------------------------------------------------------------------------- *)

overload_interface("gcd",`int_gcd:int#int->int`);;
overload_interface("lcm",`int_lcm:int#int->int`);;

let int_gcd = new_specification ["int_gcd"]
 (REWRITE_RULE[EXISTS_UNCURRY; SKOLEM_THM] INT_GCD_EXISTS_POS);;

let int_lcm = new_definition
 `int_lcm(m,n) = if m * n = &0 then &0 else abs(m * n) div gcd(m,n)`;;

let INT_DIVIDES_LABS = Miz3_inline.prove
 (`!d n. abs(d) divides n <=> d divides n`,
  ("@binding:int.ml:1982:4:INT_DIVIDES_LABS:0", {miz|!(d:int) (n:int).
    (int_divides:int->int->bool) ((int_abs:int->int) (d:int)) (n:int) =
    (int_divides:int->int->bool) (d:int) (n:int) [1]
proof
  let d n be int;
  (int_le:int->int->bool) ((int_of_num:num->int)0) (d:int)
  ==> (int_divides:int->int->bool) (d:int) (n:int) =
      (int_divides:int->int->bool) (d:int) (n:int) [2]
  proof
    assume (int_le:int->int->bool) ((int_of_num:num->int)0) (d:int) [3];
  qed by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),3;
  ~(int_le:int->int->bool) ((int_of_num:num->int)0) (d:int)
  ==> (int_divides:int->int->bool) ((int_neg:int->int) (d:int)) (n:int) =
      (int_divides:int->int->bool) (d:int) (n:int) [4]
  proof
    assume ~(int_le:int->int->bool) ((int_of_num:num->int)0) (d:int) [5];
  qed by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),5;
  (int_divides:int->int->bool)
  (if (int_le:int->int->bool) ((int_of_num:num->int)0) (d:int)
   then (d:int)
   else (int_neg:int->int) (d:int))
  (n:int) =
  (int_divides:int->int->bool) (d:int) (n:int) [6]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [INT_ABS]),6;
|miz}));;

let INT_DIVIDES_RABS = Miz3_inline.prove
 (`!d n. d divides (abs n) <=> d divides n`,
  ("@binding:int.ml:1986:4:INT_DIVIDES_RABS:0", {miz|!(d:int) (n:int).
    (int_divides:int->int->bool) (d:int) ((int_abs:int->int) (n:int)) =
    (int_divides:int->int->bool) (d:int) (n:int) [1]
proof
  let d n be int;
  (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
  ==> (int_divides:int->int->bool) (d:int) (n:int) =
      (int_divides:int->int->bool) (d:int) (n:int) [2]
  proof
    assume (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int) [3];
  qed by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),3;
  ~(int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
  ==> (int_divides:int->int->bool) (d:int) ((int_neg:int->int) (n:int)) =
      (int_divides:int->int->bool) (d:int) (n:int) [4]
  proof
    assume ~(int_le:int->int->bool) ((int_of_num:num->int)0) (n:int) [5];
  qed by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),5;
  (int_divides:int->int->bool) (d:int)
  (if (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
   then (n:int)
   else (int_neg:int->int) (n:int)) =
  (int_divides:int->int->bool) (d:int) (n:int) [6]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [INT_ABS]),6;
|miz}));;

let INT_DIVIDES_ABS = Miz3_inline.prove
 (`(!d n. abs(d) divides n <=> d divides n) /\
   (!d n. d divides (abs n) <=> d divides n)`,
  ("@binding:int.ml:1990:4:INT_DIVIDES_ABS:0", {miz|(!(d:int) (n:int).
     (int_divides:int->int->bool) ((int_abs:int->int) (d:int)) (n:int) =
     (int_divides:int->int->bool) (d:int) (n:int)) /\
(!(d:int) (n:int).
     (int_divides:int->int->bool) (d:int) ((int_abs:int->int) (n:int)) =
     (int_divides:int->int->bool) (d:int) (n:int)) [1] by REWRITE_TAC [INT_DIVIDES_LABS; INT_DIVIDES_RABS];
|miz}));;

let INT_LCM_POS = Miz3_inline.prove
 (`!m n. &0 <= lcm(m,n)`,
  ("@binding:int.ml:1995:4:INT_LCM_POS:0", {miz|!(m:int) (n:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_lcm:int#int->int) ((m:int),(n:int))) [1]
proof
  let m n be int;
  (int_mul:int->int->int) (m:int) (n:int) = (int_of_num:num->int)0
  ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)0) [2]
  proof
    assume (int_mul:int->int->int) (m:int) (n:int) =
           (int_of_num:num->int)0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [INT_POS; INT_ABS_POS; INT_LE_DIV; int_gcd]),3;
  ~((int_mul:int->int->int) (m:int) (n:int) = (int_of_num:num->int)0)
  ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
       (int_gcd:int#int->int) ((m:int),(n:int))) [4]
  proof
    assume ~((int_mul:int->int->int) (m:int) (n:int) =
             (int_of_num:num->int)0) [5];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [INT_POS; INT_ABS_POS; INT_LE_DIV; int_gcd]),5;
  (int_le:int->int->bool) ((int_of_num:num->int)0)
  (if (int_mul:int->int->int) (m:int) (n:int) = (int_of_num:num->int)0
   then (int_of_num:num->int)0
   else (int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
        (int_gcd:int#int->int) ((m:int),(n:int))) [6]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_lcm]),6;
|miz}));;

let INT_MUL_GCD_LCM = Miz3_inline.prove
 (`!m n:int. gcd(m,n) * lcm(m,n) = abs(m * n)`,
  ("@binding:int.ml:2000:4:INT_MUL_GCD_LCM:0", {miz|!(m:int) (n:int).
    (int_mul:int->int->int) ((int_gcd:int#int->int) ((m:int),(n:int)))
    ((int_lcm:int#int->int) ((m:int),(n:int))) =
    (int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) [1]
proof
  let m n be int;
  (int_mul:int->int->int) (m:int) (n:int) = (int_of_num:num->int)0
  ==> (int_mul:int->int->int)
      ((int_gcd:int#int->int) ((m:int),(n:int)))
      ((int_of_num:num->int)0) =
      (int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) [2]
  proof
    assume (int_mul:int->int->int) (m:int) (n:int) =
           (int_of_num:num->int)0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_MUL_RZERO; INT_ABS_NUM]),3;
  ~((int_mul:int->int->int) (m:int) (n:int) = (int_of_num:num->int)0)
  ==> (int_mul:int->int->int)
      ((int_gcd:int#int->int) ((m:int),(n:int)))
      ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
       (int_gcd:int#int->int) ((m:int),(n:int))) =
      (int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) [4]
  proof
    assume ~((int_mul:int->int->int) (m:int) (n:int) =
             (int_of_num:num->int)0) [5];
    (int_divides:int->int->bool)
    ((int_gcd:int#int->int) ((m:int),(n:int)))
    (if (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_mul:int->int->int) (m:int) (n:int))
     then (int_mul:int->int->int) (m:int) (n:int)
     else (int_neg:int->int) ((int_mul:int->int->int) (m:int) (n:int))) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [int_gcd;
  INTEGER_RULE
    (parse_term
       "d divides m ==> d divides (m * n:int) /\\ d divides --(m * n)")]),5;
    (int_divides:int->int->bool)
    ((int_gcd:int#int->int) ((m:int),(n:int)))
    ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int))) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_ABS]),5,6;
    (int_mul:int->int->int) ((int_gcd:int#int->int) ((m:int),(n:int)))
    ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
     (int_gcd:int#int->int) ((m:int),(n:int))) =
    (int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_MUL_DIV_EQ]),5,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_MUL_RZERO; INT_ABS_NUM]),5,8;
  (int_mul:int->int->int) ((int_gcd:int#int->int) ((m:int),(n:int)))
  (if (int_mul:int->int->int) (m:int) (n:int) = (int_of_num:num->int)0
   then (int_of_num:num->int)0
   else (int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
        (int_gcd:int#int->int) ((m:int),(n:int))) =
  (int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) [9]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_lcm]),9;
|miz}));;

let INT_MUL_LCM_GCD = Miz3_inline.prove
 (`!m n:int. lcm(m,n) * gcd(m,n) = abs(m * n)`,
  ("@binding:int.ml:2008:4:INT_MUL_LCM_GCD:0", {miz|!(m:int) (n:int).
    (int_mul:int->int->int) ((int_lcm:int#int->int) ((m:int),(n:int)))
    ((int_gcd:int#int->int) ((m:int),(n:int))) =
    (int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) [1] by MESON_TAC [INT_MUL_SYM; INT_MUL_GCD_LCM];
|miz}));;

let INT_DIVIDES_LCM_GCD = Miz3_inline.prove
 (`!m n d:int. d divides lcm(m,n) <=> d * gcd(m,n) divides m * n`,
  ("@binding:int.ml:2012:4:INT_DIVIDES_LCM_GCD:0", {miz|!(m:int) (n:int) (d:int).
    (int_divides:int->int->bool) (d:int)
    ((int_lcm:int#int->int) ((m:int),(n:int))) =
    (int_divides:int->int->bool)
    ((int_mul:int->int->int) (d:int)
    ((int_gcd:int#int->int) ((m:int),(n:int))))
    ((int_mul:int->int->int) (m:int) (n:int)) [1]
proof
  !(d:int) (m:int) (n:int).
      (int_divides:int->int->bool) (d:int)
      ((int_lcm:int#int->int) ((m:int),(n:int))) =
      (int_divides:int->int->bool)
      ((int_mul:int->int->int) (d:int)
      ((int_gcd:int#int->int) ((m:int),(n:int))))
      ((int_mul:int->int->int) (m:int) (n:int)) [2]
  proof
    let d m n be int;
    (int_mul:int->int->int) (m:int) (n:int) = (int_of_num:num->int)0
    ==> (int_divides:int->int->bool) (d:int) ((int_of_num:num->int)0) =
        (int_divides:int->int->bool)
        ((int_mul:int->int->int) (d:int)
        ((int_gcd:int#int->int) ((m:int),(n:int))))
        ((int_mul:int->int->int) (m:int) (n:int)) [3]
    proof
      assume (int_mul:int->int->int) (m:int) (n:int) =
             (int_of_num:num->int)0 [4];
      (int_divides:int->int->bool) (d:int) ((int_of_num:num->int)0) =
      (int_divides:int->int->bool)
      ((int_mul:int->int->int) (d:int)
      ((int_gcd:int#int->int) ((m:int),(n:int))))
      ((int_of_num:num->int)0) [5]
        by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),4;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,5;
    ~((int_mul:int->int->int) (m:int) (n:int) = (int_of_num:num->int)0)
    ==> (int_divides:int->int->bool) (d:int)
        ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
         (int_gcd:int#int->int) ((m:int),(n:int))) =
        (int_divides:int->int->bool)
        ((int_mul:int->int->int) (d:int)
        ((int_gcd:int#int->int) ((m:int),(n:int))))
        ((int_mul:int->int->int) (m:int) (n:int)) [6]
    proof
      assume ~((int_mul:int->int->int) (m:int) (n:int) =
               (int_of_num:num->int)0) [7];
      (int_divides:int->int->bool)
      ((int_gcd:int#int->int) ((m:int),(n:int)))
      ((int_mul:int->int->int) (m:int) (n:int)) [8] by MIZ3_HOL_CONTEXT [""] (MESON_TAC
  [int_gcd;
  INTEGER_RULE (parse_term "d divides m ==> d divides (m * n:int)")]),7;
      (int_divides:int->int->bool)
      ((int_mul:int->int->int)
       ((int_gcd:int#int->int) ((m:int),(n:int)))
      (d:int))
      ((int_mul:int->int->int) (m:int) (n:int)) =
      (int_divides:int->int->bool)
      ((int_mul:int->int->int) (d:int)
      ((int_gcd:int#int->int) ((m:int),(n:int))))
      ((int_mul:int->int->int) (m:int) (n:int)) [9]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [INT_MUL_SYM]),7;
      (int_divides:int->int->bool) (d:int)
      ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
       (int_gcd:int#int->int) ((m:int),(n:int))) =
      (int_divides:int->int->bool)
      ((int_mul:int->int->int)
       ((int_gcd:int#int->int) ((m:int),(n:int)))
      (d:int))
      ((int_mul:int->int->int) (m:int) (n:int))
      ==> (int_divides:int->int->bool) (d:int)
          ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
           (int_gcd:int#int->int) ((m:int),(n:int))) =
          (int_divides:int->int->bool)
          ((int_mul:int->int->int) (d:int)
          ((int_gcd:int#int->int) ((m:int),(n:int))))
          ((int_mul:int->int->int) (m:int) (n:int)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),7,9;
      ((int_divides:int->int->bool)
       ((int_gcd:int#int->int) ((m:int),(n:int)))
       ((int_mul:int->int->int) (m:int) (n:int))
       ==> (int_divides:int->int->bool) (d:int)
           ((int_abs:int->int)
            ((int_mul:int->int->int) (m:int) (n:int)) div
            (int_gcd:int#int->int) ((m:int),(n:int))) =
           (int_divides:int->int->bool)
           ((int_mul:int->int->int)
            ((int_gcd:int#int->int) ((m:int),(n:int)))
           (d:int))
           ((int_mul:int->int->int) (m:int) (n:int)))
      ==> (int_divides:int->int->bool) (d:int)
          ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
           (int_gcd:int#int->int) ((m:int),(n:int))) =
          (int_divides:int->int->bool)
          ((int_mul:int->int->int) (d:int)
          ((int_gcd:int#int->int) ((m:int),(n:int))))
          ((int_mul:int->int->int) (m:int) (n:int)) [11]
        by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),7,8,10;
      ((int_divides:int->int->bool)
       ((int_gcd:int#int->int) ((m:int),(n:int)))
       ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)))
       ==> (int_divides:int->int->bool) (d:int)
           ((int_abs:int->int)
            ((int_mul:int->int->int) (m:int) (n:int)) div
            (int_gcd:int#int->int) ((m:int),(n:int))) =
           (int_divides:int->int->bool)
           ((int_mul:int->int->int)
            ((int_gcd:int#int->int) ((m:int),(n:int)))
           (d:int))
           ((int_abs:int->int)
           ((int_mul:int->int->int) (m:int) (n:int))))
      ==> (int_divides:int->int->bool) (d:int)
          ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
           (int_gcd:int#int->int) ((m:int),(n:int))) =
          (int_divides:int->int->bool)
          ((int_mul:int->int->int) (d:int)
          ((int_gcd:int#int->int) ((m:int),(n:int))))
          ((int_mul:int->int->int) (m:int) (n:int)) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_ABS_ZERO; INT_DIVIDES_ABS]),7,11;
      (int_divides:int->int->bool) (d:int)
      ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
       (int_gcd:int#int->int) ((m:int),(n:int))) =
      (int_divides:int->int->bool)
      ((int_mul:int->int->int) (d:int)
      ((int_gcd:int#int->int) ((m:int),(n:int))))
      ((int_mul:int->int->int) (m:int) (n:int)) [13] by MIZ3_HOL_BRANCHES [""] 1 (W
  ((o)
     ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) INT_DIVIDES_DIVIDES_DIV))
        lhand) snd)),7,12;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),7,13;
    (int_divides:int->int->bool) (d:int)
    (if (int_mul:int->int->int) (m:int) (n:int) =
        (int_of_num:num->int)0
     then (int_of_num:num->int)0
     else (int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
          (int_gcd:int#int->int) ((m:int),(n:int))) =
    (int_divides:int->int->bool)
    ((int_mul:int->int->int) (d:int)
    ((int_gcd:int#int->int) ((m:int),(n:int))))
    ((int_mul:int->int->int) (m:int) (n:int)) [14]
      by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_lcm]),14;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INT_LCM_DIVIDES = Miz3_inline.prove
 (`!m n d:int. lcm(m,n) divides d <=> m divides d /\ n divides d`,
  ("@binding:int.ml:2022:4:INT_LCM_DIVIDES:0", {miz|!(m:int) (n:int) (d:int).
    (int_divides:int->int->bool)
    ((int_lcm:int#int->int) ((m:int),(n:int)))
    (d:int) =
    ((int_divides:int->int->bool) (m:int) (d:int) /\
     (int_divides:int->int->bool) (n:int) (d:int)) [1]
proof
  let m n d be int;
  (int_mul:int->int->int) (m:int) (n:int) = (int_of_num:num->int)0
  ==> (int_divides:int->int->bool) ((int_of_num:num->int)0) (d:int) =
      ((int_divides:int->int->bool) (m:int) (d:int) /\
       (int_divides:int->int->bool) (n:int) (d:int)) [2]
  proof
    assume (int_mul:int->int->int) (m:int) (n:int) =
           (int_of_num:num->int)0 [3];
    (int_divides:int->int->bool) ((int_of_num:num->int)0) (d:int) =
    ((int_divides:int->int->bool) (m:int) (d:int) /\
     (int_divides:int->int->bool) (n:int) (d:int)) [4]
      by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,4;
  ~((int_mul:int->int->int) (m:int) (n:int) = (int_of_num:num->int)0)
  ==> (int_divides:int->int->bool)
      ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
       (int_gcd:int#int->int) ((m:int),(n:int)))
      (d:int) =
      ((int_divides:int->int->bool) (m:int) (d:int) /\
       (int_divides:int->int->bool) (n:int) (d:int)) [5]
  proof
    assume ~((int_mul:int->int->int) (m:int) (n:int) =
             (int_of_num:num->int)0) [6];
    (int_divides:int->int->bool)
    ((int_gcd:int#int->int) ((m:int),(n:int)))
    ((int_mul:int->int->int) (m:int) (n:int)) [7] by MIZ3_HOL_CONTEXT [""] (MESON_TAC
  [int_gcd;
  INTEGER_RULE (parse_term "d divides m ==> d divides (m * n:int)")]),6;
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_gcd:int#int->int) ((m:int),(n:int))) /\
    (int_divides:int->int->bool)
    ((int_gcd:int#int->int) ((m:int),(n:int)))
    (m:int) /\
    (int_divides:int->int->bool)
    ((int_gcd:int#int->int) ((m:int),(n:int)))
    (n:int) /\
    (?(x:int) (y:int).
         (int_gcd:int#int->int) ((m:int),(n:int)) =
         (int_add:int->int->int)
         ((int_mul:int->int->int) (m:int) (x:int))
         ((int_mul:int->int->int) (n:int) (y:int)))
    ==> (int_divides:int->int->bool)
        ((int_mul:int->int->int) (m:int) (n:int))
        ((int_mul:int->int->int)
         ((int_gcd:int#int->int) ((m:int),(n:int)))
        (d:int)) =
        ((int_divides:int->int->bool) (m:int) (d:int) /\
         (int_divides:int->int->bool) (n:int) (d:int)) [8]
      by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),6;
    (int_divides:int->int->bool)
    ((int_mul:int->int->int) (m:int) (n:int))
    ((int_mul:int->int->int) ((int_gcd:int#int->int) ((m:int),(n:int)))
    (d:int)) =
    ((int_divides:int->int->bool) (m:int) (d:int) /\
     (int_divides:int->int->bool) (n:int) (d:int)) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "m:int"; parse_term "n:int"] int_gcd)),6,8;
    (int_divides:int->int->bool)
    ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
     (int_gcd:int#int->int) ((m:int),(n:int)))
    (d:int) =
    (int_divides:int->int->bool)
    ((int_mul:int->int->int) (m:int) (n:int))
    ((int_mul:int->int->int) ((int_gcd:int#int->int) ((m:int),(n:int)))
    (d:int))
    ==> (int_divides:int->int->bool)
        ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
         (int_gcd:int#int->int) ((m:int),(n:int)))
        (d:int) =
        ((int_divides:int->int->bool) (m:int) (d:int) /\
         (int_divides:int->int->bool) (n:int) (d:int)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),6,9;
    ((int_divides:int->int->bool)
     ((int_gcd:int#int->int) ((m:int),(n:int)))
     ((int_mul:int->int->int) (m:int) (n:int))
     ==> (int_divides:int->int->bool)
         ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
          (int_gcd:int#int->int) ((m:int),(n:int)))
         (d:int) =
         (int_divides:int->int->bool)
         ((int_mul:int->int->int) (m:int) (n:int))
         ((int_mul:int->int->int)
          ((int_gcd:int#int->int) ((m:int),(n:int)))
         (d:int)))
    ==> (int_divides:int->int->bool)
        ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
         (int_gcd:int#int->int) ((m:int),(n:int)))
        (d:int) =
        ((int_divides:int->int->bool) (m:int) (d:int) /\
         (int_divides:int->int->bool) (n:int) (d:int)) [11]
      by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),6,7,10;
    ((int_divides:int->int->bool)
     ((int_gcd:int#int->int) ((m:int),(n:int)))
     ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int))) /\
     ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) =
      (int_of_num:num->int)0
      ==> (d:int) = (int_of_num:num->int)0)
     ==> (int_divides:int->int->bool)
         ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
          (int_gcd:int#int->int) ((m:int),(n:int)))
         (d:int) =
         (int_divides:int->int->bool)
         ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)))
         ((int_mul:int->int->int)
          ((int_gcd:int#int->int) ((m:int),(n:int)))
         (d:int)))
    ==> (int_divides:int->int->bool)
        ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
         (int_gcd:int#int->int) ((m:int),(n:int)))
        (d:int) =
        ((int_divides:int->int->bool) (m:int) (d:int) /\
         (int_divides:int->int->bool) (n:int) (d:int)) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_ABS_ZERO; INT_DIVIDES_ABS]),6,11;
    (int_divides:int->int->bool)
    ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
     (int_gcd:int#int->int) ((m:int),(n:int)))
    (d:int) =
    ((int_divides:int->int->bool) (m:int) (d:int) /\
     (int_divides:int->int->bool) (n:int) (d:int)) [13] by MIZ3_HOL_BRANCHES [""] 1 (W
  ((o)
     ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) INT_DIVIDES_DIV_DIVIDES))
        lhand) snd)),6,12;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,13;
  (int_divides:int->int->bool)
  (if (int_mul:int->int->int) (m:int) (n:int) = (int_of_num:num->int)0
   then (int_of_num:num->int)0
   else (int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
        (int_gcd:int#int->int) ((m:int),(n:int)))
  (d:int) =
  ((int_divides:int->int->bool) (m:int) (d:int) /\
   (int_divides:int->int->bool) (n:int) (d:int)) [14]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_lcm]),14;
|miz}));;

let INT_LCM = Miz3_inline.prove
 (`!m n. m divides lcm(m,n) /\
         n divides lcm(m,n) /\
         (!d. m divides d /\ n divides d ==> lcm(m,n) divides d)`,
  ("@binding:int.ml:2033:4:INT_LCM:0", {miz|!(m:int) (n:int).
    (int_divides:int->int->bool) (m:int)
    ((int_lcm:int#int->int) ((m:int),(n:int))) /\
    (int_divides:int->int->bool) (n:int)
    ((int_lcm:int#int->int) ((m:int),(n:int))) /\
    (!(d:int).
         (int_divides:int->int->bool) (m:int) (d:int) /\
         (int_divides:int->int->bool) (n:int) (d:int)
         ==> (int_divides:int->int->bool)
             ((int_lcm:int#int->int) ((m:int),(n:int)))
             (d:int)) [1]
proof
  !(m:int) (n:int).
      (int_divides:int->int->bool)
      ((int_mul:int->int->int) (m:int)
      ((int_gcd:int#int->int) ((m:int),(n:int))))
      ((int_mul:int->int->int) (m:int) (n:int)) /\
      (int_divides:int->int->bool)
      ((int_mul:int->int->int) (n:int)
      ((int_gcd:int#int->int) ((m:int),(n:int))))
      ((int_mul:int->int->int) (m:int) (n:int)) [2]
  proof
    let m n be int;
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_gcd:int#int->int) ((m:int),(n:int))) /\
    (int_divides:int->int->bool) ((int_gcd:int#int->int) ((m:int),(n:int)))
    (m:int) /\
    (int_divides:int->int->bool) ((int_gcd:int#int->int) ((m:int),(n:int)))
    (n:int) /\
    (?(x:int) (y:int).
     (int_gcd:int#int->int) ((m:int),(n:int)) =
     (int_add:int->int->int) ((int_mul:int->int->int) (m:int) (x:int))
     ((int_mul:int->int->int) (n:int) (y:int)))
    ==> (int_divides:int->int->bool)
    ((int_mul:int->int->int) (m:int)
    ((int_gcd:int#int->int) ((m:int),(n:int))))
    ((int_mul:int->int->int) (m:int) (n:int)) /\
    (int_divides:int->int->bool)
    ((int_mul:int->int->int) (n:int)
    ((int_gcd:int#int->int) ((m:int),(n:int))))
    ((int_mul:int->int->int) (m:int) (n:int)) [3] by INTEGER_TAC;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "m:int"; parse_term "n:int"] int_gcd)),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_LCM_DIVIDES; INT_DIVIDES_LCM_GCD]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Add their elimination to INTEGER_TAC (better for gcd at the moment).      *)
(* ------------------------------------------------------------------------- *)

let INTEGER_TAC =
  let GCD_ELIM_TAC =
    let gcd_tm = `gcd:int#int->int` in
    let dest_gcd tm =
      let l,r = dest_comb tm in
      if l = gcd_tm then dest_pair r else failwith "dest_gcd" in
    REPEAT GEN_TAC THEN
    W(fun (asl,w) ->
          let gts = find_terms (can dest_gcd) w in
          let ths = map
           (fun tm -> let a,b = dest_gcd tm in SPECL [a;b] int_gcd) gts in
          MAP_EVERY MP_TAC ths THEN
          MAP_EVERY SPEC_TAC (zip gts (map (genvar o type_of) gts))) in
  let pth = prove
   (`!d a b:int. d divides gcd(a,b) <=> d divides a /\ d divides b`,
    GCD_ELIM_TAC THEN INTEGER_TAC) in
  GEN_REWRITE_TAC TOP_DEPTH_CONV
   [pth; INT_DIVIDES_ABS; INT_DIVIDES_LCM_GCD; INT_LCM_DIVIDES] THEN
  REPEAT(GEN_TAC ORELSE CONJ_TAC) THEN GCD_ELIM_TAC THEN INTEGER_TAC;;

let INTEGER_RULE tm = prove(tm,INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Mapping from nonnegative integers back to natural numbers.                *)
(* ------------------------------------------------------------------------- *)

let num_of_int = new_definition
  `num_of_int x = @n. &n = x`;;

let NUM_OF_INT_OF_NUM = Miz3_inline.prove
 (`!n. num_of_int(&n) = n`,
  ("@binding:int.ml:2074:4:NUM_OF_INT_OF_NUM:0", {miz|!(n:num).
    (num_of_int:int->num) ((int_of_num:num->int)(n:num)) = (n:num) [1] by REWRITE_TAC [num_of_int; INT_OF_NUM_EQ; SELECT_UNIQUE];
|miz}));;

let INT_OF_NUM_OF_INT = Miz3_inline.prove
 (`!x. &0 <= x ==> &(num_of_int x) = x`,
  ("@binding:int.ml:2078:4:INT_OF_NUM_OF_INT:0", {miz|!(x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
    ==> (int_of_num:num->int)((num_of_int:int->num) (x:int)) = (x:int) [1]
proof
  !(n:num).
      (int_of_num:num->int)(@(n':num).
                                (int_of_num:num->int)(n':num) =
                                (int_of_num:num->int)(n:num)) =
      (int_of_num:num->int)(n:num) [2]
  proof
    let n be num;
    ?(n':num). (int_of_num:num->int)(n':num) = (int_of_num:num->int)(n:num) [3]
      by MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC SELECT_CONV),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_FORALL_POS; num_of_int]),2;
|miz}));;

let NUM_OF_INT = Miz3_inline.prove
 (`!x. &0 <= x <=> (&(num_of_int x) = x)`,
  ("@binding:int.ml:2083:4:NUM_OF_INT:0", {miz|!(x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) =
    (int_of_num:num->int)((num_of_int:int->num) (x:int)) =
    (x:int) [1] by MESON_TAC [INT_OF_NUM_OF_INT; INT_POS];
|miz}));;

let NUM_OF_INT_ADD = Miz3_inline.prove
 (`!x y. &0 <= x /\ &0 <= y
         ==> num_of_int(x + y) = num_of_int x + num_of_int y`,
  ("@binding:int.ml:2087:4:NUM_OF_INT_ADD:0", {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int)
    ==> (num_of_int:int->num) ((int_add:int->int->int) (x:int) (y:int)) =
        (num_of_int:int->num) (x:int) + (num_of_int:int->num) (y:int) [1]
proof
  !(x:int).
      (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
      ==> (!(y:int).
               (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int)
               ==> (num_of_int:int->num)
                   ((int_add:int->int->int) (x:int) (y:int)) =
                   (num_of_int:int->num) (x:int) +
                   (num_of_int:int->num) (y:int)) [2]
    by REWRITE_TAC [GSYM INT_FORALL_POS; INT_OF_NUM_ADD; NUM_OF_INT_OF_NUM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM; IMP_CONJ]),2;
|miz}));;

let NUM_OF_INT_MUL = Miz3_inline.prove
 (`!x y. &0 <= x /\ &0 <= y
         ==> num_of_int(x * y) = num_of_int x * num_of_int y`,
  ("@binding:int.ml:2093:4:NUM_OF_INT_MUL:0", {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int)
    ==> (num_of_int:int->num) ((int_mul:int->int->int) (x:int) (y:int)) =
        (num_of_int:int->num) (x:int) * (num_of_int:int->num) (y:int) [1]
proof
  !(x:int).
      (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
      ==> (!(y:int).
               (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int)
               ==> (num_of_int:int->num)
                   ((int_mul:int->int->int) (x:int) (y:int)) =
                   (num_of_int:int->num) (x:int) *
                   (num_of_int:int->num) (y:int)) [2]
    by REWRITE_TAC [GSYM INT_FORALL_POS; INT_OF_NUM_MUL; NUM_OF_INT_OF_NUM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM; IMP_CONJ]),2;
|miz}));;

let NUM_OF_INT_POW = Miz3_inline.prove
 (`!x n. &0 <= x ==> num_of_int(x pow n) = num_of_int x EXP n`,
  ("@binding:int.ml:2099:4:NUM_OF_INT_POW:0", {miz|!(x:int) (n:num).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
    ==> (num_of_int:int->num) ((int_pow:int->num->int) (x:int) (n:num)) =
        (num_of_int:int->num) (x:int) EXP (n:num) [1]
proof
  !(n:num) (x:int).
      (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
      ==> (num_of_int:int->num)
          ((int_pow:int->num->int) (x:int) (n:num)) =
          (num_of_int:int->num) (x:int) EXP (n:num) [2]
    by REWRITE_TAC [GSYM INT_FORALL_POS; INT_OF_NUM_POW; NUM_OF_INT_OF_NUM];
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [SWAP_FORALL_THM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now define similar notions over the natural numbers.                      *)
(* ------------------------------------------------------------------------- *)

overload_interface("divides",`num_divides:num->num->bool`);;
overload_interface ("mod",`num_mod:num->num->num->bool`);;
overload_interface("coprime",`num_coprime:num#num->bool`);;
overload_interface("gcd",`num_gcd:num#num->num`);;
overload_interface("lcm",`num_lcm:num#num->num`);;

let num_divides = new_definition
 `a divides b <=> &a divides &b`;;

let num_mod = new_definition
  `(mod n) x y <=> (mod &n) (&x) (&y)`;;

let num_congruent = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) <=> (&x == &y) (mod &n)`,
  ("@binding:int.ml:2120:4:num_congruent:0", {miz|!(x:num) (y:num) (n:num).
    ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) =
    ((int_of_num:num->int)(x:num) == (int_of_num:num->int)(y:num))
    ((int_mod:int->int->int->bool) ((int_of_num:num->int)(n:num))) [1] by REWRITE_TAC [cong; num_mod];
|miz}));;

let num_coprime = new_definition
 `coprime(a,b) <=> coprime(&a,&b)`;;

let num_gcd = new_definition
 `gcd(a,b) = num_of_int(gcd(&a,&b))`;;

let num_lcm = new_definition
 `lcm(a,b) = num_of_int(lcm(&a,&b))`;;

(* ------------------------------------------------------------------------- *)
(* Map an assertion over N to an integer equivalent.                         *)
(* To make this work nicely, all variables of type num should be quantified. *)
(* ------------------------------------------------------------------------- *)

let NUM_TO_INT_CONV =
  let pth_relativize = Miz3_inline.prove
   (`((!n. P(&n)) <=> (!i. ~(&0 <= i) \/ P i)) /\
     ((?n. P(&n)) <=> (?i. &0 <= i /\ P i))`,
    ("@binding:int.ml:2139:23:__miz3_local_92863:0", {miz|parameter P be int->bool;
(!(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) =
(!(i:int).
     ~(int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) \/
     (P:int->bool) (i:int)) /\
(?(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) =
(?(i:int).
     (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
     (P:int->bool) (i:int)) [1]
proof
  (!(i:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int)
       ==> (P:int->bool) (i:int)) =
  (!(i:int).
       ~(int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) \/
       (P:int->bool) (i:int)) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_EXISTS_POS; INT_FORALL_POS]),2;
|miz})) in
  let relation_conv = (GEN_REWRITE_CONV TOP_SWEEP_CONV o map GSYM)
   [INT_OF_NUM_EQ; INT_OF_NUM_LE; INT_OF_NUM_LT; INT_OF_NUM_GE; INT_OF_NUM_GT;
    INT_OF_NUM_SUC; INT_OF_NUM_ADD; INT_OF_NUM_MUL; INT_OF_NUM_POW]
  and quantifier_conv = GEN_REWRITE_CONV DEPTH_CONV [pth_relativize] in
  NUM_SIMPLIFY_CONV THENC relation_conv THENC quantifier_conv;;

(* ------------------------------------------------------------------------- *)
(* Linear decision procedure for the naturals at last!                       *)
(* ------------------------------------------------------------------------- *)

let ARITH_RULE =
  let init_conv =
    NUM_SIMPLIFY_CONV THENC
    GEN_REWRITE_CONV DEPTH_CONV [ADD1] THENC
    PROP_ATOM_CONV (BINOP_CONV NUM_NORMALIZE_CONV) THENC
    PRENEX_CONV THENC
    (GEN_REWRITE_CONV TOP_SWEEP_CONV o map GSYM)
      [INT_OF_NUM_EQ; INT_OF_NUM_LE; INT_OF_NUM_LT; INT_OF_NUM_GE;
       INT_OF_NUM_GT; INT_OF_NUM_ADD; SPEC `NUMERAL k` INT_OF_NUM_MUL;
       INT_OF_NUM_MAX; INT_OF_NUM_MIN]
  and is_numimage t =
    match t with
      Comb(Const("int_of_num",_),n) when not(is_numeral n) -> true
    | _ -> false in
  fun tm ->
    try
      let th1 = init_conv tm in
      let tm1 = rand(concl th1) in
      let avs,bod = strip_forall tm1 in
      let nim = setify(find_terms is_numimage bod) in
      let gvs = map (genvar o type_of) nim in
      let pths = map (fun v -> SPEC (rand v) INT_POS) nim in
      let ibod = itlist (curry mk_imp o concl) pths bod in
      let gbod = subst (zip gvs nim) ibod in
      let th2 = INST (zip nim gvs) (INT_ARITH gbod) in
      let th3 = GENL avs (rev_itlist (C MP) pths th2) in
      EQ_MP (SYM th1) th3
    with Failure msg ->
      failwith ("ARITH_RULE `" ^ (string_of_term tm) ^ "`: " ^ msg);;

let ARITH_TAC = CONV_TAC(EQT_INTRO o ARITH_RULE);;

let ASM_ARITH_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (not o is_forall o concl))) THEN
  ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* Enhanced integer procedures eliminating div and rem (replacing first one) *)
(* ------------------------------------------------------------------------- *)

let INT_ARITH =
  let atom_CONV =
    let pth = Miz3_inline.prove
      (`(~(x:int <= y) <=> y + &1 <= x) /\
        (~(x < y) <=> y <= x) /\
        (~(x = y) <=> x + &1 <= y \/ y + &1 <= x) /\
        (x < y <=> x + &1 <= y)`,
       ("@binding:int.ml:2195:14:__miz3_local_95237:0", {miz|parameter x y be int;
~(int_le:int->int->bool) (x:int) (y:int) =
(int_le:int->int->bool)
((int_add:int->int->int) (y:int) ((int_of_num:num->int)1))
(x:int) /\
~(int_lt:int->int->bool) (x:int) (y:int) =
(int_le:int->int->bool) (y:int) (x:int) /\
~((x:int) = (y:int)) =
((int_le:int->int->bool)
 ((int_add:int->int->int) (x:int) ((int_of_num:num->int)1))
 (y:int) \/
 (int_le:int->int->bool)
 ((int_add:int->int->int) (y:int) ((int_of_num:num->int)1))
 (x:int)) /\
(int_lt:int->int->bool) (x:int) (y:int) =
(int_le:int->int->bool)
((int_add:int->int->int) (x:int) ((int_of_num:num->int)1))
(y:int) [1] by REWRITE_TAC [INT_NOT_LE; INT_NOT_LT; INT_NOT_EQ; INT_LT_DISCRETE];
|miz})) in
    GEN_REWRITE_CONV I [pth]
  and bub_CONV = GEN_REWRITE_CONV TOP_SWEEP_CONV
   [int_eq; int_le; int_lt; int_ge; int_gt;
    int_of_num_th; int_neg_th; int_add_th; int_mul_th;
    int_sub_th; int_pow_th; int_abs_th; int_max_th; int_min_th] in
  let base_CONV = TRY_CONV atom_CONV THENC bub_CONV in
  let NNF_NORM_CONV = GEN_NNF_CONV false
   (base_CONV,fun t -> base_CONV t,base_CONV(mk_neg t)) in
  let INT_POS_RULE =
    let x_tm = `x:int` and y_tm = `y:int` and n_tm = `n:num` in
    let pth_pos = SPEC n_tm INT_POS
    and pth_add = SPECL [x_tm;y_tm] INT_LE_ADD
    and pth_mul = SPECL [x_tm;y_tm] INT_LE_MUL
    and pth_pow = SPECL [x_tm;n_tm] INT_POW_LE in
    let rec rule tm =
      match tm with
        Comb(Const("int_of_num",_),rtm) -> INST[rtm,n_tm] pth_pos
      | Comb(Comb(Const("int_add",_),ltm),rtm) ->
            let lth = rule ltm and rth = rule rtm in
            MP (INST [ltm,x_tm; rtm,y_tm] pth_add) (CONJ lth rth)
      | Comb(Comb(Const("int_mul",_),ltm),rtm) ->
            let lth = rule ltm and rth = rule rtm in
            MP (INST [ltm,x_tm; rtm,y_tm] pth_mul) (CONJ lth rth)
      | Comb(Comb(Const("int_pow",_),ltm),rtm) ->
            let lth = rule ltm in
            MP (INST [ltm,x_tm; rtm,n_tm] pth_pow) lth
      | _ -> failwith "INT_POS_RULE" in
    rule in
  let INT_DIVREM_ELIM_CONV =
    let tac =
      REWRITE_TAC[GSYM INT_LT_DISCRETE] THEN
      ASM_CASES_TAC `n:int = &0` THEN ASM_REWRITE_TAC[] THENL
       [ASM_REWRITE_TAC[INT_ABS_NUM; INT_LET_ANTISYM] THEN
        REWRITE_TAC[UNWIND_THM2; GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM] THEN
        REWRITE_TAC[INT_DIV_0; INT_REM_0];
        EQ_TAC THEN STRIP_TAC THENL
         [MAP_EVERY EXISTS_TAC [`m div n`; `m rem n`] THEN
          ASM_SIMP_TAC[INT_DIVISION; INT_LE_DIV];
          ASM_METIS_TAC[INT_DIVMOD_UNIQ]]] in
    let DIVREM_ELIM_THM = prove
     (`P (m div n) (m rem n) <=>
       ?q r. (n = &0 /\ q = &0 /\ r = m \/
              m = q * n + r /\
              &0 <= r /\ r + &1 <= abs n) /\
             P q r`,
      tac)
    and DIVREM_ELIM_THM' = prove
     (`P (m div n) (m rem n) <=>
       ?q r. (n = &0 /\ q = &0 /\ r = m \/
              m = q * n + r /\
              (&0 <= m /\ &0 <= n ==> &0 <= q) /\
              &0 <= r /\ r + &1 <= abs n) /\
             P q r`,
      tac) in
    let DIVREM_ELIM_THM_POS = prove
     (`&0 <= m /\ &0 <= n
       ==> (P (m div n) (m rem n) <=>
            ?q r. (n = &0 /\ q = &0 /\ r = m \/
                   m = q * n + r /\
                   &0 <= q /\
                   &0 <= r /\ r + &1 <= n) /\
                  P q r)`,
      SIMP_TAC[DIVREM_ELIM_THM'; INT_ABS])
    and BETA2_CONV = RATOR_CONV BETA_CONV THENC BETA_CONV
    and div_tm = `(div):int->int->int`
    and rem_tm = `(rem):int->int->int`
    and p_tm = `P:int->int->bool`
    and m_tm = `m:int`
    and n_tm = `n:int` in
    let is_divrem =
      let is_div = is_binop div_tm and is_rem = is_binop rem_tm in
      fun tm -> is_div tm || is_rem tm in
    let rec conv tm =
      try let t = hd(sort free_in
           (find_terms (fun t -> is_divrem t && free_in t tm) tm)) in
          let x = lhand t and y = rand t in
          let dtm = mk_comb(mk_comb(div_tm,x),y)
          and rtm = mk_comb(mk_comb(rem_tm,x),y) in
          let vd = genvar(type_of dtm)
          and vr = genvar(type_of rtm) in
          let p = list_mk_abs([vd;vr],subst[vd,dtm; vr,rtm] tm) in
          let th0 = INST [p,p_tm; x,m_tm; y,n_tm] DIVREM_ELIM_THM_POS in
          let th1 =
            try let ltm,rtm = dest_conj(lhand(concl th0)) in
                MP th0
                 (CONJ (INT_POS_RULE(rand ltm)) (INT_POS_RULE(rand rtm)))
            with Failure _ -> INST [p,p_tm; x,m_tm; y,n_tm] DIVREM_ELIM_THM in
          let th2 = CONV_RULE(COMB2_CONV(RAND_CONV BETA2_CONV)
               (funpow 2 BINDER_CONV(RAND_CONV BETA2_CONV))) th1 in
          let th3 = CONV_RULE(RAND_CONV
                     (funpow 2 BINDER_CONV INT_REDUCE_CONV)) th2 in
           CONV_RULE(RAND_CONV(BINDER_CONV(BINDER_CONV(RAND_CONV conv)))) th3
      with Failure _ -> REFL tm in
    let rec topconv tm =
      if is_forall tm || is_exists tm then BINDER_CONV topconv tm
      else conv tm in
    topconv in
  let init_CONV =
    TOP_DEPTH_CONV BETA_CONV THENC
    PRESIMP_CONV THENC
    GEN_REWRITE_CONV DEPTH_CONV [INT_GT; INT_GE] THENC
    NNF_CONV THENC DEPTH_BINOP_CONV `(\/)` CONDS_ELIM_CONV THENC
    INT_REDUCE_CONV THENC INT_DIVREM_ELIM_CONV THENC
    NNF_NORM_CONV in
  let p_tm = `p:bool`
  and not_tm = `(~)` in
  let pth = TAUT(mk_eq(mk_neg(mk_neg p_tm),p_tm)) in
  fun tm ->
    try
      let th0 = INST [tm,p_tm] pth
      and th1 = init_CONV (mk_neg tm) in
      let th2 = REAL_ARITH(mk_neg(rand(concl th1))) in
      EQ_MP th0 (EQ_MP (AP_TERM not_tm (SYM th1)) th2)
    with Failure m ->
      failwith ("INT_ARITH `" ^ (string_of_term tm) ^ "`: " ^ m);;

let INT_ARITH_TAC = CONV_TAC(EQT_INTRO o INT_ARITH);;

let ASM_INT_ARITH_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (not o is_forall o concl))) THEN
  INT_ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* A few miscellaneous natural number lemmas.                                *)
(* ------------------------------------------------------------------------- *)

let BINARY_INDUCT = Miz3_inline.prove
 (`!P. P 0 /\ (!n. P n ==> P(2 * n) /\ P(2 * n + 1)) ==> !n. P n`,
  ("@binding:int.ml:2327:4:BINARY_INDUCT:0", {miz|!(P:num->bool).
    (P:num->bool) 0 /\
    (!(n:num).
         (P:num->bool) (n:num)
         ==> (P:num->bool) (2 * (n:num)) /\
             (P:num->bool) (2 * (n:num) + 1))
    ==> (!(n:num). (P:num->bool) (n:num)) [1]
proof
  let P be num->bool;
  (!(n:num).
       (P:num->bool) (n:num)
       ==> (P:num->bool) (2 * (n:num)) /\
           (P:num->bool) (2 * (n:num) + 1))
  ==> (P:num->bool) 0
  ==> (!(n:num). (P:num->bool) (n:num)) [2]
  proof
    assume !(n:num).
               (P:num->bool) (n:num)
               ==> (P:num->bool) (2 * (n:num)) /\
                   (P:num->bool) (2 * (n:num) + 1) [3];
    assume (P:num->bool) 0 [4];
    !(n:num).
        (!(m:num). (m:num) < (n:num) ==> (P:num->bool) (m:num))
        ==> (P:num->bool) (n:num) [5]
    proof
      let n be num;
      (n:num) = 0
      ==> (!(m:num). (m:num) < (n:num) ==> (P:num->bool) (m:num))
      ==> (P:num->bool) (n:num) [6]
      proof
        assume (n:num) = 0 [7];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),4,3,7;
      (n:num) = 2 * (n:num) DIV 2
      ==> (n:num) DIV 2 < (n:num)
      ==> (!(m:num). (m:num) < (n:num) ==> (P:num->bool) (m:num))
      ==> (P:num->bool) (n:num) [8]
      proof
        assume (n:num) = 2 * (n:num) DIV 2 [9];
        assume (n:num) DIV 2 < (n:num) [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),4,3,10,9;
      (n:num) = 2 * (n:num) DIV 2 + 1
      ==> (n:num) DIV 2 < (n:num)
      ==> (!(m:num). (m:num) < (n:num) ==> (P:num->bool) (m:num))
      ==> (P:num->bool) (n:num) [11]
      proof
        assume (n:num) = 2 * (n:num) DIV 2 + 1 [12];
        assume (n:num) DIV 2 < (n:num) [13];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),4,3,13,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 3 (STRIP_ASSUME_TAC
  (ARITH_RULE
     (parse_term
        "n = 0 \\/ n DIV 2 < n /\\ (n = 2 * n DIV 2 \\/ n = 2 * n DIV 2 + 1)"))),4,3,6,8,11;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC num_WF),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let NUM_CASES_BINARY = Miz3_inline.prove
 (`!P. (!n. P n) <=> (!n. P(2 * n)) /\ (!n. P(2 * n + 1))`,
  ("@binding:int.ml:2334:4:NUM_CASES_BINARY:0", {miz|!(P:num->bool).
    (!(n:num). (P:num->bool) (n:num)) =
    ((!(n:num). (P:num->bool) (2 * (n:num))) /\
     (!(n:num). (P:num->bool) (2 * (n:num) + 1))) [1] by MESON_TAC [ARITH_RULE (parse_term "n = 2 * n DIV 2 \\/ n = 2 * n DIV 2 + 1")];
|miz}));;

let num_WF_DOWN = Miz3_inline.prove
 (`!P m:num.
        (!n. m <= n ==> P n) /\
        (!n. n < m /\ (!p. n < p ==> P p) ==> P n)
        ==> (!n. P n)`,
  ("@binding:int.ml:2338:4:num_WF_DOWN:0", {miz|!(P:num->bool) (m:num).
    (!(n:num). (m:num) <= (n:num) ==> (P:num->bool) (n:num)) /\
    (!(n:num).
         (n:num) < (m:num) /\
         (!(p:num). (n:num) < (p:num) ==> (P:num->bool) (p:num))
         ==> (P:num->bool) (n:num))
    ==> (!(n:num). (P:num->bool) (n:num)) [1]
proof
  !(m:num) (P:num->bool).
      (!(n:num). (m:num) <= (n:num) ==> (P:num->bool) (n:num)) /\
      (!(n:num).
           (n:num) < (m:num) /\
           (!(p:num). (n:num) < (p:num) ==> (P:num->bool) (p:num))
           ==> (P:num->bool) (n:num))
      ==> (!(n:num). (P:num->bool) (n:num)) [2]
  proof
    let m be num;
    let P be num->bool;
    (!(n:num).
         (n:num) < (m:num) /\
         (!(p:num). (n:num) < (p:num) ==> (P:num->bool) (p:num))
         ==> (P:num->bool) (n:num))
    ==> (!(n:num). (m:num) <= (n:num) ==> (P:num->bool) (n:num))
    ==> (!(n:num). (P:num->bool) (n:num)) [3]
    proof
      assume !(n:num).
                 (n:num) < (m:num) /\
                 (!(p:num).
                      (n:num) < (p:num) ==> (P:num->bool) (p:num))
                 ==> (P:num->bool) (n:num) [4];
      assume !(n:num). (m:num) <= (n:num) ==> (P:num->bool) (n:num) [5];
      (m:num) = 0 ==> (!(n:num). (P:num->bool) (n:num)) [6]
      proof
        assume (m:num) = 0 [7];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LE_0]),5,4,7;
      ~((m:num) = 0) ==> (!(n:num). (P:num->bool) (n:num)) [8]
      proof
        assume ~((m:num) = 0) [9];
        !(i:num).
            (!(m':num).
                 (m':num) < (i:num)
                 ==> (P:num->bool) ((m:num) - 1 - (m':num)))
            ==> (P:num->bool) ((m:num) - 1 - (i:num)) [10]
        proof
          let i be num;
          (!(m':num).
               (m':num) < (i:num)
               ==> (P:num->bool) ((m:num) - 1 - (m':num)))
          ==> (m:num) - 1 - (i:num) < (m:num) /\
              (!(p:num).
                   (m:num) - 1 - (i:num) < (p:num)
                   ==> (P:num->bool) (p:num)) [11]
          proof
            assume !(m':num).
                       (m':num) < (i:num)
                       ==> (P:num->bool) ((m:num) - 1 - (m':num)) [12];
            (m:num) - 1 - (i:num) < (m:num) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),5,9,12;
            !(p:num).
                (m:num) - 1 - (i:num) < (p:num)
                ==> (P:num->bool) (p:num) [14]
            proof
              let p be num;
              (m:num) <= (p:num)
              ==> (m:num) - 1 - (i:num) < (p:num)
              ==> (P:num->bool) (p:num) [15]
              proof
                assume (m:num) <= (p:num) [16];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC []),5,9,12,16;
              ~((m:num) <= (p:num))
              ==> (m:num) - 1 - (i:num) < (p:num)
              ==> (P:num->bool) (p:num) [17]
              proof
                assume ~((m:num) <= (p:num)) [18];
                assume (m:num) - 1 - (i:num) < (p:num) [19];
                (m:num) - 1 - (p:num) < (i:num) [20]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),5,9,18,19;
                ((m:num) - 1 - (p:num) < (i:num)
                 ==> (P:num->bool) (p:num))
                ==> (P:num->bool) (p:num) [21]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),5,9,18,19,20;
                ((m:num) - 1 - (p:num) < (i:num)
                 ==> (P:num->bool)
                     ((m:num) - 1 - ((m:num) - 1 - (p:num))))
                ==> (P:num->bool) (p:num) [22]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "~(m <= p) ==> m - 1 - (m - 1 - p) = p")]),5,9,18,19,21;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "m - 1 - p")))),5,9,12,18,19,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m:num <= p")),5,9,12,15,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,9,12,13,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (FIRST_X_ASSUM MATCH_MP_TAC) (ASSUME_TAC th))),5,4,9,11;
        !(i:num). (P:num->bool) ((m:num) - 1 - (i:num)) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC num_WF),5,4,9,10;
        (!(i:num). (P:num->bool) ((m:num) - 1 - (i:num)))
        ==> (!(n:num). (P:num->bool) (n:num)) [25]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "~(m <= n) ==> n = m - 1 - (m - 1 - n)")]),5,4,9;
        !(n:num). (P:num->bool) (n:num) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!i. P(m - 1 - i)") MP_TAC),5,4,9,24,25;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),5,4,9,26;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "m = 0")),5,4,6,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INT_REM_REM_POW_MIN = Miz3_inline.prove
 (`!x p m n. x rem (p pow m) rem (p pow n) = x rem (p pow MIN m n)`,
  ("@binding:int.ml:2357:4:INT_REM_REM_POW_MIN:0", {miz|!(x:int) (p:int) (m:num) (n:num).
    (x:int) rem
    (int_pow:int->num->int) (p:int) (m:num) rem
    (int_pow:int->num->int) (p:int) (n:num) =
    (x:int) rem
    (int_pow:int->num->int) (p:int)
    ((MIN:num->num->num) (m:num) (n:num)) [1]
proof
  let x p be int;
  let m n be num;
  (x:int) = (int_of_num:num->int)0
  ==> (x:int) rem
      (int_pow:int->num->int) (p:int) (m:num) rem
      (int_pow:int->num->int) (p:int) (n:num) =
      (x:int) rem
      (int_pow:int->num->int) (p:int)
      ((MIN:num->num->num) (m:num) (n:num)) [2]
  proof
    assume (x:int) = (int_of_num:num->int)0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_REM_ZERO]),3;
  ~((x:int) = (int_of_num:num->int)0)
  ==> (x:int) rem
      (int_pow:int->num->int) (p:int) (m:num) rem
      (int_pow:int->num->int) (p:int) (n:num) =
      (x:int) rem
      (int_pow:int->num->int) (p:int)
      ((MIN:num->num->num) (m:num) (n:num)) [4]
  proof
    assume ~((x:int) = (int_of_num:num->int)0) [5];
    (p:int) = (int_of_num:num->int)0
    ==> (x:int) rem
        (int_pow:int->num->int) (p:int) (m:num) rem
        (int_pow:int->num->int) (p:int) (n:num) =
        (x:int) rem
        (int_pow:int->num->int) (p:int)
        ((MIN:num->num->num) (m:num) (n:num)) [6]
    proof
      assume (p:int) = (int_of_num:num->int)0 [7];
      (n:num) = 0
      ==> (m:num) = 0
      ==> (x:int) rem
          (if (m:num) = 0
           then (int_of_num:num->int)1
           else (int_of_num:num->int)0) rem
          (if (n:num) = 0
           then (int_of_num:num->int)1
           else (int_of_num:num->int)0) =
          (x:int) rem
          (if (m:num) = 0 \/ (n:num) = 0
           then (int_of_num:num->int)1
           else (int_of_num:num->int)0) [8]
      proof
        assume (n:num) = 0 [9];
        assume (m:num) = 0 [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [INT_REM_0; INT_REM_1]),5,7,10,9;
      ~((n:num) = 0)
      ==> (m:num) = 0
      ==> (x:int) rem
          (if (m:num) = 0
           then (int_of_num:num->int)1
           else (int_of_num:num->int)0) rem
          (if (n:num) = 0
           then (int_of_num:num->int)1
           else (int_of_num:num->int)0) =
          (x:int) rem
          (if (m:num) = 0 \/ (n:num) = 0
           then (int_of_num:num->int)1
           else (int_of_num:num->int)0) [11]
      proof
        assume ~((n:num) = 0) [12];
        assume (m:num) = 0 [13];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [INT_REM_0; INT_REM_1]),5,7,13,12;
      (n:num) = 0
      ==> ~((m:num) = 0)
      ==> (x:int) rem
          (if (m:num) = 0
           then (int_of_num:num->int)1
           else (int_of_num:num->int)0) rem
          (if (n:num) = 0
           then (int_of_num:num->int)1
           else (int_of_num:num->int)0) =
          (x:int) rem
          (if (m:num) = 0 \/ (n:num) = 0
           then (int_of_num:num->int)1
           else (int_of_num:num->int)0) [14]
      proof
        assume (n:num) = 0 [15];
        assume ~((m:num) = 0) [16];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [INT_REM_0; INT_REM_1]),5,7,16,15;
      ~((n:num) = 0)
      ==> ~((m:num) = 0)
      ==> (x:int) rem
          (if (m:num) = 0
           then (int_of_num:num->int)1
           else (int_of_num:num->int)0) rem
          (if (n:num) = 0
           then (int_of_num:num->int)1
           else (int_of_num:num->int)0) =
          (x:int) rem
          (if (m:num) = 0 \/ (n:num) = 0
           then (int_of_num:num->int)1
           else (int_of_num:num->int)0) [17]
      proof
        assume ~((n:num) = 0) [18];
        assume ~((m:num) = 0) [19];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [INT_REM_0; INT_REM_1]),5,7,19,18;
      (x:int) rem
      (if (m:num) = 0
       then (int_of_num:num->int)1
       else (int_of_num:num->int)0) rem
      (if (n:num) = 0
       then (int_of_num:num->int)1
       else (int_of_num:num->int)0) =
      (x:int) rem
      (if (m:num) = 0 \/ (n:num) = 0
       then (int_of_num:num->int)1
       else (int_of_num:num->int)0) [20]
        by MIZ3_HOL_BRANCHES [""; ""] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "m = 0"; parse_term "n = 0"]),5,7,8,11,14,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [INT_POW_ZERO; ARITH_RULE (parse_term "MIN a b = 0 <=> a = 0 \\/ b = 0")]),5,7,20;
    ~((p:int) = (int_of_num:num->int)0)
    ==> (x:int) rem
        (int_pow:int->num->int) (p:int) (m:num) rem
        (int_pow:int->num->int) (p:int) (n:num) =
        (x:int) rem
        (int_pow:int->num->int) (p:int)
        ((MIN:num->num->num) (m:num) (n:num)) [21]
    proof
      assume ~((p:int) = (int_of_num:num->int)0) [22];
      (n:num) <= (m:num)
      ==> (x:int) rem
          (int_pow:int->num->int) (p:int) (m:num) rem
          (int_pow:int->num->int) (p:int) (n:num) =
          (x:int) rem (int_pow:int->num->int) (p:int) (n:num) [23]
      proof
        assume (n:num) <= (m:num) [24];
        !(d:num).
            (x:int) rem
            (int_pow:int->num->int) (p:int) ((n:num) + (d:num)) rem
            (int_pow:int->num->int) (p:int) (n:num) =
            (x:int) rem (int_pow:int->num->int) (p:int) (n:num) [25]
        proof
          let d be num;
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [INT_POW_ADD; INT_REM_REM_MUL]),5,22;
        (x:int) rem
        (int_pow:int->num->int) (p:int) (m:num) rem
        (int_pow:int->num->int) (p:int) (n:num) =
        (x:int) rem (int_pow:int->num->int) (p:int) (n:num) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) (CHOOSE_THEN SUBST1_TAC) (GEN_REWRITE_RULE I [LE_EXISTS]))),5,22,24,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,22,24,26;
      ~((n:num) <= (m:num))
      ==> (x:int) rem
          (int_pow:int->num->int) (p:int) (m:num) rem
          (int_pow:int->num->int) (p:int) (n:num) =
          (x:int) rem (int_pow:int->num->int) (p:int) (m:num) [27]
      proof
        assume ~((n:num) <= (m:num)) [28];
        (m:num) < (n:num)
        ==> (x:int) rem
            (int_pow:int->num->int) (p:int) (m:num) rem
            (int_pow:int->num->int) (p:int) (n:num) =
            (x:int) rem (int_pow:int->num->int) (p:int) (m:num) [29]
        proof
          assume (m:num) < (n:num) [30];
          (int_le:int->int->bool) ((int_of_num:num->int)1)
          ((int_abs:int->int) (p:int)) [31]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),5,22,30;
          (int_le:int->int->bool) ((int_of_num:num->int)1)
          ((int_abs:int->int) (p:int)) /\
          (m:num) <= (n:num) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [LT_IMP_LE]),5,22,30,31;
          (int_le:int->int->bool)
          ((int_pow:int->num->int) ((int_abs:int->int) (p:int))
          (m:num))
          ((int_pow:int->num->int) ((int_abs:int->int) (p:int))
          (n:num)) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_POW_MONO),5,22,30,32;
          ~((int_pow:int->num->int) (p:int) (m:num) =
            (int_of_num:num->int)0) /\
          (int_le:int->int->bool)
          ((int_abs:int->int)
          ((int_pow:int->num->int) (p:int) (m:num)))
          ((int_abs:int->int)
          ((int_pow:int->num->int) (p:int) (n:num))) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_POW_EQ_0; INT_ABS_POW]),5,22,30,33;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_REM_REM_LE),5,22,30,34;
        (x:int) rem
        (int_pow:int->num->int) (p:int) (m:num) rem
        (int_pow:int->num->int) (p:int) (n:num) =
        (x:int) rem (int_pow:int->num->int) (p:int) (m:num) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [NOT_LE])),5,22,28,29;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,22,28,35;
      (x:int) rem
      (int_pow:int->num->int) (p:int) (m:num) rem
      (int_pow:int->num->int) (p:int) (n:num) =
      (x:int) rem
      (int_pow:int->num->int) (p:int)
      (if (n:num) <= (m:num) then (n:num) else (m:num)) [36]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),5,22,23,27;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "MIN m n = if n <= m then n else m")]),5,22,36;
    (x:int) rem
    (int_pow:int->num->int) (p:int) (m:num) rem
    (int_pow:int->num->int) (p:int) (n:num) =
    (x:int) rem
    (int_pow:int->num->int) (p:int)
    ((MIN:num->num->num) (m:num) (n:num)) [37]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p:int = &0")),5,6,21;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_REM_ZERO]),5,37;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x:int = &0")),2,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Also a similar divisibility procedure for natural numbers.                *)
(* ------------------------------------------------------------------------- *)

let NUM_GCD = Miz3_inline.prove
 (`!a b. &(gcd(a,b)) = gcd(&a,&b)`,
  ("@binding:int.ml:2379:4:NUM_GCD:0", {miz|!(a:num) (b:num).
    (int_of_num:num->int)((num_gcd:num#num->num) ((a:num),(b:num))) =
    (int_gcd:int#int->int)
    ((int_of_num:num->int)(a:num),(int_of_num:num->int)(b:num)) [1] by REWRITE_TAC [num_gcd; GSYM NUM_OF_INT; int_gcd];
|miz}));;

let NUM_LCM = Miz3_inline.prove
 (`!a b. &(lcm(a,b)) = lcm(&a,&b)`,
  ("@binding:int.ml:2383:4:NUM_LCM:0", {miz|!(a:num) (b:num).
    (int_of_num:num->int)((num_lcm:num#num->num) ((a:num),(b:num))) =
    (int_lcm:int#int->int)
    ((int_of_num:num->int)(a:num),(int_of_num:num->int)(b:num)) [1] by REWRITE_TAC [num_lcm; GSYM NUM_OF_INT; INT_LCM_POS];
|miz}));;

let CONG = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) <=> x MOD n = y MOD n`,
  ("@binding:int.ml:2387:4:CONG:0", {miz|!(x:num) (y:num) (n:num).
    ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) =
    (x:num) MOD (n:num) =
    (y:num) MOD (n:num) [1] by REWRITE_TAC [num_congruent; GSYM INT_REM_EQ; INT_OF_NUM_REM; INT_OF_NUM_EQ];
|miz}));;

let CONG_LMOD = Miz3_inline.prove
 (`!x y n. (x MOD n == y) (mod n) <=> (x == y) (mod n)`,
  ("@binding:int.ml:2391:4:CONG_LMOD:0", {miz|!(x:num) (y:num) (n:num).
    ((x:num) MOD (n:num) == (y:num))
    ((num_mod:num->num->num->bool) (n:num)) =
    ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) [1] by REWRITE_TAC [CONG; MOD_MOD_REFL];
|miz}));;

let CONG_RMOD = Miz3_inline.prove
 (`!x y n. (x == y MOD n) (mod n) <=> (x == y) (mod n)`,
  ("@binding:int.ml:2395:4:CONG_RMOD:0", {miz|!(x:num) (y:num) (n:num).
    ((x:num) == (y:num) MOD (n:num))
    ((num_mod:num->num->num->bool) (n:num)) =
    ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) [1] by REWRITE_TAC [CONG; MOD_MOD_REFL];
|miz}));;

let CONG_DIV2 = Miz3_inline.prove
 (`!a b m n. (a == b) (mod (m * n)) ==> (a DIV m == b DIV m) (mod n)`,
  ("@binding:int.ml:2399:4:CONG_DIV2:0", {miz|!(a:num) (b:num) (m:num) (n:num).
    ((a:num) == (b:num))
    ((num_mod:num->num->num->bool) ((m:num) * (n:num)))
    ==> ((a:num) DIV (m:num) == (b:num) DIV (m:num))
        ((num_mod:num->num->num->bool) (n:num)) [1] by SIMP_TAC [CONG; DIV_MOD];
|miz}));;

let divides = Miz3_inline.prove
 (`a divides b <=> ?x:num. b = a * x`,
  ("@binding:int.ml:2403:4:divides:0", {miz|parameter b a be num;
(num_divides:num->num->bool) (a:num) (b:num) =
(?(x:num). (b:num) = (a:num) * (x:num)) [1]
proof
  !(x:int).
      (int_of_num:num->int)(b:num) =
      (int_mul:int->int->int) ((int_of_num:num->int)(a:num)) (x:int)
      ==> (?(x':num). (b:num) = (a:num) * (x':num)) [2]
  proof
    let x be int;
    assume (int_of_num:num->int)(b:num) =
           (int_mul:int->int->int) ((int_of_num:num->int)(a:num))
           (x:int) [3];
    (int_mul:int->int->int)
    ((int_abs:int->int) ((int_of_num:num->int)(a:num)))
    ((int_abs:int->int) (x:int)) =
    (int_mul:int->int->int)
    ((int_abs:int->int) ((int_of_num:num->int)(a:num)))
    ((int_abs:int->int)
    ((int_of_num:num->int)((num_of_int:int->num)
                          ((int_abs:int->int) (x:int))))) [4]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [INT_OF_NUM_OF_INT; INT_ABS_POS; INT_ABS_ABS]),3;
    (int_abs:int->int) ((int_of_num:num->int)(b:num)) =
    (int_abs:int->int)
    ((int_of_num:num->int)((a:num) *
                           (num_of_int:int->num)
                           ((int_abs:int->int) (x:int)))) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GSYM INT_OF_NUM_MUL; INT_ABS_MUL]),3,4;
    (b:num) =
    (a:num) * (num_of_int:int->num) ((int_abs:int->int) (x:int)) [6] by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [GSYM INT_OF_NUM_EQ;
  INT_ARITH (parse_term "&m:int = &n <=> abs(&m :int) = abs(&n)")]),3,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "num_of_int(abs x)")),3,6;
  (?(x:int).
       (int_of_num:num->int)(b:num) =
       (int_mul:int->int->int) ((int_of_num:num->int)(a:num)) (x:int))
  ==> (?(x:num). (b:num) = (a:num) * (x:num)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "x:int"))),2;
  (?(x:num). (b:num) = (a:num) * (x:num))
  ==> (?(x:int).
           (int_of_num:num->int)(b:num) =
           (int_mul:int->int->int) ((int_of_num:num->int)(a:num))
           (x:int)) [8] by MESON_TAC [INT_OF_NUM_MUL; INT_OF_NUM_EQ];
  (?(x:int).
       (int_of_num:num->int)(b:num) =
       (int_mul:int->int->int) ((int_of_num:num->int)(a:num)) (x:int)) =
  (?(x:num). (b:num) = (a:num) * (x:num)) [9]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),7,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [num_divides; int_divides]),9;
|miz}));;

let DIVIDES_LE = Miz3_inline.prove
 (`!m n. m divides n ==> m <= n \/ n = 0`,
  ("@binding:int.ml:2413:4:DIVIDES_LE:0", {miz|!(m:num) (n:num).
    (num_divides:num->num->bool) (m:num) (n:num)
    ==> (m:num) <= (n:num) \/ (n:num) = 0 [1]
proof
  !(m:num) (n:num).
      ((m:num) = 0 \/ 1 <= (n:num)) \/ (m:num) = 0 \/ (n:num) = 0 [2]
    by ASM_ARITH_TAC;
  !(m:num) (n:num).
      (m:num) <= (m:num) * (n:num) \/ (m:num) * (n:num) = 0 [3] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [LE_MULT_LCANCEL;
  MULT_EQ_0;
  ARITH_RULE (parse_term "m <= m * n <=> m * 1 <= m * n")]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "!m n. m <= m * n \\/ m * n = 0")
  (fun th -> MESON_TAC [divides; th])),3;
|miz}));;

let DIVIDES_LE_STRONG = Miz3_inline.prove
 (`!m n. m divides n ==> 1 <= m /\ m <= n \/ n = 0`,
  ("@binding:int.ml:2421:4:DIVIDES_LE_STRONG:0", {miz|!(m:num) (n:num).
    (num_divides:num->num->bool) (m:num) (n:num)
    ==> 1 <= (m:num) /\ (m:num) <= (n:num) \/ (n:num) = 0 [1]
proof
  let m n be num;
  (m:num) = 0
  ==> (num_divides:num->num->bool) (m:num) (n:num)
  ==> 1 <= (m:num) /\ (m:num) <= (n:num) \/ (n:num) = 0 [2]
  proof
    assume (m:num) = 0 [3];
    (?(x:num). (n:num) = 0 * (x:num)) ==> 1 <= 0 \/ (n:num) = 0 [4]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [MULT_CLAUSES]),3;
    (num_divides:num->num->bool) 0 (n:num) ==> 1 <= 0 \/ (n:num) = 0 [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [divides]),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [DIVIDES_LE; LE_1; LE_0]),3,5;
  ~((m:num) = 0)
  ==> (num_divides:num->num->bool) (m:num) (n:num)
  ==> 1 <= (m:num) /\ (m:num) <= (n:num) \/ (n:num) = 0 [6]
  proof
    assume ~((m:num) = 0) [7];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [DIVIDES_LE; LE_1; LE_0]),7;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m = 0")),2,6;
|miz}));;

let DIVIDES_LE_IMP = Miz3_inline.prove
 (`!m n. m divides n /\ (n = 0 ==> m = 0) ==> m <= n`,
  ("@binding:int.ml:2427:4:DIVIDES_LE_IMP:0", {miz|!(m:num) (n:num).
    (num_divides:num->num->bool) (m:num) (n:num) /\
    ((n:num) = 0 ==> (m:num) = 0)
    ==> (m:num) <= (n:num) [1] by MESON_TAC [DIVIDES_LE; LE_REFL];
|miz}));;

let PROPERLY_DIVIDES_LE_IMP = Miz3_inline.prove
 (`!m n. m divides n /\ ~(n = 0) /\ ~(m = n) ==> 2 * m <= n`,
  ("@binding:int.ml:2431:4:PROPERLY_DIVIDES_LE_IMP:0", {miz|!(m:num) (n:num).
    (num_divides:num->num->bool) (m:num) (n:num) /\
    ~((n:num) = 0) /\
    ~((m:num) = (n:num))
    ==> 2 * (m:num) <= (n:num) [1]
proof
  let m n be num;
  !(x:num).
      (n:num) = (m:num) * (x:num)
      ==> ~((m:num) = 0 \/ (x:num) = 0)
      ==> ~((m:num) = 0) /\ ~((x:num) = 1)
      ==> 2 <= (x:num) [2] by ARITH_TAC;
  !(x:num).
      (n:num) = (m:num) * (x:num)
      ==> ~((m:num) * (x:num) = 0)
      ==> ~((m:num) = 0) /\ ~((x:num) = 1)
      ==> (m:num) * 2 <= (m:num) * (x:num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LE_MULT_LCANCEL; MULT_EQ_0]),2;
  !(x:num).
      (n:num) = (m:num) * (x:num)
      ==> ~((m:num) * (x:num) = 0)
      ==> ~((m:num) = (m:num) * (x:num))
      ==> (m:num) * 2 <= (m:num) * (x:num) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NUM_RING (parse_term "~(m = m * d) <=> ~(m = 0) /\\ ~(d = 1)")]),3;
  (num_divides:num->num->bool) (m:num) (n:num) /\
  ~((n:num) = 0) /\
  ~((m:num) = (n:num))
  ==> (m:num) * 2 <= (n:num) [5]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [IMP_CONJ; divides; LEFT_IMP_EXISTS_THM]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [MULT_SYM]),5;
|miz}));;

let DIVIDES_ANTISYM = Miz3_inline.prove
 (`!m n. m divides n /\ n divides m <=> m = n`,
  ("@binding:int.ml:2438:4:DIVIDES_ANTISYM:0", {miz|!(m:num) (n:num).
    ((num_divides:num->num->bool) (m:num) (n:num) /\
     (num_divides:num->num->bool) (n:num) (m:num)) =
    (m:num) =
    (n:num) [1]
proof
  let m n be num;
  1 <= (n:num) /\ (n:num) <= (m:num) \/ (m:num) = 0
  ==> 1 <= (m:num) /\ (m:num) <= (n:num) \/ (n:num) = 0
  ==> (m:num) = (n:num) [2] by ARITH_TAC;
  (num_divides:num->num->bool) (m:num) (n:num) /\
  (num_divides:num->num->bool) (n:num) (m:num)
  ==> (m:num) = (n:num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE_STRONG)))),2;
  (m:num) = (n:num)
  ==> (?(x:num). (n:num) = (m:num) * (x:num)) /\
      (?(x:num). (m:num) = (n:num) * (x:num)) [4]
    by MESON_TAC [MULT_CLAUSES];
  (m:num) = (n:num)
  ==> (num_divides:num->num->bool) (m:num) (n:num) /\
      (num_divides:num->num->bool) (n:num) (m:num) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,5;
|miz}));;

let DIVIDES_ONE = Miz3_inline.prove
 (`!n. n divides 1 <=> n = 1`,
  ("@binding:int.ml:2445:4:DIVIDES_ONE:0", {miz|!(n:num). (num_divides:num->num->bool) (n:num) 1 = (n:num) = 1 [1]
proof
  !(n:num). (?(x:num). 1 = (n:num) * (x:num)) = (n:num) = 1 [2]
    by MESON_TAC [MULT_EQ_1; MULT_CLAUSES];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides]),2;
|miz}));;

let DIV_ADD = Miz3_inline.prove
 (`!d a b. d divides a \/ d divides b
           ==> (a + b) DIV d = a DIV d + b DIV d`,
  ("@binding:int.ml:2449:4:DIV_ADD:0", {miz|!(d:num) (a:num) (b:num).
    (num_divides:num->num->bool) (d:num) (a:num) \/
    (num_divides:num->num->bool) (d:num) (b:num)
    ==> ((a:num) + (b:num)) DIV (d:num) =
        (a:num) DIV (d:num) + (b:num) DIV (d:num) [1]
proof
  !(a:num) (b:num) (d:num).
      (num_divides:num->num->bool) (d:num) (a:num) \/
      (num_divides:num->num->bool) (d:num) (b:num)
      ==> ((a:num) + (b:num)) DIV (d:num) =
          (a:num) DIV (d:num) + (b:num) DIV (d:num) [2]
  proof
    let a b d be num;
    (d:num) = 0
    ==> (num_divides:num->num->bool) (d:num) (a:num) \/
        (num_divides:num->num->bool) (d:num) (b:num)
    ==> ((a:num) + (b:num)) DIV (d:num) =
        (a:num) DIV (d:num) + (b:num) DIV (d:num) [3]
    proof
      assume (d:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [DIV_ZERO; ADD_CLAUSES]),4;
    ~((d:num) = 0)
    ==> (num_divides:num->num->bool) (d:num) (a:num) \/
        (num_divides:num->num->bool) (d:num) (b:num)
    ==> ((a:num) + (b:num)) DIV (d:num) =
        (a:num) DIV (d:num) + (b:num) DIV (d:num) [5]
    proof
      assume ~((d:num) = 0) [6];
      !(x:num).
          (a:num) = (d:num) * (x:num)
          ==> ((a:num) + (b:num)) DIV (d:num) =
              (a:num) DIV (d:num) + (b:num) DIV (d:num) [7]
      proof
        let x be num;
        assume (a:num) = (d:num) * (x:num) [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [DIV_MULT_ADD; DIV_MULT]),6,8;
      !(x:num).
          (b:num) = (d:num) * (x:num)
          ==> ((a:num) + (b:num)) DIV (d:num) =
              (a:num) DIV (d:num) + (b:num) DIV (d:num) [9]
      proof
        let x be num;
        assume (b:num) = (d:num) * (x:num) [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [DIV_MULT_ADD; DIV_MULT]),6,10;
      (?(x:num). (a:num) = (d:num) * (x:num)) \/
      (?(x:num). (b:num) = (d:num) * (x:num))
      ==> ((a:num) + (b:num)) DIV (d:num) =
          (a:num) DIV (d:num) + (b:num) DIV (d:num) [11]
        by MIZ3_HOL_BRANCHES [""] 2 (STRIP_TAC),6,7,9;
      (num_divides:num->num->bool) (d:num) (a:num) \/
      (num_divides:num->num->bool) (d:num) (b:num)
      ==> ((a:num) + (b:num)) DIV (d:num) =
          (a:num) DIV (d:num) + (b:num) DIV (d:num) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [divides]),6,11;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [DIV_ZERO; ADD_CLAUSES]),6,12;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "d = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let DIVIDES_MOD = Miz3_inline.prove
 (`!m n. m divides n <=> n MOD m = 0`,
  ("@binding:int.ml:2457:4:DIVIDES_MOD:0", {miz|!(m:num) (n:num).
    (num_divides:num->num->bool) (m:num) (n:num) =
    (n:num) MOD (m:num) =
    0 [1]
proof
  !(m:num) (n:num).
      (?(x:num). (n:num) = (m:num) * (x:num)) =
      (?(q:num). (n:num) = (q:num) * (m:num)) [2]
    by MESON_TAC [MULT_SYM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides; MOD_EQ_0]),2;
|miz}));;

let DIVIDES_DIV_MULT = Miz3_inline.prove
 (`!m n. m divides n <=> ((n DIV m) * m = n)`,
  ("@binding:int.ml:2461:4:DIVIDES_DIV_MULT:0", {miz|!(m:num) (n:num).
    (num_divides:num->num->bool) (m:num) (n:num) =
    (n:num) DIV (m:num) * (m:num) =
    (n:num) [1] by REWRITE_TAC
  [GSYM INT_OF_NUM_EQ;
  GSYM INT_OF_NUM_MUL;
  GSYM INT_OF_NUM_DIV;
  INT_MUL_DIV_EQ;
  GSYM num_divides];
|miz}));;

let DIV_BY_DIV = Miz3_inline.prove
 (`!m n. ~(n = 0) /\ m divides n ==> n DIV (n DIV m) = m`,
  ("@binding:int.ml:2466:4:DIV_BY_DIV:0", {miz|!(m:num) (n:num).
    ~((n:num) = 0) /\ (num_divides:num->num->bool) (m:num) (n:num)
    ==> (n:num) DIV ((n:num) DIV (m:num)) = (m:num) [1] by REWRITE_TAC
  [GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_DIV; num_divides; INT_DIV_BY_DIV];
|miz}));;

let DIVIDES_DIV_DIVIDES = Miz3_inline.prove
 (`!n d e. d divides n /\ (n = 0 ==> e = 0)
           ==> (n DIV d divides e <=> n divides d * e)`,
  ("@binding:int.ml:2471:4:DIVIDES_DIV_DIVIDES:0", {miz|!(n:num) (d:num) (e:num).
    (num_divides:num->num->bool) (d:num) (n:num) /\
    ((n:num) = 0 ==> (e:num) = 0)
    ==> (num_divides:num->num->bool) ((n:num) DIV (d:num)) (e:num) =
        (num_divides:num->num->bool) (n:num) ((d:num) * (e:num)) [1] by REWRITE_TAC
  [GSYM INT_OF_NUM_EQ;
  GSYM INT_OF_NUM_DIV;
  num_divides;
  GSYM INT_OF_NUM_MUL;
  INT_DIVIDES_DIV_DIVIDES];
|miz}));;

let DIVIDES_DIV_SELF = Miz3_inline.prove
 (`!n d. d divides n ==> n DIV d divides n`,
  ("@binding:int.ml:2477:4:DIVIDES_DIV_SELF:0", {miz|!(n:num) (d:num).
    (num_divides:num->num->bool) (d:num) (n:num)
    ==> (num_divides:num->num->bool) ((n:num) DIV (d:num)) (n:num) [1] by REWRITE_TAC [num_divides; GSYM INT_OF_NUM_DIV; INT_DIVIDES_DIV_SELF];
|miz}));;

let DIVIDES_DIVIDES_DIV = Miz3_inline.prove
 (`!n d e. d divides n ==> (e divides (n DIV d) <=> (d * e) divides n)`,
  ("@binding:int.ml:2481:4:DIVIDES_DIVIDES_DIV:0", {miz|!(n:num) (d:num) (e:num).
    (num_divides:num->num->bool) (d:num) (n:num)
    ==> (num_divides:num->num->bool) (e:num) ((n:num) DIV (d:num)) =
        (num_divides:num->num->bool) ((d:num) * (e:num)) (n:num) [1] by REWRITE_TAC
  [GSYM INT_OF_NUM_EQ;
  GSYM INT_OF_NUM_DIV;
  num_divides;
  GSYM INT_OF_NUM_MUL;
  INT_DIVIDES_DIVIDES_DIV];
|miz}));;

let DIVIDES_DIVIDES_DIV_EQ = Miz3_inline.prove
 (`!n d e:num. d divides n /\ e divides n DIV d <=> d * e divides n`,
  ("@binding:int.ml:2486:4:DIVIDES_DIVIDES_DIV_EQ:0", {miz|!(n:num) (d:num) (e:num).
    ((num_divides:num->num->bool) (d:num) (n:num) /\
     (num_divides:num->num->bool) (e:num) ((n:num) DIV (d:num))) =
    (num_divides:num->num->bool) ((d:num) * (e:num)) (n:num) [1]
proof
  !(n:num) (d:num) (e:num).
      ((int_divides:int->int->bool) ((int_of_num:num->int)(d:num))
       ((int_of_num:num->int)(n:num)) /\
       (int_divides:int->int->bool) ((int_of_num:num->int)(e:num))
       ((int_of_num:num->int)(n:num) div (int_of_num:num->int)(d:num))) =
      (int_divides:int->int->bool)
      ((int_mul:int->int->int) ((int_of_num:num->int)(d:num))
      ((int_of_num:num->int)(e:num)))
      ((int_of_num:num->int)(n:num)) [2]
    by REWRITE_TAC [INT_DIVIDES_DIVIDES_DIV_EQ];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [num_divides; GSYM INT_OF_NUM_DIV; GSYM INT_OF_NUM_MUL]),2;
|miz}));;

let DIVIDES_DIVIDES_DIV_IMP = Miz3_inline.prove
 (`!n d e. d * e divides n ==> e divides n DIV d`,
  ("@binding:int.ml:2491:4:DIVIDES_DIVIDES_DIV_IMP:0", {miz|!(n:num) (d:num) (e:num).
    (num_divides:num->num->bool) ((d:num) * (e:num)) (n:num)
    ==> (num_divides:num->num->bool) (e:num) ((n:num) DIV (d:num)) [1] by MESON_TAC [DIVIDES_DIVIDES_DIV_EQ];
|miz}));;

let MULT_DIV = Miz3_inline.prove
 (`(!m n p. p divides m ==> (m * n) DIV p = m DIV p * n) /\
   (!m n p. p divides n ==> (m * n) DIV p = m * n DIV p)`,
  ("@binding:int.ml:2495:4:MULT_DIV:0", {miz|(!(m:num) (n:num) (p:num).
     (num_divides:num->num->bool) (p:num) (m:num)
     ==> ((m:num) * (n:num)) DIV (p:num) =
         (m:num) DIV (p:num) * (n:num)) /\
(!(m:num) (n:num) (p:num).
     (num_divides:num->num->bool) (p:num) (n:num)
     ==> ((m:num) * (n:num)) DIV (p:num) =
         (m:num) * (n:num) DIV (p:num)) [1]
proof
  (!(m:num) (n:num) (p:num).
       (num_divides:num->num->bool) (p:num) (m:num)
       ==> ((m:num) * (n:num)) DIV (p:num) =
           (m:num) DIV (p:num) * (n:num))
  ==> (!(m:num) (n:num) (p:num).
           (num_divides:num->num->bool) (p:num) (n:num)
           ==> ((m:num) * (n:num)) DIV (p:num) =
               (m:num) * (n:num) DIV (p:num)) [2]
    by MESON_TAC [MULT_SYM];
  !(m:num) (x:num) (p:num) (n:num).
      (m:num) = (p:num) * (x:num)
      ==> (((p:num) * (x:num)) * (n:num)) DIV (p:num) =
          ((p:num) * (x:num)) DIV (p:num) * (n:num) [3]
  proof
    let m x p n be num;
    (p:num) = 0
    ==> (m:num) = (p:num) * (x:num)
    ==> (((p:num) * (x:num)) * (n:num)) DIV (p:num) =
        ((p:num) * (x:num)) DIV (p:num) * (n:num) [4]
    proof
      assume (p:num) = 0 [5];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [MULT_CLAUSES; DIV_0; GSYM MULT_ASSOC; DIV_MULT]),5;
    ~((p:num) = 0)
    ==> (m:num) = (p:num) * (x:num)
    ==> (((p:num) * (x:num)) * (n:num)) DIV (p:num) =
        ((p:num) * (x:num)) DIV (p:num) * (n:num) [6]
    proof
      assume ~((p:num) = 0) [7];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [MULT_CLAUSES; DIV_0; GSYM MULT_ASSOC; DIV_MULT]),7;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),4,6;
  !(m:num) (n:num) (p:num) (x:num).
      (m:num) = (p:num) * (x:num)
      ==> (((p:num) * (x:num)) * (n:num)) DIV (p:num) =
          ((p:num) * (x:num)) DIV (p:num) * (n:num) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),3;
  !(m:num) (n:num) (p:num).
      (num_divides:num->num->bool) (p:num) (m:num)
      ==> ((m:num) * (n:num)) DIV (p:num) =
          (m:num) DIV (p:num) * (n:num) [9]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [divides; LEFT_IMP_EXISTS_THM]),8;
  ((!(m:num) (n:num) (p:num).
        (num_divides:num->num->bool) (p:num) (m:num)
        ==> ((m:num) * (n:num)) DIV (p:num) =
            (m:num) DIV (p:num) * (n:num))
   ==> (!(m:num) (n:num) (p:num).
            (num_divides:num->num->bool) (p:num) (n:num)
            ==> ((m:num) * (n:num)) DIV (p:num) =
                (m:num) * (n:num) DIV (p:num))) /\
  (!(m:num) (n:num) (p:num).
       (num_divides:num->num->bool) (p:num) (m:num)
       ==> ((m:num) * (n:num)) DIV (p:num) =
           (m:num) DIV (p:num) * (n:num)) [10]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,9;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "(a ==> b) /\\ a ==> a /\\ b"))),10;
|miz}));;

let NUMBER_TAC =
  let conva = GEN_REWRITE_CONV TRY_CONV [GSYM DIVIDES_ANTISYM] in
  let rec antisym_conv tm =
    if is_forall tm || is_exists tm then BINDER_CONV antisym_conv tm
    else if is_conj tm || is_disj tm then BINOP_CONV antisym_conv tm
    else if is_imp tm then RAND_CONV antisym_conv tm
    else conva tm in
  let pth_relativize = Miz3_inline.prove
   (`((!n. P(&n)) <=> (!i:int. &0 <= i ==> P i)) /\
     ((?n. P(&n)) <=> (?i:int. &0 <= i /\ P i))`,
    ("@binding:int.ml:2510:23:__miz3_local_108214:0", {miz|parameter P be int->bool;
(!(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) =
(!(i:int).
     (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int)
     ==> (P:int->bool) (i:int)) /\
(?(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) =
(?(i:int).
     (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
     (P:int->bool) (i:int)) [1]
proof
  (!(i:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int)
       ==> ~(P:int->bool) (i:int)) =
  (!(i:int).
       ~((int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
         (P:int->bool) (i:int))) [2] by MESON_TAC [];
  (!(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) =
  (!(i:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int)
       ==> (P:int->bool) (i:int)) /\
  ~(?(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) =
  ~(?(i:int).
        (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
        (P:int->bool) (i:int)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_EXISTS_THM; INT_FORALL_POS]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [TAUT (parse_term "(a <=> b) <=> (~a <=> ~b)")]),3;
|miz})) in
  let relation_conv =
   GEN_REWRITE_CONV TOP_SWEEP_CONV
    (num_divides::num_congruent::num_coprime::NUM_GCD::NUM_LCM::(map GSYM
    [INT_OF_NUM_EQ; INT_OF_NUM_LE; INT_OF_NUM_LT; INT_OF_NUM_GE; INT_OF_NUM_GT;
     INT_OF_NUM_SUC; INT_OF_NUM_ADD; INT_OF_NUM_MUL; INT_OF_NUM_POW]))
  and quantifier_conv = GEN_REWRITE_CONV DEPTH_CONV [pth_relativize] in
  REPEAT(CONJ_TAC ORELSE GEN_TAC ORELSE EQ_TAC) THEN CONV_TAC antisym_conv THEN
  W(fun (_,w) -> MAP_EVERY (fun v -> SPEC_TAC(v,v)) (frees w)) THEN
  CONV_TAC(relation_conv THENC quantifier_conv) THEN
  REWRITE_TAC[RIGHT_IMP_FORALL_THM] THEN REPEAT GEN_TAC THEN
  INTEGER_TAC;;

let NUMBER_RULE tm = prove(tm,NUMBER_TAC);;

let COPRIME_LMOD = Miz3_inline.prove
 (`!a n. coprime(a MOD n,n) <=> coprime(a,n)`,
  ("@binding:int.ml:2529:4:COPRIME_LMOD:0", {miz|!(a:num) (n:num).
    (num_coprime:num#num->bool) ((a:num) MOD (n:num),(n:num)) =
    (num_coprime:num#num->bool) ((a:num),(n:num)) [1] by MESON_TAC
  [CONG_LMOD;
  NUMBER_RULE (parse_term "(x:num == x) (mod n)");
  NUMBER_RULE
    (parse_term "(a:num == b) (mod n) /\\ coprime(a,n) ==> coprime(b,n)")];
|miz}));;

let COPRIME_RMOD = Miz3_inline.prove
 (`!a n. coprime(n,a MOD n) <=> coprime(n,a)`,
  ("@binding:int.ml:2534:4:COPRIME_RMOD:0", {miz|!(a:num) (n:num).
    (num_coprime:num#num->bool) ((n:num),(a:num) MOD (n:num)) =
    (num_coprime:num#num->bool) ((n:num),(a:num)) [1]
proof
  !(a:num) (n:num).
      (num_coprime:num#num->bool) ((a:num) MOD (n:num),(n:num)) =
      (num_coprime:num#num->bool) ((a:num),(n:num)) [2]
    by REWRITE_TAC [COPRIME_LMOD];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [NUMBER_RULE (parse_term "coprime(a:num,b) <=> coprime(b,a)")]),2;
|miz}));;

let INT_CONG_NUM_EXISTS = Miz3_inline.prove
 (`!x y:int.
        (y = &0 ==> &0 <= x)
        ==> ?n. (&n == x) (mod y)`,
  ("@binding:int.ml:2539:4:INT_CONG_NUM_EXISTS:0", {miz|!(x:int) (y:int).
    ((y:int) = (int_of_num:num->int)0
     ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int))
    ==> (?(n:num).
             ((int_of_num:num->int)(n:num) == (x:int))
             ((int_mod:int->int->int->bool) (y:int))) [1]
proof
  let x y be int;
  assume (y:int) = (int_of_num:num->int)0
         ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) [2];
  (y:int) = (int_of_num:num->int)0
  ==> ((y:int) = (int_of_num:num->int)0
       ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int))
  ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_add:int->int->int) (x:int)
      ((int_abs:int->int) ((int_mul:int->int->int) (x:int) (y:int)))) [3]
  proof
    assume (y:int) = (int_of_num:num->int)0 [4];
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_add:int->int->int) (x:int)
        ((int_abs:int->int)
        ((int_mul:int->int->int) (x:int) ((int_of_num:num->int)0)))) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,5;
  ~((y:int) = (int_of_num:num->int)0)
  ==> ((y:int) = (int_of_num:num->int)0
       ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int))
  ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_add:int->int->int) (x:int)
      ((int_abs:int->int) ((int_mul:int->int->int) (x:int) (y:int)))) [6]
  proof
    assume ~((y:int) = (int_of_num:num->int)0) [7];
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_abs:int->int) (x:int)) /\
    (int_le:int->int->bool) ((int_of_num:num->int)1)
    ((int_abs:int->int) (y:int)) [8]
      by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),7;
    (int_le:int->int->bool)
    ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
    ((int_of_num:num->int)1))
    ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
    ((int_abs:int->int) (y:int))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_LE_LMUL),7,8;
    (int_le:int->int->bool)
    ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
    ((int_of_num:num->int)1))
    ((int_abs:int->int) ((int_mul:int->int->int) (x:int) (y:int))) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_ABS_MUL]),7,9;
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_add:int->int->int) (x:int)
    ((int_abs:int->int) ((int_mul:int->int->int) (x:int) (y:int)))) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (INT_ARITH (parse_term "abs(x) * &1:int <= y ==> &0 <= x + y"))),7,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),7,11;
  ((y:int) = (int_of_num:num->int)0
   ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int))
  ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_add:int->int->int) (x:int)
      ((int_abs:int->int) ((int_mul:int->int->int) (x:int) (y:int)))) [12]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "y:int = &0")),3,6;
  (int_le:int->int->bool) ((int_of_num:num->int)0)
  ((int_add:int->int->int) (x:int)
  ((int_abs:int->int) ((int_mul:int->int->int) (x:int) (y:int)))) [13]
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),2,12;
  (int_le:int->int->bool) ((int_of_num:num->int)0)
  ((int_mul:int->int->int) (x:int) (y:int))
  ==> (int_divides:int->int->bool) (y:int)
      ((int_mul:int->int->int) (x:int) (y:int)) [14]
  proof
    assume (int_le:int->int->bool) ((int_of_num:num->int)0)
           ((int_mul:int->int->int) (x:int) (y:int)) [15];
  qed by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC INTEGER_RULE),2,15;
  ~(int_le:int->int->bool) ((int_of_num:num->int)0)
   ((int_mul:int->int->int) (x:int) (y:int))
  ==> (int_divides:int->int->bool) (y:int)
      ((int_neg:int->int) ((int_mul:int->int->int) (x:int) (y:int))) [16]
  proof
    assume ~(int_le:int->int->bool) ((int_of_num:num->int)0)
            ((int_mul:int->int->int) (x:int) (y:int)) [17];
  qed by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC INTEGER_RULE),2,17;
  (int_divides:int->int->bool) (y:int)
  (if (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_mul:int->int->int) (x:int) (y:int))
   then (int_mul:int->int->int) (x:int) (y:int)
   else (int_neg:int->int) ((int_mul:int->int->int) (x:int) (y:int))) [18]
    by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),2,14,16;
  (int_divides:int->int->bool) (y:int)
  ((int_abs:int->int) ((int_mul:int->int->int) (x:int) (y:int))) [19]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_ABS]),2,18;
  ((int_add:int->int->int) (x:int)
   ((int_abs:int->int) ((int_mul:int->int->int) (x:int) (y:int))) ==
   (x:int))
  ((int_mod:int->int->int->bool) (y:int)) [20]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [INTEGER_RULE (parse_term "(x + a:int == x) (mod n) <=> n divides a")]),2,19;
  (int_of_num:num->int)((num_of_int:int->num)
                       ((int_add:int->int->int) (x:int)
                       ((int_abs:int->int)
                       ((int_mul:int->int->int) (x:int) (y:int))))) =
  (int_add:int->int->int) (x:int)
  ((int_abs:int->int) ((int_mul:int->int->int) (x:int) (y:int)))
  ==> ((int_of_num:num->int)((num_of_int:int->num)
                            ((int_add:int->int->int) (x:int)
                            ((int_abs:int->int)
                            ((int_mul:int->int->int) (x:int) (y:int))))) ==
       (x:int))
      ((int_mod:int->int->int->bool) (y:int)) [21]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),2,20;
  ((int_le:int->int->bool) ((int_of_num:num->int)0)
   ((int_add:int->int->int) (x:int)
   ((int_abs:int->int) ((int_mul:int->int->int) (x:int) (y:int))))
   ==> (int_of_num:num->int)((num_of_int:int->num)
                            ((int_add:int->int->int) (x:int)
                            ((int_abs:int->int)
                            ((int_mul:int->int->int) (x:int) (y:int))))) =
       (int_add:int->int->int) (x:int)
       ((int_abs:int->int) ((int_mul:int->int->int) (x:int) (y:int))))
  ==> ((int_of_num:num->int)((num_of_int:int->num)
                            ((int_add:int->int->int) (x:int)
                            ((int_abs:int->int)
                            ((int_mul:int->int->int) (x:int) (y:int))))) ==
       (x:int))
      ((int_mod:int->int->int->bool) (y:int)) [22]
    by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),2,13,21;
  ((int_of_num:num->int)((num_of_int:int->num)
                        ((int_add:int->int->int) (x:int)
                        ((int_abs:int->int)
                        ((int_mul:int->int->int) (x:int) (y:int))))) ==
   (x:int))
  ((int_mod:int->int->int->bool) (y:int)) [23] by MIZ3_HOL_BRANCHES [""] 1 (W
  ((o)
     ((o)
        ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) INT_OF_NUM_OF_INT))
           lhand) rator) snd)),2,22;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "num_of_int(x + abs(x * y))")),2,23;
|miz}));;

let GCD = Miz3_inline.prove
 (`!a b. (gcd(a,b) divides a /\ gcd(a,b) divides b) /\
         (!e. e divides a /\ e divides b ==> e divides gcd(a,b))`,
  ("@binding:int.ml:2557:4:GCD:0", {miz|!(a:num) (b:num).
    ((num_divides:num->num->bool)
     ((num_gcd:num#num->num) ((a:num),(b:num)))
     (a:num) /\
     (num_divides:num->num->bool)
     ((num_gcd:num#num->num) ((a:num),(b:num)))
     (b:num)) /\
    (!(e:num).
         (num_divides:num->num->bool) (e:num) (a:num) /\
         (num_divides:num->num->bool) (e:num) (b:num)
         ==> (num_divides:num->num->bool) (e:num)
             ((num_gcd:num#num->num) ((a:num),(b:num)))) [1] by NUMBER_TAC;
|miz}));;

let coprime = Miz3_inline.prove
 (`coprime(a,b) <=> !d. d divides a /\ d divides b ==> d = 1`,
  ("@binding:int.ml:2562:4:coprime:0", {miz|parameter a b be num;
(num_coprime:num#num->bool) ((a:num),(b:num)) =
(!(d:num).
     (num_divides:num->num->bool) (d:num) (a:num) /\
     (num_divides:num->num->bool) (d:num) (b:num)
     ==> (d:num) = 1) [1]
proof
  (num_coprime:num#num->bool) ((a:num),(b:num))
  ==> (!(d:num).
           (num_divides:num->num->bool) (d:num) (a:num) /\
           (num_divides:num->num->bool) (d:num) (b:num)
           ==> (d:num) = 1) [2] by CONV_TAC NUMBER_RULE;
  (num_gcd:num#num->num) ((a:num),(b:num)) = 1
  ==> (num_coprime:num#num->bool) ((a:num),(b:num)) [3] by NUMBER_TAC;
  ((num_divides:num->num->bool)
   ((num_gcd:num#num->num) ((a:num),(b:num)))
   (a:num) /\
   (num_divides:num->num->bool)
   ((num_gcd:num#num->num) ((a:num),(b:num)))
   (b:num)
   ==> (num_gcd:num#num->num) ((a:num),(b:num)) = 1)
  ==> (num_coprime:num#num->bool) ((a:num),(b:num)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GCD]),3;
  (!(d:num).
       (num_divides:num->num->bool) (d:num) (a:num) /\
       (num_divides:num->num->bool) (d:num) (b:num)
       ==> (d:num) = 1)
  ==> (num_coprime:num#num->bool) ((a:num),(b:num)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "gcd(a,b)")))),4;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,5;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition (and not much more) of primality.                              *)
(* ------------------------------------------------------------------------- *)

let prime = new_definition
  `prime(p) <=> ~(p = 1) /\ !x. x divides p ==> x = 1 \/ x = p`;;

let ONE_OR_PRIME = Miz3_inline.prove
 (`!p. p = 1 \/ prime p <=> !n. n divides p ==> n = 1 \/ n = p`,
  ("@binding:int.ml:2575:4:ONE_OR_PRIME:0", {miz|!(p:num).
    ((p:num) = 1 \/ (prime:num->bool) (p:num)) =
    (!(n:num).
         (num_divides:num->num->bool) (n:num) (p:num)
         ==> (n:num) = 1 \/ (n:num) = (p:num)) [1]
proof
  let p be num;
  (p:num) = 1
  ==> ((p:num) = 1 \/
       ~((p:num) = 1) /\
       (!(x:num).
            (num_divides:num->num->bool) (x:num) (p:num)
            ==> (x:num) = 1 \/ (x:num) = (p:num))) =
      (!(n:num).
           (num_divides:num->num->bool) (n:num) (p:num)
           ==> (n:num) = 1 \/ (n:num) = (p:num)) [2]
  proof
    assume (p:num) = 1 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIVIDES_ONE]),3;
  ~((p:num) = 1)
  ==> ((p:num) = 1 \/
       ~((p:num) = 1) /\
       (!(x:num).
            (num_divides:num->num->bool) (x:num) (p:num)
            ==> (x:num) = 1 \/ (x:num) = (p:num))) =
      (!(n:num).
           (num_divides:num->num->bool) (n:num) (p:num)
           ==> (n:num) = 1 \/ (n:num) = (p:num)) [4]
  proof
    assume ~((p:num) = 1) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIVIDES_ONE]),5;
  ((p:num) = 1 \/
   ~((p:num) = 1) /\
   (!(x:num).
        (num_divides:num->num->bool) (x:num) (p:num)
        ==> (x:num) = 1 \/ (x:num) = (p:num))) =
  (!(n:num).
       (num_divides:num->num->bool) (n:num) (p:num)
       ==> (n:num) = 1 \/ (n:num) = (p:num)) [6]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 1")),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [prime]),6;
|miz}));;

let ONE_OR_PRIME_DIVIDES_OR_COPRIME = Miz3_inline.prove
 (`!p. p = 1 \/ prime p <=> !n. p divides n \/ coprime(p,n)`,
  ("@binding:int.ml:2580:4:ONE_OR_PRIME_DIVIDES_OR_COPRIME:0", {miz|!(p:num).
    ((p:num) = 1 \/ (prime:num->bool) (p:num)) =
    (!(n:num).
         (num_divides:num->num->bool) (p:num) (n:num) \/
         (num_coprime:num#num->bool) ((p:num),(n:num))) [1]
proof
  let p be num;
  (p:num) = 1
  ==> (!(n:num).
           (num_divides:num->num->bool) (p:num) (n:num) \/
           (num_coprime:num#num->bool) ((p:num),(n:num))) [2]
  proof
    assume (p:num) = 1 [3];
    !(n:num).
        (num_divides:num->num->bool) 1 (n:num) \/
        (num_coprime:num#num->bool) (1,(n:num)) [4]
    proof
      let n be num;
      (num_divides:num->num->bool) 1 (n:num) [5]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUMBER_RULE),3;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISJ1_TAC),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,4;
  (prime:num->bool) (p:num)
  ==> (!(n:num).
           (num_divides:num->num->bool) (p:num) (n:num) \/
           (num_coprime:num#num->bool) ((p:num),(n:num))) [6]
  proof
    assume (prime:num->bool) (p:num) [7];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [prime; coprime]),7;
  (p:num) = 1 \/ (prime:num->bool) (p:num)
  ==> (!(n:num).
           (num_divides:num->num->bool) (p:num) (n:num) \/
           (num_coprime:num#num->bool) ((p:num),(n:num))) [8]
    by MIZ3_HOL_BRANCHES [] 2 (STRIP_TAC),2,6;
  (!(n:num).
       (num_divides:num->num->bool) (p:num) (n:num) \/
       (num_coprime:num#num->bool) ((p:num),(n:num)))
  ==> (p:num) = 1 \/ (prime:num->bool) (p:num) [9]
  proof
    assume !(n:num).
               (num_divides:num->num->bool) (p:num) (n:num) \/
               (num_coprime:num#num->bool) ((p:num),(n:num)) [10];
    !(n:num).
        (num_divides:num->num->bool) (n:num) (p:num)
        ==> (n:num) = 1 \/ (n:num) = (p:num) [11]
    proof
      let n be num;
      assume (num_divides:num->num->bool) (n:num) (p:num) [12];
      (num_divides:num->num->bool) (n:num) (p:num)
      ==> (num_divides:num->num->bool) (p:num) (n:num)
      ==> (n:num) = (p:num) [13] by CONV_TAC NUMBER_RULE;
      (num_divides:num->num->bool) (p:num) (n:num)
      ==> (n:num) = (p:num) [14]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),12,13;
      (num_divides:num->num->bool) (n:num) (p:num)
      ==> (num_coprime:num#num->bool) ((p:num),(n:num))
      ==> (n:num) = 1 [15] by CONV_TAC NUMBER_RULE;
      (num_coprime:num#num->bool) ((p:num),(n:num)) ==> (n:num) = 1 [16]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),12,15;
      ((num_divides:num->num->bool) (p:num) (n:num)
       ==> (n:num) = (p:num)) /\
      ((num_coprime:num#num->bool) ((p:num),(n:num)) ==> (n:num) = 1) [17]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),12,14,16;
      (num_divides:num->num->bool) (p:num) (n:num) \/
      (num_coprime:num#num->bool) ((p:num),(n:num))
      ==> (n:num) = (p:num) \/ (n:num) = 1 [18]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_OR),12,17;
      (n:num) = (p:num) \/ (n:num) = 1 [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n:num")))),10,12,18;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [DISJ_SYM]),10,12,19;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ONE_OR_PRIME]),10,11;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),8,9;
|miz}));;

let PRIME_COPRIME_EQ_NONDIVISIBLE = Miz3_inline.prove
 (`!p. prime p <=> !n. coprime(p,n) <=> ~(p divides n)`,
  ("@binding:int.ml:2590:4:PRIME_COPRIME_EQ_NONDIVISIBLE:0", {miz|!(p:num).
    (prime:num->bool) (p:num) =
    (!(n:num).
         (num_coprime:num#num->bool) ((p:num),(n:num)) =
         ~(num_divides:num->num->bool) (p:num) (n:num)) [1]
proof
  let p be num;
  (p:num) = 1
  ==> (prime:num->bool) (p:num) =
      (!(n:num).
           (num_coprime:num#num->bool) ((p:num),(n:num)) =
           ~(num_divides:num->num->bool) (p:num) (n:num)) [2]
  proof
    assume (p:num) = 1 [3];
    (num_coprime:num#num->bool) (1,1) /\
    (num_divides:num->num->bool) 1 1 [4]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUMBER_RULE),3;
    (num_coprime:num#num->bool) (1,1) =
    ~(num_divides:num->num->bool) 1 1
    ==> (F:bool) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (TAUT (parse_term "p /\\ q ==> (p <=> ~q) ==> F"))),3,4;
    ~(!(n:num).
          (num_coprime:num#num->bool) (1,(n:num)) =
          ~(num_divides:num->num->bool) 1 (n:num)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "1")))),3,5;
    (prime:num->bool) 1 =
    (!(n:num).
         (num_coprime:num#num->bool) (1,(n:num)) =
         ~(num_divides:num->num->bool) 1 (n:num)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [prime]),3,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,7;
  ~((p:num) = 1)
  ==> (prime:num->bool) (p:num) =
      (!(n:num).
           (num_coprime:num#num->bool) ((p:num),(n:num)) =
           ~(num_divides:num->num->bool) (p:num) (n:num)) [8]
  proof
    assume ~((p:num) = 1) [9];
    !(n:num).
        (num_divides:num->num->bool) (p:num) (n:num) \/
        (num_coprime:num#num->bool) ((p:num),(n:num))
        ==> (num_coprime:num#num->bool) ((p:num),(n:num)) =
            ~(num_divides:num->num->bool) (p:num) (n:num) [10]
    proof
      let n be num;
      (num_coprime:num#num->bool) ((p:num),(n:num)) /\
      (num_divides:num->num->bool) (p:num) (n:num)
      ==> (p:num) = 1 [11] by CONV_TAC NUMBER_RULE;
      ~((p:num) = 1)
      ==> ~((num_coprime:num#num->bool) ((p:num),(n:num)) /\
            (num_divides:num->num->bool) (p:num) (n:num)) [12]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONTRAPOS_THM]),11;
      ~((num_coprime:num#num->bool) ((p:num),(n:num)) /\
        (num_divides:num->num->bool) (p:num) (n:num)) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),9,12;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (TAUT (parse_term "~(p /\\ q) ==> q \\/ p ==> (p <=> ~q)"))),9,13;
    (!(n:num).
         (num_divides:num->num->bool) (p:num) (n:num) \/
         (num_coprime:num#num->bool) ((p:num),(n:num)))
    ==> (!(n:num).
             (num_coprime:num#num->bool) ((p:num),(n:num)) =
             ~(num_divides:num->num->bool) (p:num) (n:num)) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_FORALL),9,10;
    !(n:num).
        (num_coprime:num#num->bool) ((p:num),(n:num)) =
        ~(num_divides:num->num->bool) (p:num) (n:num)
        ==> (num_divides:num->num->bool) (p:num) (n:num) \/
            (num_coprime:num#num->bool) ((p:num),(n:num)) [15]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [TAUT (parse_term "p \\/ ~p")]),9;
    (!(n:num).
         (num_coprime:num#num->bool) ((p:num),(n:num)) =
         ~(num_divides:num->num->bool) (p:num) (n:num))
    ==> (!(n:num).
             (num_divides:num->num->bool) (p:num) (n:num) \/
             (num_coprime:num#num->bool) ((p:num),(n:num))) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_FORALL),9,15;
    (!(n:num).
         (num_divides:num->num->bool) (p:num) (n:num) \/
         (num_coprime:num#num->bool) ((p:num),(n:num))) =
    (!(n:num).
         (num_coprime:num#num->bool) ((p:num),(n:num)) =
         ~(num_divides:num->num->bool) (p:num) (n:num)) [17]
      by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),9,14,16;
    (prime:num->bool) (p:num) =
    (!(n:num).
         (num_divides:num->num->bool) (p:num) (n:num) \/
         (num_coprime:num#num->bool) ((p:num),(n:num)))
    ==> (prime:num->bool) (p:num) =
        (!(n:num).
             (num_coprime:num#num->bool) ((p:num),(n:num)) =
             ~(num_divides:num->num->bool) (p:num) (n:num)) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),9,17;
    ((p:num) = 1 \/ (prime:num->bool) (p:num)) =
    (!(n:num).
         (num_divides:num->num->bool) (p:num) (n:num) \/
         (num_coprime:num#num->bool) ((p:num),(n:num)))
    ==> (prime:num->bool) (p:num) =
        (!(n:num).
             (num_coprime:num#num->bool) ((p:num),(n:num)) =
             ~(num_divides:num->num->bool) (p:num) (n:num)) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),9,18;
    (prime:num->bool) (p:num) =
    (!(n:num).
         (num_coprime:num#num->bool) ((p:num),(n:num)) =
         ~(num_divides:num->num->bool) (p:num) (n:num)) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "p:num") ONE_OR_PRIME_DIVIDES_OR_COPRIME)),9,19;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),9,20;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 1")),2,8;
|miz}));;

let ZERO_ONE_OR_PRIME_DIVPROD = Miz3_inline.prove
 (`!p a b.
        p = 0 \/ p = 1 \/ prime p
        ==> (p divides (a * b) <=> p divides a \/ p divides b)`,
  ("@binding:int.ml:2602:4:ZERO_ONE_OR_PRIME_DIVPROD:0", {miz|!(p:num) (a:num) (b:num).
    (p:num) = 0 \/ (p:num) = 1 \/ (prime:num->bool) (p:num)
    ==> (num_divides:num->num->bool) (p:num) ((a:num) * (b:num)) =
        ((num_divides:num->num->bool) (p:num) (a:num) \/
         (num_divides:num->num->bool) (p:num) (b:num)) [1]
proof
  !(a:num) (p:num) (b:num).
      (p:num) = 0
      ==> (num_divides:num->num->bool) (p:num) ((a:num) * (b:num)) =
          ((num_divides:num->num->bool) (p:num) (a:num) \/
           (num_divides:num->num->bool) (p:num) (b:num)) [2]
  proof
    let a p b be num;
    assume (p:num) = 0 [3];
    (num_divides:num->num->bool) 0 ((a:num) * (b:num)) =
    ((num_divides:num->num->bool) 0 (a:num) \/
     (num_divides:num->num->bool) 0 (b:num)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [NUMBER_RULE (parse_term "0 divides n <=> n = 0"); MULT_EQ_0]),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NUMBER_RULE (parse_term "1 divides n")]),3,4;
  !(a:num) (p:num) (b:num).
      (p:num) = 1
      ==> (num_divides:num->num->bool) (p:num) ((a:num) * (b:num)) =
          ((num_divides:num->num->bool) (p:num) (a:num) \/
           (num_divides:num->num->bool) (p:num) (b:num)) [5]
  proof
    let a p b be num;
    assume (p:num) = 1 [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [NUMBER_RULE (parse_term "1 divides n")]),6;
  !(a:num) (p:num) (b:num).
      (prime:num->bool) (p:num)
      ==> (num_divides:num->num->bool) (p:num) ((a:num) * (b:num)) =
          ((num_divides:num->num->bool) (p:num) (a:num) \/
           (num_divides:num->num->bool) (p:num) (b:num)) [7]
  proof
    let a p b be num;
    assume (prime:num->bool) (p:num) [8];
    (num_divides:num->num->bool) (p:num) ((a:num) * (b:num))
    ==> (num_divides:num->num->bool) (p:num) (a:num) \/
        (num_divides:num->num->bool) (p:num) (b:num) [9]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [prime;
  coprime;
  NUMBER_RULE
    (parse_term
       "!d a b:num. d divides (a * b) /\\ coprime(d,a) ==> d divides b")]),8;
    (num_divides:num->num->bool) (p:num) (a:num) \/
    (num_divides:num->num->bool) (p:num) (b:num)
    ==> (num_divides:num->num->bool) (p:num) ((a:num) * (b:num)) [10]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUMBER_RULE),8;
    (num_divides:num->num->bool) (p:num) ((a:num) * (b:num)) =
    ((num_divides:num->num->bool) (p:num) (a:num) \/
     (num_divides:num->num->bool) (p:num) (b:num)) [11]
      by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),8,9,10;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NUMBER_RULE (parse_term "1 divides n")]),8,11;
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,5,7;
|miz}));;

let ZERO_ONE_OR_PRIME = Miz3_inline.prove
 (`!p. p = 0 \/ p = 1 \/ prime p <=>
       !a b. p divides (a * b) ==> p divides a \/ p divides b`,
  ("@binding:int.ml:2612:4:ZERO_ONE_OR_PRIME:0", {miz|!(p:num).
    ((p:num) = 0 \/ (p:num) = 1 \/ (prime:num->bool) (p:num)) =
    (!(a:num) (b:num).
         (num_divides:num->num->bool) (p:num) ((a:num) * (b:num))
         ==> (num_divides:num->num->bool) (p:num) (a:num) \/
             (num_divides:num->num->bool) (p:num) (b:num)) [1]
proof
  let p be num;
  (p:num) = 0 \/ (p:num) = 1 \/ (prime:num->bool) (p:num)
  ==> (!(a:num) (b:num).
           (num_divides:num->num->bool) (p:num) ((a:num) * (b:num))
           ==> (num_divides:num->num->bool) (p:num) (a:num) \/
               (num_divides:num->num->bool) (p:num) (b:num)) [2]
    by SIMP_TAC [ZERO_ONE_OR_PRIME_DIVPROD];
  (!(a:num) (b:num).
       (num_divides:num->num->bool) (p:num) ((a:num) * (b:num))
       ==> (num_divides:num->num->bool) (p:num) (a:num) \/
           (num_divides:num->num->bool) (p:num) (b:num))
  ==> (p:num) = 0 \/ (p:num) = 1 \/ (prime:num->bool) (p:num) [3]
  proof
    assume !(a:num) (b:num).
               (num_divides:num->num->bool) (p:num) ((a:num) * (b:num))
               ==> (num_divides:num->num->bool) (p:num) (a:num) \/
                   (num_divides:num->num->bool) (p:num) (b:num) [4];
    ~((p:num) = 1) ==> ~((p:num) = 0) ==> (prime:num->bool) (p:num) [5]
    proof
      assume ~((p:num) = 1) [6];
      assume ~((p:num) = 0) [7];
      !(b:num) (a:num).
          (p:num) = (a:num) * (b:num)
          ==> (a:num) = 1 \/ (a:num) = (p:num) [8]
      proof
        let b a be num;
        (a:num) * (b:num) = (p:num)
        ==> (a:num) = 1 \/ (a:num) = (p:num) [9]
        proof
          assume (a:num) * (b:num) = (p:num) [10];
          ~((a:num) * (b:num) = 1)
          ==> ~((a:num) * (b:num) = 0)
          ==> ((num_divides:num->num->bool) ((a:num) * (b:num))
               ((a:num) * (b:num))
               ==> (num_divides:num->num->bool) ((a:num) * (b:num))
                   (a:num) \/
                   (num_divides:num->num->bool) ((a:num) * (b:num))
                   (b:num))
          ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [11]
          proof
            assume ~((a:num) * (b:num) = 1) [12];
            assume ~((a:num) * (b:num) = 0) [13];
            ~((a:num) = 1) \/ ~((b:num) = 1)
            ==> ~((a:num) = 0) /\ ~((b:num) = 0)
            ==> ((num_divides:num->num->bool) ((a:num) * (b:num))
                 ((a:num) * (b:num))
                 ==> (num_divides:num->num->bool) ((a:num) * (b:num))
                     (a:num) \/
                     (num_divides:num->num->bool) ((a:num) * (b:num))
                     (b:num))
            ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [14]
            proof
              assume ~((a:num) = 1) \/ ~((b:num) = 1) [15];
              assume ~((a:num) = 0) /\ ~((b:num) = 0) [16];
              (num_divides:num->num->bool) ((a:num) * (b:num)) (a:num)
              ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [17]
              proof
                assume (num_divides:num->num->bool) ((a:num) * (b:num))
                       (a:num) [18];
                1 <= (a:num) * (b:num) /\ ((a:num) = 0 \/ (b:num) <= 1) \/
                (a:num) = 0
                ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [19]
                  by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [MULT_CLAUSES; ARITH_RULE (parse_term "n <= 1 <=> n = 0 \\/ n = 1")]),16,15;
                1 <= (a:num) * (b:num) /\
                (a:num) * (b:num) <= (a:num) * 1 \/
                (a:num) = 0
                ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [20]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_MULT_LCANCEL; LE_MULT_RCANCEL]),16,15,19;
                1 <= (a:num) * (b:num) /\ (a:num) * (b:num) <= (a:num) \/
                (a:num) = 0
                ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [21] by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC
  [ARITH_RULE (parse_term "a * b <= a <=> a * b <= a * 1");
  ARITH_RULE (parse_term "a * b <= b <=> a * b <= 1 * b")]),16,15,20;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP DIVIDES_LE_STRONG))),16,15,18,21;
              (num_divides:num->num->bool) ((a:num) * (b:num)) (b:num)
              ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [22]
              proof
                assume (num_divides:num->num->bool) ((a:num) * (b:num))
                       (b:num) [23];
                1 <= (a:num) * (b:num) /\ ((a:num) <= 1 \/ (b:num) = 0) \/
                (b:num) = 0
                ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [24]
                  by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [MULT_CLAUSES; ARITH_RULE (parse_term "n <= 1 <=> n = 0 \\/ n = 1")]),16,15;
                1 <= (a:num) * (b:num) /\
                (a:num) * (b:num) <= 1 * (b:num) \/
                (b:num) = 0
                ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [25]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_MULT_LCANCEL; LE_MULT_RCANCEL]),16,15,24;
                1 <= (a:num) * (b:num) /\ (a:num) * (b:num) <= (b:num) \/
                (b:num) = 0
                ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [26] by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC
  [ARITH_RULE (parse_term "a * b <= a <=> a * b <= a * 1");
  ARITH_RULE (parse_term "a * b <= b <=> a * b <= 1 * b")]),16,15,25;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP DIVIDES_LE_STRONG))),16,15,23,26;
              (num_divides:num->num->bool) ((a:num) * (b:num)) (a:num) \/
              (num_divides:num->num->bool) ((a:num) * (b:num)) (b:num)
              ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [27]
                by MIZ3_HOL_BRANCHES [""; ""] 2 (STRIP_TAC),16,15,17,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NUMBER_RULE (parse_term "(n:num) divides n")]),16,15,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [MULT_EQ_0; MULT_EQ_1; DE_MORGAN_THM])),13,12,14;
          ((num_divides:num->num->bool) (p:num) ((a:num) * (b:num))
           ==> (num_divides:num->num->bool) (p:num) (a:num) \/
               (num_divides:num->num->bool) (p:num) (b:num))
          ==> (a:num) = 1 \/ (a:num) = (p:num) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM)),7,6,10,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "a:num"; parse_term "b:num"]))),4,7,6,10,28;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC SYM)),4,7,6,9;
      !(x:num) (x':num).
          (p:num) = (x:num) * (x':num)
          ==> (x:num) = 1 \/ (x:num) = (p:num) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:num"; parse_term "b:num"]),4,7,6,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [prime; divides; LEFT_IMP_EXISTS_THM]),4,7,6,29;
    ~((p:num) = 0) ==> ~((p:num) = 1) ==> (prime:num->bool) (p:num) [30]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "p \\/ q <=> ~p ==> q")]),4,30;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Integer powers of real numbers.                                           *)
(* ------------------------------------------------------------------------- *)

make_overloadable "zpow" `:A->int->A`;;
parse_as_infix("zpow",(24,"left"));;
overload_interface ("zpow",`real_zpow:real->int->real`);;

let real_zpow = new_definition
 `(z:real) zpow (i:int) = if &0 <= i then z pow (num_of_int i)
                          else inv(z pow (num_of_int(--i)))`;;

let REAL_POW_ZPOW = Miz3_inline.prove
 (`!x n. x pow n = x zpow (&n)`,
  ("@binding:int.ml:2642:4:REAL_POW_ZPOW:0", {miz|!(x:real) (n:num).
    (real_pow:real->num->real) (x:real) (n:num) =
    (real_zpow:real->int->real) (x:real) ((int_of_num:num->int)(n:num)) [1] by REWRITE_TAC [real_zpow; INT_POS; NUM_OF_INT_OF_NUM];
|miz}));;

let REAL_ZPOW_NUM = Miz3_inline.prove
 (`!x n. x zpow (&n) = x pow n`,
  ("@binding:int.ml:2646:4:REAL_ZPOW_NUM:0", {miz|!(x:real) (n:num).
    (real_zpow:real->int->real) (x:real) ((int_of_num:num->int)(n:num)) =
    (real_pow:real->num->real) (x:real) (n:num) [1] by REWRITE_TAC [real_zpow; INT_POS; NUM_OF_INT_OF_NUM];
|miz}));;

let REAL_ZPOW_0 = Miz3_inline.prove
 (`!x:real. x zpow (&0) = &1`,
  ("@binding:int.ml:2650:4:REAL_ZPOW_0:0", {miz|!(x:real).
    (real_zpow:real->int->real) (x:real) ((int_of_num:num->int)0) =
    (real_of_num:num->real)1 [1] by REWRITE_TAC [REAL_ZPOW_NUM; real_pow];
|miz}));;

let REAL_ZPOW_1 = Miz3_inline.prove
 (`!x:real. x zpow (&1) = x`,
  ("@binding:int.ml:2654:4:REAL_ZPOW_1:0", {miz|!(x:real).
    (real_zpow:real->int->real) (x:real) ((int_of_num:num->int)1) =
    (x:real) [1] by REWRITE_TAC [REAL_ZPOW_NUM; REAL_POW_1];
|miz}));;

let REAL_ZPOW_2 = Miz3_inline.prove
 (`!x:real. x zpow (&2) = x * x`,
  ("@binding:int.ml:2658:4:REAL_ZPOW_2:0", {miz|!(x:real).
    (real_zpow:real->int->real) (x:real) ((int_of_num:num->int)2) =
    (real_mul:real->real->real) (x:real) (x:real) [1] by REWRITE_TAC [REAL_ZPOW_NUM; REAL_POW_2];
|miz}));;

let REAL_ZPOW_ONE = Miz3_inline.prove
 (`!n. &1 zpow n = &1`,
  ("@binding:int.ml:2662:4:REAL_ZPOW_ONE:0", {miz|!(n:int).
    (real_zpow:real->int->real) ((real_of_num:num->real)1) (n:int) =
    (real_of_num:num->real)1 [1] by REWRITE_TAC [real_zpow; REAL_POW_ONE; REAL_INV_1; COND_ID];
|miz}));;

let REAL_ZPOW_NEG = Miz3_inline.prove
 (`!x n. x zpow (--n) = inv(x zpow n)`,
  ("@binding:int.ml:2666:4:REAL_ZPOW_NEG:0", {miz|!(x:real) (n:int).
    (real_zpow:real->int->real) (x:real) ((int_neg:int->int) (n:int)) =
    (real_inv:real->real)
    ((real_zpow:real->int->real) (x:real) (n:int)) [1]
proof
  let x be real;
  let n be int;
  (n:int) = (int_of_num:num->int)0
  ==> (real_zpow:real->int->real) (x:real) ((int_neg:int->int) (n:int)) =
      (real_inv:real->real)
      ((real_zpow:real->int->real) (x:real) (n:int)) [2]
  proof
    assume (n:int) = (int_of_num:num->int)0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_NEG_0; REAL_ZPOW_0; REAL_INV_1]),3;
  ~((n:int) = (int_of_num:num->int)0)
  ==> (real_zpow:real->int->real) (x:real) ((int_neg:int->int) (n:int)) =
      (real_inv:real->real)
      ((real_zpow:real->int->real) (x:real) (n:int)) [4]
  proof
    assume ~((n:int) = (int_of_num:num->int)0) [5];
    (if (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
     then (real_inv:real->real)
          ((real_pow:real->num->real) (x:real)
          ((num_of_int:int->num) (n:int)))
     else (real_pow:real->num->real) (x:real)
          ((num_of_int:int->num) ((int_neg:int->int) (n:int)))) =
    (real_inv:real->real)
    (if (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
     then (real_pow:real->num->real) (x:real)
          ((num_of_int:int->num) (n:int))
     else (real_inv:real->real)
          ((real_pow:real->num->real) (x:real)
          ((num_of_int:int->num) ((int_neg:int->int) (n:int))))) [6]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [REAL_INV_INV]),5;
    (real_zpow:real->int->real) (x:real) ((int_neg:int->int) (n:int)) =
    (real_inv:real->real)
    ((real_zpow:real->int->real) (x:real) (n:int)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [real_zpow;
  COND_SWAP;
  INT_NEG_NEG;
  INT_ARITH (parse_term "~(n:int = &0) ==> (&0 <= --n <=> ~(&0 <= n))")]),5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_NEG_0; REAL_ZPOW_0; REAL_INV_1]),5,7;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),2,4;
|miz}));;

let REAL_ZPOW_MINUS1 = Miz3_inline.prove
 (`!x. x zpow --(&1) = inv x`,
  ("@binding:int.ml:2674:4:REAL_ZPOW_MINUS1:0", {miz|!(x:real).
    (real_zpow:real->int->real) (x:real)
    ((int_neg:int->int) ((int_of_num:num->int)1)) =
    (real_inv:real->real) (x:real) [1] by REWRITE_TAC [REAL_ZPOW_NEG; REAL_ZPOW_1];
|miz}));;

let REAL_ZPOW_ZERO = Miz3_inline.prove
 (`!n. &0 zpow n = if n = &0 then &1 else &0`,
  ("@binding:int.ml:2678:4:REAL_ZPOW_ZERO:0", {miz|!(n:int).
    (real_zpow:real->int->real) ((real_of_num:num->real)0) (n:int) =
    (if (n:int) = (int_of_num:num->int)0
     then (real_of_num:num->real)1
     else (real_of_num:num->real)0) [1]
proof
  !(n:num).
      (real_inv:real->real)
      (if (n:num) = 0
       then (real_of_num:num->real)1
       else (real_of_num:num->real)0) =
      (if (n:num) = 0
       then (real_of_num:num->real)1
       else (real_of_num:num->real)0) [2]
    by MESON_TAC [REAL_INV_0; REAL_INV_1];
  (!(n:num).
       (real_pow:real->num->real) ((real_of_num:num->real)0) (n:num) =
       (if (int_of_num:num->int)(n:num) = (int_of_num:num->int)0
        then (real_of_num:num->real)1
        else (real_of_num:num->real)0)) /\
  (!(n:num).
       (real_inv:real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)0) (n:num)) =
       (if (int_neg:int->int) ((int_of_num:num->int)(n:num)) =
           (int_of_num:num->int)0
        then (real_of_num:num->real)1
        else (real_of_num:num->real)0)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_POW_ZERO; INT_NEG_EQ_0; INT_OF_NUM_EQ]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_INT_CASES; REAL_ZPOW_NEG; REAL_ZPOW_NUM]),3;
|miz}));;

let REAL_ZPOW_POW = Miz3_inline.prove
 (`(!(x:real) n. x zpow (&n) = x pow n) /\
   (!(x:real) n. x zpow (-- &n) = inv(x pow n))`,
  ("@binding:int.ml:2684:4:REAL_ZPOW_POW:0", {miz|(!(x:real) (n:num).
     (real_zpow:real->int->real) (x:real)
     ((int_of_num:num->int)(n:num)) =
     (real_pow:real->num->real) (x:real) (n:num)) /\
(!(x:real) (n:num).
     (real_zpow:real->int->real) (x:real)
     ((int_neg:int->int) ((int_of_num:num->int)(n:num))) =
     (real_inv:real->real)
     ((real_pow:real->num->real) (x:real) (n:num))) [1] by REWRITE_TAC [REAL_ZPOW_NEG; REAL_ZPOW_NUM];
|miz}));;

let REAL_INV_ZPOW = Miz3_inline.prove
 (`!(x:real) n. inv(x zpow n) = inv(x) zpow n`,
  ("@binding:int.ml:2689:4:REAL_INV_ZPOW:0", {miz|!(x:real) (n:int).
    (real_inv:real->real)
    ((real_zpow:real->int->real) (x:real) (n:int)) =
    (real_zpow:real->int->real) ((real_inv:real->real) (x:real))
    (n:int) [1]
proof
  !(x:real).
      (!(n:num).
           (real_inv:real->real)
           ((real_pow:real->num->real) (x:real) (n:num)) =
           (real_pow:real->num->real) ((real_inv:real->real) (x:real))
           (n:num)) /\
      (!(n:num).
           (real_inv:real->real)
           ((real_inv:real->real)
           ((real_pow:real->num->real) (x:real) (n:num))) =
           (real_inv:real->real)
           ((real_pow:real->num->real) ((real_inv:real->real) (x:real))
           (n:num))) [2] by REWRITE_TAC [REAL_INV_POW; REAL_INV_INV];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_INT_CASES; REAL_ZPOW_POW]),2;
|miz}));;

let REAL_ZPOW_INV = Miz3_inline.prove
 (`!(x:real) n. inv x zpow n = inv(x zpow n)`,
  ("@binding:int.ml:2694:4:REAL_ZPOW_INV:0", {miz|!(x:real) (n:int).
    (real_zpow:real->int->real) ((real_inv:real->real) (x:real))
    (n:int) =
    (real_inv:real->real)
    ((real_zpow:real->int->real) (x:real) (n:int)) [1] by REWRITE_TAC [REAL_INV_ZPOW];
|miz}));;

let REAL_ZPOW_ZPOW = Miz3_inline.prove
 (`!(x:real) m n. (x zpow m) zpow n = x zpow (m * n)`,
  ("@binding:int.ml:2698:4:REAL_ZPOW_ZPOW:0", {miz|!(x:real) (m:int) (n:int).
    (real_zpow:real->int->real)
    ((real_zpow:real->int->real) (x:real) (m:int))
    (n:int) =
    (real_zpow:real->int->real) (x:real)
    ((int_mul:int->int->int) (m:int) (n:int)) [1]
proof
  !(x:real).
      (!(n:num).
           (!(n':num).
                (real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (n:num))
                (n':num) =
                (real_pow:real->num->real) (x:real)
                ((n:num) * (n':num))) /\
           (!(n':num).
                (real_pow:real->num->real)
                ((real_pow:real->num->real)
                 ((real_inv:real->real) (x:real))
                (n:num))
                (n':num) =
                (real_pow:real->num->real)
                ((real_inv:real->real) (x:real))
                ((n:num) * (n':num)))) /\
      (!(n:num).
           (!(n':num).
                (real_pow:real->num->real)
                ((real_pow:real->num->real)
                 ((real_inv:real->real) (x:real))
                (n:num))
                (n':num) =
                (real_pow:real->num->real)
                ((real_inv:real->real) (x:real))
                ((n:num) * (n':num))) /\
           (!(n':num).
                (real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (n:num))
                (n':num) =
                (real_pow:real->num->real) (x:real)
                ((n:num) * (n':num)))) [2] by REWRITE_TAC [REAL_POW_POW];
  !(x:real).
      (!(n:num).
           (!(n':num).
                (real_zpow:real->int->real)
                ((real_zpow:real->int->real) (x:real)
                ((int_of_num:num->int)(n:num)))
                ((int_of_num:num->int)(n':num)) =
                (real_zpow:real->int->real) (x:real)
                ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
                ((int_of_num:num->int)(n':num)))) /\
           (!(n':num).
                (real_zpow:real->int->real)
                ((real_zpow:real->int->real) (x:real)
                ((int_of_num:num->int)(n:num)))
                ((int_neg:int->int) ((int_of_num:num->int)(n':num))) =
                (real_zpow:real->int->real) (x:real)
                ((int_neg:int->int)
                ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
                ((int_of_num:num->int)(n':num)))))) /\
      (!(n:num).
           (!(n':num).
                (real_zpow:real->int->real)
                ((real_zpow:real->int->real) (x:real)
                ((int_neg:int->int) ((int_of_num:num->int)(n:num))))
                ((int_of_num:num->int)(n':num)) =
                (real_zpow:real->int->real) (x:real)
                ((int_neg:int->int)
                ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
                ((int_of_num:num->int)(n':num))))) /\
           (!(n':num).
                (real_zpow:real->int->real)
                ((real_zpow:real->int->real) (x:real)
                ((int_neg:int->int) ((int_of_num:num->int)(n:num))))
                ((int_neg:int->int) ((int_of_num:num->int)(n':num))) =
                (real_zpow:real->int->real) (x:real)
                ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
                ((int_of_num:num->int)(n':num))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ZPOW_POW; REAL_INV_POW; INT_OF_NUM_MUL; REAL_INV_INV]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_INT_CASES; INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG]),3;
|miz}));;

let REAL_ZPOW_MUL = Miz3_inline.prove
 (`!(x:real) (y:real) n. (x * y) zpow n = x zpow n * y zpow n`,
  ("@binding:int.ml:2704:4:REAL_ZPOW_MUL:0", {miz|!(x:real) (y:real) (n:int).
    (real_zpow:real->int->real)
    ((real_mul:real->real->real) (x:real) (y:real))
    (n:int) =
    (real_mul:real->real->real)
    ((real_zpow:real->int->real) (x:real) (n:int))
    ((real_zpow:real->int->real) (y:real) (n:int)) [1] by REWRITE_TAC [FORALL_INT_CASES; REAL_ZPOW_POW; REAL_POW_MUL; REAL_INV_MUL];
|miz}));;

let REAL_ZPOW_DIV = Miz3_inline.prove
 (`!(x:real) (y:real) n. (x / y) zpow n = x zpow n / y zpow n`,
  ("@binding:int.ml:2708:4:REAL_ZPOW_DIV:0", {miz|!(x:real) (y:real) (n:int).
    (real_zpow:real->int->real)
    ((real_div:real->real->real) (x:real) (y:real))
    (n:int) =
    (real_div:real->real->real)
    ((real_zpow:real->int->real) (x:real) (n:int))
    ((real_zpow:real->int->real) (y:real) (n:int)) [1] by REWRITE_TAC [real_div; REAL_INV_ZPOW; REAL_ZPOW_MUL];
|miz}));;

let REAL_ZPOW_ADD = Miz3_inline.prove
 (`!(x:real) m n.
        ~(x = &0) ==> x zpow (m + n) = x zpow m * x zpow n`,
  ("@binding:int.ml:2712:4:REAL_ZPOW_ADD:0", {miz|!(x:real) (m:int) (n:int).
    ~((x:real) = (real_of_num:num->real)0)
    ==> (real_zpow:real->int->real) (x:real)
        ((int_add:int->int->int) (m:int) (n:int)) =
        (real_mul:real->real->real)
        ((real_zpow:real->int->real) (x:real) (m:int))
        ((real_zpow:real->int->real) (x:real) (n:int)) [1]
proof
  !(x:real).
      (!(n:num) (n':num).
           ~((x:real) = (real_of_num:num->real)0)
           ==> (real_zpow:real->int->real) (x:real)
               ((int_add:int->int->int) ((int_of_num:num->int)(n:num))
               ((int_neg:int->int) ((int_of_num:num->int)(n':num)))) =
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (n:num))
               ((real_inv:real->real)
               ((real_pow:real->num->real) (x:real) (n':num)))) /\
      (!(n:num) (n':num).
           ~((x:real) = (real_of_num:num->real)0)
           ==> (real_zpow:real->int->real) (x:real)
               ((int_add:int->int->int)
                ((int_neg:int->int) ((int_of_num:num->int)(n:num)))
               ((int_of_num:num->int)(n':num))) =
               (real_mul:real->real->real)
               ((real_inv:real->real)
               ((real_pow:real->num->real) (x:real) (n:num)))
               ((real_pow:real->num->real) (x:real) (n':num))) [2]
  proof
    let x be real;
    ~((x:real) = (real_of_num:num->real)0)
    ==> (!(n':num) (n:num).
             (real_zpow:real->int->real) (x:real)
             ((int_add:int->int->int)
              ((int_neg:int->int) ((int_of_num:num->int)(n':num)))
             ((int_of_num:num->int)(n:num))) =
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) (x:real) (n':num)))
             ((real_pow:real->num->real) (x:real) (n:num))) [3]
    proof
      assume ~((x:real) = (real_of_num:num->real)0) [4];
      !(n:num) (n':num).
          ((real_zpow:real->int->real) (x:real)
           ((int_add:int->int->int)
            ((int_neg:int->int) ((int_of_num:num->int)(n':num)))
           ((int_of_num:num->int)(n:num))) =
           (real_mul:real->real->real)
           ((real_inv:real->real)
           ((real_pow:real->num->real) (x:real) (n':num)))
           ((real_pow:real->num->real) (x:real) (n:num))) =
          (real_zpow:real->int->real) (x:real)
          ((int_add:int->int->int)
           ((int_neg:int->int) ((int_of_num:num->int)(n:num)))
          ((int_of_num:num->int)(n':num))) =
          (real_mul:real->real->real)
          ((real_inv:real->real)
          ((real_pow:real->num->real) (x:real) (n:num)))
          ((real_pow:real->num->real) (x:real) (n':num)) [5]
      proof
        let n n' be num;
        ((real_zpow:real->int->real) (x:real)
         ((int_add:int->int->int)
          ((int_neg:int->int) ((int_of_num:num->int)(n:num)))
         ((int_of_num:num->int)(n':num))) =
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (n':num))
         ((real_inv:real->real)
         ((real_pow:real->num->real) (x:real) (n:num)))) =
        (real_zpow:real->int->real) (x:real)
        ((int_add:int->int->int)
         ((int_neg:int->int) ((int_of_num:num->int)(n:num)))
        ((int_of_num:num->int)(n':num))) =
        (real_mul:real->real->real)
        ((real_inv:real->real)
        ((real_pow:real->num->real) (x:real) (n:num)))
        ((real_pow:real->num->real) (x:real) (n':num)) [6]
          by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [REAL_MUL_AC]),4;
        ((real_zpow:real->int->real) (x:real)
         ((int_neg:int->int)
         ((int_add:int->int->int)
          ((int_neg:int->int) ((int_of_num:num->int)(n':num)))
         ((int_of_num:num->int)(n:num)))) =
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (n':num))
         ((real_inv:real->real)
         ((real_pow:real->num->real) (x:real) (n:num)))) =
        (real_zpow:real->int->real) (x:real)
        ((int_add:int->int->int)
         ((int_neg:int->int) ((int_of_num:num->int)(n:num)))
        ((int_of_num:num->int)(n':num))) =
        (real_mul:real->real->real)
        ((real_inv:real->real)
        ((real_pow:real->num->real) (x:real) (n:num)))
        ((real_pow:real->num->real) (x:real) (n':num)) [7]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_ARITH (parse_term "--(--x + y):int = --y + x")]),4,6;
        ((real_inv:real->real)
         ((real_zpow:real->int->real) (x:real)
         ((int_add:int->int->int)
          ((int_neg:int->int) ((int_of_num:num->int)(n':num)))
         ((int_of_num:num->int)(n:num)))) =
         (real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_inv:real->real)
          ((real_pow:real->num->real) (x:real) (n':num)))
         ((real_pow:real->num->real) (x:real) (n:num)))) =
        (real_zpow:real->int->real) (x:real)
        ((int_add:int->int->int)
         ((int_neg:int->int) ((int_of_num:num->int)(n:num)))
        ((int_of_num:num->int)(n':num))) =
        (real_mul:real->real->real)
        ((real_inv:real->real)
        ((real_pow:real->num->real) (x:real) (n:num)))
        ((real_pow:real->num->real) (x:real) (n':num)) [8]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_INV_MUL; REAL_INV_INV; GSYM REAL_ZPOW_NEG]),4,7;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_EQ_INV2]),4,8;
      !(n':num) (n:num).
          ((real_zpow:real->int->real) (x:real)
           ((int_add:int->int->int)
            ((int_neg:int->int) ((int_of_num:num->int)(n':num)))
           ((int_of_num:num->int)(n:num))) =
           (real_mul:real->real->real)
           ((real_inv:real->real)
           ((real_pow:real->num->real) (x:real) (n':num)))
           ((real_pow:real->num->real) (x:real) (n:num))) =
          (real_zpow:real->int->real) (x:real)
          ((int_add:int->int->int)
           ((int_neg:int->int) ((int_of_num:num->int)(n:num)))
          ((int_of_num:num->int)(n':num))) =
          (real_mul:real->real->real)
          ((real_inv:real->real)
          ((real_pow:real->num->real) (x:real) (n:num)))
          ((real_pow:real->num->real) (x:real) (n':num)) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),4,5;
      !(n:num) (p:num).
          (n:num) <= (p:num)
          ==> (real_zpow:real->int->real) (x:real)
              ((int_add:int->int->int)
               ((int_neg:int->int) ((int_of_num:num->int)(n:num)))
              ((int_of_num:num->int)(p:num))) =
              (real_mul:real->real->real)
              ((real_inv:real->real)
              ((real_pow:real->num->real) (x:real) (n:num)))
              ((real_pow:real->num->real) (x:real) (p:num)) [10]
      proof
        let n p be num;
        !(d:num).
            (p:num) = (n:num) + (d:num)
            ==> (real_pow:real->num->real) (x:real) (d:num) =
                (real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_pow:real->num->real) (x:real) (n:num)))
                ((real_pow:real->num->real) (x:real) (n:num)))
                ((real_pow:real->num->real) (x:real) (d:num)) [11]
          by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [REAL_MUL_LINV; REAL_POW_EQ_0; REAL_MUL_LID]),4;
        !(d:num).
            (p:num) = (n:num) + (d:num)
            ==> (real_zpow:real->int->real) (x:real)
                ((int_of_num:num->int)(d:num)) =
                (real_mul:real->real->real)
                ((real_inv:real->real)
                ((real_pow:real->num->real) (x:real) (n:num)))
                ((real_pow:real->num->real) (x:real)
                ((n:num) + (d:num))) [12]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_POW_ADD; REAL_ZPOW_NUM; REAL_MUL_ASSOC]),4,11;
        !(d:num).
            (p:num) = (n:num) + (d:num)
            ==> (real_zpow:real->int->real) (x:real)
                ((int_add:int->int->int)
                 ((int_neg:int->int) ((int_of_num:num->int)(n:num)))
                ((int_of_num:num->int)(p:num))) =
                (real_mul:real->real->real)
                ((real_inv:real->real)
                ((real_pow:real->num->real) (x:real) (n:num)))
                ((real_pow:real->num->real) (x:real) (p:num)) [13]
          by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [GSYM INT_OF_NUM_ADD; ARITH_RULE (parse_term "--n + (n + m):int = m")]),4,12;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE_EXISTS; LEFT_IMP_EXISTS_THM]),4,13;
      !(n':num) (n:num).
          (n':num) <= (n:num)
          ==> (real_zpow:real->int->real) (x:real)
              ((int_add:int->int->int)
               ((int_neg:int->int) ((int_of_num:num->int)(n':num)))
              ((int_of_num:num->int)(n:num))) =
              (real_mul:real->real->real)
              ((real_inv:real->real)
              ((real_pow:real->num->real) (x:real) (n':num)))
              ((real_pow:real->num->real) (x:real) (n:num)) [14]
        by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "n:num"; parse_term "p:num"]),4,10;
      (!(n':num) (n:num).
           ((real_zpow:real->int->real) (x:real)
            ((int_add:int->int->int)
             ((int_neg:int->int) ((int_of_num:num->int)(n':num)))
            ((int_of_num:num->int)(n:num))) =
            (real_mul:real->real->real)
            ((real_inv:real->real)
            ((real_pow:real->num->real) (x:real) (n':num)))
            ((real_pow:real->num->real) (x:real) (n:num))) =
           (real_zpow:real->int->real) (x:real)
           ((int_add:int->int->int)
            ((int_neg:int->int) ((int_of_num:num->int)(n:num)))
           ((int_of_num:num->int)(n':num))) =
           (real_mul:real->real->real)
           ((real_inv:real->real)
           ((real_pow:real->num->real) (x:real) (n:num)))
           ((real_pow:real->num->real) (x:real) (n':num))) /\
      (!(n':num) (n:num).
           (n':num) <= (n:num)
           ==> (real_zpow:real->int->real) (x:real)
               ((int_add:int->int->int)
                ((int_neg:int->int) ((int_of_num:num->int)(n':num)))
               ((int_of_num:num->int)(n:num))) =
               (real_mul:real->real->real)
               ((real_inv:real->real)
               ((real_pow:real->num->real) (x:real) (n':num)))
               ((real_pow:real->num->real) (x:real) (n:num))) [15]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,9,14;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC WLOG_LE),4,15;
    (!(n':num) (n:num).
         ~((x:real) = (real_of_num:num->real)0)
         ==> (real_zpow:real->int->real) (x:real)
             ((int_add:int->int->int)
              ((int_neg:int->int) ((int_of_num:num->int)(n':num)))
             ((int_of_num:num->int)(n:num))) =
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) (x:real) (n':num)))
             ((real_pow:real->num->real) (x:real) (n:num))) /\
    (!(n:num) (n':num).
         ~((x:real) = (real_of_num:num->real)0)
         ==> (real_zpow:real->int->real) (x:real)
             ((int_add:int->int->int)
              ((int_neg:int->int) ((int_of_num:num->int)(n:num)))
             ((int_of_num:num->int)(n':num))) =
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) (x:real) (n:num)))
             ((real_pow:real->num->real) (x:real) (n':num))) [16]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),3;
    (!(n':num) (n:num).
         ~((x:real) = (real_of_num:num->real)0)
         ==> (real_zpow:real->int->real) (x:real)
             ((int_add:int->int->int) ((int_of_num:num->int)(n:num))
             ((int_neg:int->int) ((int_of_num:num->int)(n':num)))) =
             (real_mul:real->real->real)
             ((real_pow:real->num->real) (x:real) (n:num))
             ((real_inv:real->real)
             ((real_pow:real->num->real) (x:real) (n':num)))) /\
    (!(n:num) (n':num).
         ~((x:real) = (real_of_num:num->real)0)
         ==> (real_zpow:real->int->real) (x:real)
             ((int_add:int->int->int)
              ((int_neg:int->int) ((int_of_num:num->int)(n:num)))
             ((int_of_num:num->int)(n':num))) =
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) (x:real) (n:num)))
             ((real_pow:real->num->real) (x:real) (n':num))) [17]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [REAL_MUL_SYM; INT_ADD_SYM]),16;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SWAP_FORALL_THM]),17;
  !(x:real).
      (!(n:num).
           (!(n':num).
                ~((x:real) = (real_of_num:num->real)0)
                ==> (real_zpow:real->int->real) (x:real)
                    ((int_of_num:num->int)((n:num) + (n':num))) =
                    (real_mul:real->real->real)
                    ((real_zpow:real->int->real) (x:real)
                    ((int_of_num:num->int)(n:num)))
                    ((real_zpow:real->int->real) (x:real)
                    ((int_of_num:num->int)(n':num)))) /\
           (!(n':num).
                ~((x:real) = (real_of_num:num->real)0)
                ==> (real_zpow:real->int->real) (x:real)
                    ((int_add:int->int->int)
                     ((int_of_num:num->int)(n:num))
                    ((int_neg:int->int)
                    ((int_of_num:num->int)(n':num)))) =
                    (real_mul:real->real->real)
                    ((real_zpow:real->int->real) (x:real)
                    ((int_of_num:num->int)(n:num)))
                    ((real_zpow:real->int->real) (x:real)
                    ((int_neg:int->int)
                    ((int_of_num:num->int)(n':num)))))) /\
      (!(n:num).
           (!(n':num).
                ~((x:real) = (real_of_num:num->real)0)
                ==> (real_zpow:real->int->real) (x:real)
                    ((int_add:int->int->int)
                     ((int_neg:int->int)
                     ((int_of_num:num->int)(n:num)))
                    ((int_of_num:num->int)(n':num))) =
                    (real_mul:real->real->real)
                    ((real_zpow:real->int->real) (x:real)
                    ((int_neg:int->int) ((int_of_num:num->int)(n:num))))
                    ((real_zpow:real->int->real) (x:real)
                    ((int_of_num:num->int)(n':num)))) /\
           (!(n':num).
                ~((x:real) = (real_of_num:num->real)0)
                ==> (real_zpow:real->int->real) (x:real)
                    ((int_neg:int->int)
                    ((int_of_num:num->int)((n:num) + (n':num)))) =
                    (real_mul:real->real->real)
                    ((real_zpow:real->int->real) (x:real)
                    ((int_neg:int->int) ((int_of_num:num->int)(n:num))))
                    ((real_zpow:real->int->real) (x:real)
                    ((int_neg:int->int)
                    ((int_of_num:num->int)(n':num)))))) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ZPOW_POW; REAL_POW_ADD; REAL_INV_MUL]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_INT_CASES; GSYM INT_NEG_ADD; INT_OF_NUM_ADD]),18;
|miz}));;

let REAL_ZPOW_SUB = Miz3_inline.prove
 (`!(x:real) m n.
        ~(x = &0) ==> x zpow (m - n) = x zpow m / x zpow n`,
  ("@binding:int.ml:2733:4:REAL_ZPOW_SUB:0", {miz|!(x:real) (m:int) (n:int).
    ~((x:real) = (real_of_num:num->real)0)
    ==> (real_zpow:real->int->real) (x:real)
        ((int_sub:int->int->int) (m:int) (n:int)) =
        (real_div:real->real->real)
        ((real_zpow:real->int->real) (x:real) (m:int))
        ((real_zpow:real->int->real) (x:real) (n:int)) [1] by SIMP_TAC [INT_SUB; REAL_ZPOW_ADD; REAL_ZPOW_NEG; real_div];
|miz}));;

let REAL_ZPOW_LE = Miz3_inline.prove
 (`!x n. &0 <= x ==> &0 <= x zpow n`,
  ("@binding:int.ml:2738:4:REAL_ZPOW_LE:0", {miz|!(x:real) (n:int).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_zpow:real->int->real) (x:real) (n:int)) [1] by SIMP_TAC [FORALL_INT_CASES; REAL_ZPOW_POW; REAL_LE_INV_EQ; REAL_POW_LE];
|miz}));;

let REAL_ZPOW_LT = Miz3_inline.prove
 (`!x n. &0 < x ==> &0 < x zpow n`,
  ("@binding:int.ml:2742:4:REAL_ZPOW_LT:0", {miz|!(x:real) (n:int).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_zpow:real->int->real) (x:real) (n:int)) [1] by SIMP_TAC [FORALL_INT_CASES; REAL_ZPOW_POW; REAL_LT_INV_EQ; REAL_POW_LT];
|miz}));;

let REAL_ZPOW_EQ_0 = Miz3_inline.prove
 (`!x n. x zpow n = &0 <=> x = &0 /\ ~(n = &0)`,
  ("@binding:int.ml:2746:4:REAL_ZPOW_EQ_0:0", {miz|!(x:real) (n:int).
    ((real_zpow:real->int->real) (x:real) (n:int) =
     (real_of_num:num->real)0) =
    ((x:real) = (real_of_num:num->real)0 /\
     ~((n:int) = (int_of_num:num->int)0)) [1]
proof
  !(x:real).
      (!(n:num).
           ((real_pow:real->num->real) (x:real) (n:num) =
            (real_of_num:num->real)0) =
           ((x:real) = (real_of_num:num->real)0 /\
            ~((int_of_num:num->int)(n:num) = (int_of_num:num->int)0))) /\
      (!(n:num).
           ((real_pow:real->num->real) (x:real) (n:num) =
            (real_of_num:num->real)0) =
           ((x:real) = (real_of_num:num->real)0 /\
            ~((int_neg:int->int) ((int_of_num:num->int)(n:num)) =
              (int_of_num:num->int)0))) [2]
    by REWRITE_TAC [INT_NEG_EQ_0; REAL_POW_EQ_0; INT_OF_NUM_EQ];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_INT_CASES; REAL_ZPOW_POW; REAL_INV_EQ_0]),2;
|miz}));;

let REAL_ABS_ZPOW = Miz3_inline.prove
 (`!x n. abs(x zpow n) = abs(x) zpow n`,
  ("@binding:int.ml:2751:4:REAL_ABS_ZPOW:0", {miz|!(x:real) (n:int).
    (real_abs:real->real)
    ((real_zpow:real->int->real) (x:real) (n:int)) =
    (real_zpow:real->int->real) ((real_abs:real->real) (x:real))
    (n:int) [1] by REWRITE_TAC [FORALL_INT_CASES; REAL_ZPOW_POW; REAL_ABS_INV; REAL_ABS_POW];
|miz}));;

let REAL_SGN_ZPOW = Miz3_inline.prove
 (`!x n. real_sgn(x zpow n) = real_sgn(x) zpow n`,
  ("@binding:int.ml:2755:4:REAL_SGN_ZPOW:0", {miz|!(x:real) (n:int).
    (real_sgn:real->real)
    ((real_zpow:real->int->real) (x:real) (n:int)) =
    (real_zpow:real->int->real) ((real_sgn:real->real) (x:real))
    (n:int) [1]
proof
  !(x:real) (n:num).
      (real_sgn:real->real)
      ((real_inv:real->real)
      ((real_pow:real->num->real) (x:real) (n:num))) =
      (real_inv:real->real)
      ((real_sgn:real->real)
      ((real_pow:real->num->real) (x:real) (n:num))) [2]
    by REWRITE_TAC [REAL_SGN_INV; REAL_INV_SGN];
  !(x:real).
      (!(n:num).
           (real_sgn:real->real)
           ((real_pow:real->num->real) (x:real) (n:num)) =
           (real_pow:real->num->real) ((real_sgn:real->real) (x:real))
           (n:num)) /\
      (!(n:num).
           (real_sgn:real->real)
           ((real_inv:real->real)
           ((real_pow:real->num->real) (x:real) (n:num))) =
           (real_inv:real->real)
           ((real_pow:real->num->real) ((real_sgn:real->real) (x:real))
           (n:num))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_SGN_POW]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_INT_CASES; REAL_ZPOW_POW]),3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Make sure we give priority to N.                                          *)
(* ------------------------------------------------------------------------- *)

prioritize_num();;

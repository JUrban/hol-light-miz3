(* ========================================================================= *)
(* Implementation of Cooper's algorithm via proforma theorems.               *)
(* ========================================================================= *)

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* Basic syntax on integer terms.                                            *)
(* ------------------------------------------------------------------------- *)

let dest_mul = dest_binop `(*)`;;
let dest_add = dest_binop `(+)`;;

(* ------------------------------------------------------------------------- *)
(* Divisibility.                                                             *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("divides",(12,"right"));;

let divides = new_definition
  `a divides b <=> ?x. b = a * x`;;

(* ------------------------------------------------------------------------- *)
(* Trivial lemmas about integers.                                            *)
(* ------------------------------------------------------------------------- *)

let INT_DOWN2 = Miz3_inline.prove
 (`!a b. ?c. !x. x < c ==> x < a /\ x < b`,
  ("@binding:Examples/cooper.ml:27:4:INT_DOWN2:0", {miz|!(a:int) (b:int).
    ?(c:int).
        !(x:int).
            (int_lt:int->int->bool) (x:int) (c:int)
            ==> (int_lt:int->int->bool) (x:int) (a:int) /\
                (int_lt:int->int->bool) (x:int) (b:int) [1] by MESON_TAC [INT_LE_TOTAL; INT_LET_TRANS];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Trivial lemmas about divisibility.                                        *)
(* ------------------------------------------------------------------------- *)

let DIVIDES_ADD = Miz3_inline.prove
 (`!d a b. d divides a /\ d divides b ==> d divides (a + b)`,
  ("@binding:Examples/cooper.ml:35:4:DIVIDES_ADD:0", {miz|!(d:int) (a:int) (b:int).
    (int_divides:int->int->bool) (d:int) (a:int) /\
    (int_divides:int->int->bool) (d:int) (b:int)
    ==> (int_divides:int->int->bool) (d:int)
        ((int_add:int->int->int) (a:int) (b:int)) [1] by MESON_TAC [divides; INT_ADD_LDISTRIB];
|miz}));;

let DIVIDES_SUB = Miz3_inline.prove
 (`!d a b. d divides a /\ d divides b ==> d divides (a - b)`,
  ("@binding:Examples/cooper.ml:39:4:DIVIDES_SUB:0", {miz|!(d:int) (a:int) (b:int).
    (int_divides:int->int->bool) (d:int) (a:int) /\
    (int_divides:int->int->bool) (d:int) (b:int)
    ==> (int_divides:int->int->bool) (d:int)
        ((int_sub:int->int->int) (a:int) (b:int)) [1] by MESON_TAC [divides; INT_SUB_LDISTRIB];
|miz}));;

let DIVIDES_ADD_REVR = Miz3_inline.prove
 (`!d a b. d divides a /\ d divides (a + b) ==> d divides b`,
  ("@binding:Examples/cooper.ml:43:4:DIVIDES_ADD_REVR:0", {miz|!(d:int) (a:int) (b:int).
    (int_divides:int->int->bool) (d:int) (a:int) /\
    (int_divides:int->int->bool) (d:int)
    ((int_add:int->int->int) (a:int) (b:int))
    ==> (int_divides:int->int->bool) (d:int) (b:int) [1] by MESON_TAC [DIVIDES_SUB; INT_ARITH (parse_term "(a + b) - a = b")];
|miz}));;

let DIVIDES_ADD_REVL = Miz3_inline.prove
 (`!d a b. d divides b /\ d divides (a + b) ==> d divides a`,
  ("@binding:Examples/cooper.ml:47:4:DIVIDES_ADD_REVL:0", {miz|!(d:int) (a:int) (b:int).
    (int_divides:int->int->bool) (d:int) (b:int) /\
    (int_divides:int->int->bool) (d:int)
    ((int_add:int->int->int) (a:int) (b:int))
    ==> (int_divides:int->int->bool) (d:int) (a:int) [1] by MESON_TAC [DIVIDES_SUB; INT_ARITH (parse_term "(a + b) - b = a")];
|miz}));;

let DIVIDES_LMUL = Miz3_inline.prove
 (`!d a x. d divides a ==> d divides (x * a)`,
  ("@binding:Examples/cooper.ml:51:4:DIVIDES_LMUL:0", {miz|!(d:int) (a:int) (x:int).
    (int_divides:int->int->bool) (d:int) (a:int)
    ==> (int_divides:int->int->bool) (d:int)
        ((int_mul:int->int->int) (x:int) (a:int)) [1] by ASM_MESON_TAC [divides; INT_ARITH (parse_term "a * b * c = b * a * c")];
|miz}));;

let DIVIDES_RNEG = Miz3_inline.prove
 (`!d a. d divides (--a) <=> d divides a`,
  ("@binding:Examples/cooper.ml:55:4:DIVIDES_RNEG:0", {miz|!(d:int) (a:int).
    (int_divides:int->int->bool) (d:int) ((int_neg:int->int) (a:int)) =
    (int_divides:int->int->bool) (d:int) (a:int) [1]
proof
  !(d:int) (a:int).
      (?(x:int).
           (int_neg:int->int) (a:int) =
           (int_mul:int->int->int) (d:int) (x:int)) =
      (?(x:int). (a:int) = (int_mul:int->int->int) (d:int) (x:int)) [2]
    by MESON_TAC [INT_MUL_RNEG; INT_NEG_NEG];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides]),2;
|miz}));;

let DIVIDES_LNEG = Miz3_inline.prove
 (`!d a. (--d) divides a <=> d divides a`,
  ("@binding:Examples/cooper.ml:59:4:DIVIDES_LNEG:0", {miz|!(d:int) (a:int).
    (int_divides:int->int->bool) ((int_neg:int->int) (d:int)) (a:int) =
    (int_divides:int->int->bool) (d:int) (a:int) [1]
proof
  !(d:int) (a:int).
      (?(x:int).
           (a:int) =
           (int_mul:int->int->int) ((int_neg:int->int) (d:int)) (x:int)) =
      (?(x:int). (a:int) = (int_mul:int->int->int) (d:int) (x:int)) [2]
    by MESON_TAC [INT_MUL_RNEG; INT_MUL_LNEG; INT_NEG_NEG];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More specialized lemmas (see footnotes on p4 and p5).                     *)
(* ------------------------------------------------------------------------- *)

let INT_DOWN_MUL_LT = Miz3_inline.prove
 (`!x y d. &0 < d ==> ?c. x + c * d < y`,
  ("@binding:Examples/cooper.ml:68:4:INT_DOWN_MUL_LT:0", {miz|!(x:int) (y:int) (d:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
    ==> (?(c:int).
             (int_lt:int->int->bool)
             ((int_add:int->int->int) (x:int)
             ((int_mul:int->int->int) (c:int) (d:int)))
             (y:int)) [1] by MESON_TAC
  [INT_ARCH;
  INT_LT_REFL;
  INT_ARITH (parse_term "x - y < c * d <=> x + --c * d < y")];
|miz}));;

let INT_MOD_LEMMA = Miz3_inline.prove
 (`!d x. &0 < d ==> ?c. &1 <= x + c * d /\ x + c * d <= d`,
  ("@binding:Examples/cooper.ml:73:4:INT_MOD_LEMMA:0", {miz|!(d:int) (x:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
    ==> (?(c:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1)
             ((int_add:int->int->int) (x:int)
             ((int_mul:int->int->int) (c:int) (d:int))) /\
             (int_le:int->int->bool)
             ((int_add:int->int->int) (x:int)
             ((int_mul:int->int->int) (c:int) (d:int)))
             (d:int)) [1]
proof
  !(x:int) (d:int).
      (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
      ==> (?(c:int).
               (int_le:int->int->bool) ((int_of_num:num->int)1)
               ((int_add:int->int->int) (x:int)
               ((int_mul:int->int->int) (c:int) (d:int))) /\
               (int_le:int->int->bool)
               ((int_add:int->int->int) (x:int)
               ((int_mul:int->int->int) (c:int) (d:int)))
               (d:int)) [2]
  proof
    let x d be int;
    assume (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int) [3];
    !(c0:int).
        (int_lt:int->int->bool)
        ((int_add:int->int->int) (x:int)
        ((int_mul:int->int->int) (c0:int) (d:int)))
        ((int_of_num:num->int)0)
        ==> (?(c:int).
                 (int_le:int->int->bool) ((int_of_num:num->int)1)
                 ((int_add:int->int->int) (x:int)
                 ((int_mul:int->int->int) (c:int) (d:int))) /\
                 (int_le:int->int->bool)
                 ((int_add:int->int->int) (x:int)
                 ((int_mul:int->int->int) (c:int) (d:int)))
                 (d:int)) [4]
    proof
      let c0 be int;
      assume (int_lt:int->int->bool)
             ((int_add:int->int->int) (x:int)
             ((int_mul:int->int->int) (c0:int) (d:int)))
             ((int_of_num:num->int)0) [5];
      ?(c1:int).
          (int_lt:int->int->bool)
          ((int_neg:int->int)
          ((int_add:int->int->int) (x:int)
          ((int_mul:int->int->int) (c0:int) (d:int))))
          ((int_mul:int->int->int) (c1:int) (d:int)) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [INT_ARCH; INT_ARITH (parse_term "&0 < d ==> ~(d = &0)")]),3,5;
      !(c1:int).
          (int_lt:int->int->bool)
          ((int_neg:int->int)
          ((int_add:int->int->int) (x:int)
          ((int_mul:int->int->int) (c0:int) (d:int))))
          ((int_mul:int->int->int) (c1:int) (d:int))
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (c1:int) /\
              (int_lt:int->int->bool)
              ((int_neg:int->int)
              ((int_add:int->int->int) (x:int)
              ((int_mul:int->int->int) (c0:int) (d:int))))
              ((int_mul:int->int->int) (c1:int) (d:int)) [7]
      proof
        let c1 be int;
        ((int_lt:int->int->bool) ((int_of_num:num->int)0)
         ((int_neg:int->int) (c1:int))
         ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
             ((int_neg:int->int)
             ((int_mul:int->int->int) (c1:int) (d:int)))) /\
        (int_lt:int->int->bool)
        ((int_add:int->int->int) (x:int)
        ((int_mul:int->int->int) (c0:int) (d:int)))
        ((int_of_num:num->int)0) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [GSYM INT_MUL_LNEG; INT_LT_MUL]),3,5;
        (int_lt:int->int->bool)
        ((int_neg:int->int)
        ((int_add:int->int->int) (x:int)
        ((int_mul:int->int->int) (c0:int) (d:int))))
        ((int_mul:int->int->int) (c1:int) (d:int))
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (c1:int) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (INT_ARITH
     (parse_term
        "(&0 < --c1 ==> &0 < --cd) /\\ xcod < &0\n       ==> --xcod < cd ==> &0 <= c1"))),3,5,8;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC []),3,5,9;
      (?(c1:int).
           (int_lt:int->int->bool)
           ((int_neg:int->int)
           ((int_add:int->int->int) (x:int)
           ((int_mul:int->int->int) (c0:int) (d:int))))
           ((int_mul:int->int->int) (c1:int) (d:int)))
      ==> (?(c1:int).
               (int_le:int->int->bool) ((int_of_num:num->int)0)
               (c1:int) /\
               (int_lt:int->int->bool)
               ((int_neg:int->int)
               ((int_add:int->int->int) (x:int)
               ((int_mul:int->int->int) (c0:int) (d:int))))
               ((int_mul:int->int->int) (c1:int) (d:int))) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),3,5,7;
      ?(c1:int).
          (int_le:int->int->bool) ((int_of_num:num->int)0) (c1:int) /\
          (int_lt:int->int->bool)
          ((int_neg:int->int)
          ((int_add:int->int->int) (x:int)
          ((int_mul:int->int->int) (c0:int) (d:int))))
          ((int_mul:int->int->int) (c1:int) (d:int)) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "?c1. --(x + c0 * d) < c1 * d") MP_TAC),3,5,6,10;
      !(n:num).
          (!(m:num).
               (m:num) < (n:num)
               ==> ~(int_le:int->int->bool) ((int_of_num:num->int)1)
                    ((int_add:int->int->int) (x:int)
                    ((int_mul:int->int->int)
                     ((int_add:int->int->int) (c0:int)
                     ((int_of_num:num->int)(m:num)))
                    (d:int))))
          ==> (int_le:int->int->bool) ((int_of_num:num->int)1)
              ((int_add:int->int->int) (x:int)
              ((int_mul:int->int->int)
               ((int_add:int->int->int) (c0:int)
               ((int_of_num:num->int)(n:num)))
              (d:int)))
          ==> (?(c:int).
                   ~((int_le:int->int->bool) ((int_of_num:num->int)1)
                     ((int_add:int->int->int) (x:int)
                     ((int_mul:int->int->int) (c:int) (d:int)))
                     ==> ~(int_le:int->int->bool)
                          ((int_add:int->int->int) (x:int)
                          ((int_mul:int->int->int) (c:int) (d:int)))
                          (d:int))) [12]
      proof
        let n be num;
        assume !(m:num).
                   (m:num) < (n:num)
                   ==> ~(int_le:int->int->bool)
                        ((int_of_num:num->int)1)
                        ((int_add:int->int->int) (x:int)
                        ((int_mul:int->int->int)
                         ((int_add:int->int->int) (c0:int)
                         ((int_of_num:num->int)(m:num)))
                        (d:int))) [13];
        assume (int_le:int->int->bool) ((int_of_num:num->int)1)
               ((int_add:int->int->int) (x:int)
               ((int_mul:int->int->int)
                ((int_add:int->int->int) (c0:int)
                ((int_of_num:num->int)(n:num)))
               (d:int))) [14];
        (int_lt:int->int->bool)
        ((int_add:int->int->int) (x:int)
        ((int_mul:int->int->int) (c0:int) (d:int)))
        ((int_of_num:num->int)0) /\
        (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)1)
            ((int_add:int->int->int) (x:int)
            ((int_mul:int->int->int) (c0:int) (d:int)))
        ==> (int_le:int->int->bool)
            ((int_add:int->int->int) (x:int)
            ((int_mul:int->int->int) (c0:int) (d:int)))
            (d:int) [15] by INT_ARITH_TAC;
        (int_le:int->int->bool) ((int_of_num:num->int)1)
        ((int_add:int->int->int) (x:int)
        ((int_mul:int->int->int) (c0:int) (d:int)))
        ==> (int_le:int->int->bool)
            ((int_add:int->int->int) (x:int)
            ((int_mul:int->int->int) (c0:int) (d:int)))
            (d:int) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),3,5,15;
        (int_le:int->int->bool) ((int_of_num:num->int)1)
        ((int_add:int->int->int) (x:int)
        ((int_mul:int->int->int)
         ((int_add:int->int->int) (c0:int) ((int_of_num:num->int)0))
        (d:int)))
        ==> (0 - 1 < 0
             ==> ~(int_le:int->int->bool) ((int_of_num:num->int)1)
                  ((int_add:int->int->int) (x:int)
                  ((int_mul:int->int->int)
                   ((int_add:int->int->int) (c0:int)
                   ((int_of_num:num->int)(0 - 1)))
                  (d:int))))
        ==> (int_le:int->int->bool)
            ((int_add:int->int->int) (x:int)
            ((int_mul:int->int->int)
             ((int_add:int->int->int) (c0:int)
             ((int_of_num:num->int)0))
            (d:int)))
            (d:int) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUB_0; LT_REFL; INT_ADD_RID]),3,5,16;
        !(n:num).
            ((int_le:int->int->bool) ((int_of_num:num->int)1)
             ((int_add:int->int->int) (x:int)
             ((int_mul:int->int->int)
              ((int_add:int->int->int) (c0:int)
              ((int_of_num:num->int)(n:num)))
             (d:int)))
             ==> ((n:num) - 1 < (n:num)
                  ==> ~(int_le:int->int->bool) ((int_of_num:num->int)1)
                       ((int_add:int->int->int) (x:int)
                       ((int_mul:int->int->int)
                        ((int_add:int->int->int) (c0:int)
                        ((int_of_num:num->int)((n:num) - 1)))
                       (d:int))))
             ==> (int_le:int->int->bool)
                 ((int_add:int->int->int) (x:int)
                 ((int_mul:int->int->int)
                  ((int_add:int->int->int) (c0:int)
                  ((int_of_num:num->int)(n:num)))
                 (d:int)))
                 (d:int))
            ==> (int_le:int->int->bool) ((int_of_num:num->int)1)
                ((int_add:int->int->int) (x:int)
                ((int_mul:int->int->int)
                 ((int_add:int->int->int) (c0:int)
                 ((int_of_num:num->int)((SUC:num->num) (n:num))))
                (d:int)))
            ==> ((SUC:num->num) (n:num) - 1 < (SUC:num->num) (n:num)
                 ==> ~(int_le:int->int->bool) ((int_of_num:num->int)1)
                      ((int_add:int->int->int) (x:int)
                      ((int_mul:int->int->int)
                       ((int_add:int->int->int) (c0:int)
                       ((int_of_num:num->int)((SUC:num->num) (n:num) -
                                              1)))
                      (d:int))))
            ==> (int_le:int->int->bool)
                ((int_add:int->int->int) (x:int)
                ((int_mul:int->int->int)
                 ((int_add:int->int->int) (c0:int)
                 ((int_of_num:num->int)((SUC:num->num) (n:num))))
                (d:int)))
                (d:int) [18]
        proof
          let n be num;
          assume (int_le:int->int->bool) ((int_of_num:num->int)1)
                 ((int_add:int->int->int) (x:int)
                 ((int_mul:int->int->int)
                  ((int_add:int->int->int) (c0:int)
                  ((int_of_num:num->int)(n:num)))
                 (d:int)))
                 ==> ((n:num) - 1 < (n:num)
                      ==> ~(int_le:int->int->bool)
                           ((int_of_num:num->int)1)
                           ((int_add:int->int->int) (x:int)
                           ((int_mul:int->int->int)
                            ((int_add:int->int->int) (c0:int)
                            ((int_of_num:num->int)((n:num) - 1)))
                           (d:int))))
                 ==> (int_le:int->int->bool)
                     ((int_add:int->int->int) (x:int)
                     ((int_mul:int->int->int)
                      ((int_add:int->int->int) (c0:int)
                      ((int_of_num:num->int)(n:num)))
                     (d:int)))
                     (d:int) [19];
          (int_le:int->int->bool) ((int_of_num:num->int)1)
          ((int_add:int->int->int) (x:int)
          ((int_mul:int->int->int)
           ((int_add:int->int->int) (c0:int)
           ((int_add:int->int->int) ((int_of_num:num->int)(n:num))
           ((int_of_num:num->int)1)))
          (d:int)))
          ==> ~(int_le:int->int->bool) ((int_of_num:num->int)1)
               ((int_add:int->int->int) (x:int)
               ((int_mul:int->int->int)
                ((int_add:int->int->int) (c0:int)
                ((int_of_num:num->int)(n:num)))
               (d:int)))
          ==> (int_le:int->int->bool)
              ((int_add:int->int->int) (x:int)
              ((int_mul:int->int->int)
               ((int_add:int->int->int) (c0:int)
               ((int_add:int->int->int) ((int_of_num:num->int)(n:num))
               ((int_of_num:num->int)1)))
              (d:int)))
              (d:int) [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (INT_ARITH_TAC),3,5,19;
          (int_le:int->int->bool) ((int_of_num:num->int)1)
          ((int_add:int->int->int) (x:int)
          ((int_mul:int->int->int)
           ((int_add:int->int->int) (c0:int)
           ((int_of_num:num->int)((SUC:num->num) (n:num))))
          (d:int)))
          ==> ((n:num) < (SUC:num->num) (n:num)
               ==> ~(int_le:int->int->bool) ((int_of_num:num->int)1)
                    ((int_add:int->int->int) (x:int)
                    ((int_mul:int->int->int)
                     ((int_add:int->int->int) (c0:int)
                     ((int_of_num:num->int)(n:num)))
                    (d:int))))
          ==> (int_le:int->int->bool)
              ((int_add:int->int->int) (x:int)
              ((int_mul:int->int->int)
               ((int_add:int->int->int) (c0:int)
               ((int_of_num:num->int)((SUC:num->num) (n:num))))
              (d:int)))
              (d:int) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM INT_OF_NUM_SUC; LT]),3,5,19,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "SUC n - 1 = n")]),3,5,19,21;
        !(n:num).
            (int_le:int->int->bool) ((int_of_num:num->int)1)
            ((int_add:int->int->int) (x:int)
            ((int_mul:int->int->int)
             ((int_add:int->int->int) (c0:int)
             ((int_of_num:num->int)(n:num)))
            (d:int)))
            ==> ((n:num) - 1 < (n:num)
                 ==> ~(int_le:int->int->bool) ((int_of_num:num->int)1)
                      ((int_add:int->int->int) (x:int)
                      ((int_mul:int->int->int)
                       ((int_add:int->int->int) (c0:int)
                       ((int_of_num:num->int)((n:num) - 1)))
                      (d:int))))
            ==> (int_le:int->int->bool)
                ((int_add:int->int->int) (x:int)
                ((int_mul:int->int->int)
                 ((int_add:int->int->int) (c0:int)
                 ((int_of_num:num->int)(n:num)))
                (d:int)))
                (d:int) [22]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),3,5,17,18;
        (int_le:int->int->bool) ((int_of_num:num->int)1)
        ((int_add:int->int->int) (x:int)
        ((int_mul:int->int->int)
         ((int_add:int->int->int) (c0:int)
         ((int_of_num:num->int)(n:num)))
        (d:int)))
        ==> ((n:num) - 1 < (n:num)
             ==> ~(int_le:int->int->bool) ((int_of_num:num->int)1)
                  ((int_add:int->int->int) (x:int)
                  ((int_mul:int->int->int)
                   ((int_add:int->int->int) (c0:int)
                   ((int_of_num:num->int)((n:num) - 1)))
                  (d:int))))
        ==> (int_le:int->int->bool)
            ((int_add:int->int->int) (x:int)
            ((int_mul:int->int->int)
             ((int_add:int->int->int) (c0:int)
             ((int_of_num:num->int)(n:num)))
            (d:int)))
            (d:int) [23]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),3,5,22;
        ((n:num) - 1 < (n:num)
         ==> ~(int_le:int->int->bool) ((int_of_num:num->int)1)
              ((int_add:int->int->int) (x:int)
              ((int_mul:int->int->int)
               ((int_add:int->int->int) (c0:int)
               ((int_of_num:num->int)((n:num) - 1)))
              (d:int))))
        ==> (int_le:int->int->bool)
            ((int_add:int->int->int) (x:int)
            ((int_mul:int->int->int)
             ((int_add:int->int->int) (c0:int)
             ((int_of_num:num->int)(n:num)))
            (d:int)))
            (d:int) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "&1 <= x + (c0 + &n) * d")),3,5,14,23;
        (int_le:int->int->bool)
        ((int_add:int->int->int) (x:int)
        ((int_mul:int->int->int)
         ((int_add:int->int->int) (c0:int)
         ((int_of_num:num->int)(n:num)))
        (d:int)))
        (d:int) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n - 1")))),3,5,14,13,24;
        ~((int_le:int->int->bool) ((int_of_num:num->int)1)
          ((int_add:int->int->int) (x:int)
          ((int_mul:int->int->int)
           ((int_add:int->int->int) (c0:int)
           ((int_of_num:num->int)(n:num)))
          (d:int)))
          ==> ~(int_le:int->int->bool)
               ((int_add:int->int->int) (x:int)
               ((int_mul:int->int->int)
                ((int_add:int->int->int) (c0:int)
                ((int_of_num:num->int)(n:num)))
               (d:int)))
               (d:int)) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,14,13,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "c0 + &n")),3,5,14,13,26;
      (?(n:num).
           (int_le:int->int->bool) ((int_of_num:num->int)1)
           ((int_add:int->int->int) (x:int)
           ((int_mul:int->int->int)
            ((int_add:int->int->int) (c0:int)
            ((int_of_num:num->int)(n:num)))
           (d:int))) /\
           (!(m:num).
                (m:num) < (n:num)
                ==> ~(int_le:int->int->bool) ((int_of_num:num->int)1)
                     ((int_add:int->int->int) (x:int)
                     ((int_mul:int->int->int)
                      ((int_add:int->int->int) (c0:int)
                      ((int_of_num:num->int)(m:num)))
                     (d:int)))))
      ==> (?(c:int).
               ~((int_le:int->int->bool) ((int_of_num:num->int)1)
                 ((int_add:int->int->int) (x:int)
                 ((int_mul:int->int->int) (c:int) (d:int)))
                 ==> ~(int_le:int->int->bool)
                      ((int_add:int->int->int) (x:int)
                      ((int_mul:int->int->int) (c:int) (d:int)))
                      (d:int))) [27]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "n:num") STRIP_ASSUME_TAC)),3,5,12;
      (?(n:num).
           (int_lt:int->int->bool)
           ((int_neg:int->int)
           ((int_add:int->int->int) (x:int)
           ((int_mul:int->int->int) (c0:int) (d:int))))
           ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
           (d:int)) /\
           (!(m:num).
                (m:num) < (n:num)
                ==> ~(int_lt:int->int->bool)
                     ((int_neg:int->int)
                     ((int_add:int->int->int) (x:int)
                     ((int_mul:int->int->int) (c0:int) (d:int))))
                     ((int_mul:int->int->int)
                      ((int_of_num:num->int)(m:num))
                     (d:int))))
      ==> (?(c:int).
               ~((int_le:int->int->bool) ((int_of_num:num->int)1)
                 ((int_add:int->int->int) (x:int)
                 ((int_mul:int->int->int) (c:int) (d:int)))
                 ==> ~(int_le:int->int->bool)
                      ((int_add:int->int->int) (x:int)
                      ((int_mul:int->int->int) (c:int) (d:int)))
                      (d:int))) [28]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [INT_ARITH (parse_term "--(x + a * d) < b * d <=> &1 <= x + (a + b) * d")]),3,5,27;
      (?(n:num).
           (int_lt:int->int->bool)
           ((int_neg:int->int)
           ((int_add:int->int->int) (x:int)
           ((int_mul:int->int->int) (c0:int) (d:int))))
           ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
           (d:int)))
      ==> (?(c:int).
               ~((int_le:int->int->bool) ((int_of_num:num->int)1)
                 ((int_add:int->int->int) (x:int)
                 ((int_mul:int->int->int) (c:int) (d:int)))
                 ==> ~(int_le:int->int->bool)
                      ((int_add:int->int->int) (x:int)
                      ((int_mul:int->int->int) (c:int) (d:int)))
                      (d:int))) [29]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [num_WOP]),3,5,28;
      ~(!(n:num).
            ~(int_lt:int->int->bool)
             ((int_neg:int->int)
             ((int_add:int->int->int) (x:int)
             ((int_mul:int->int->int) (c0:int) (d:int))))
             ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
             (d:int)))
      ==> ~(!(c:int).
                (int_le:int->int->bool) ((int_of_num:num->int)1)
                ((int_add:int->int->int) (x:int)
                ((int_mul:int->int->int) (c:int) (d:int)))
                ==> ~(int_le:int->int->bool)
                     ((int_add:int->int->int) (x:int)
                     ((int_mul:int->int->int) (c:int) (d:int)))
                     (d:int)) [30]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM]),3,5,29;
      ~(!(c1:int).
            (int_le:int->int->bool) ((int_of_num:num->int)0) (c1:int)
            ==> ~(int_lt:int->int->bool)
                 ((int_neg:int->int)
                 ((int_add:int->int->int) (x:int)
                 ((int_mul:int->int->int) (c0:int) (d:int))))
                 ((int_mul:int->int->int) (c1:int) (d:int)))
      ==> ~(!(c:int).
                (int_le:int->int->bool) ((int_of_num:num->int)1)
                ((int_add:int->int->int) (x:int)
                ((int_mul:int->int->int) (c:int) (d:int)))
                ==> ~(int_le:int->int->bool)
                     ((int_add:int->int->int) (x:int)
                     ((int_mul:int->int->int) (c:int) (d:int)))
                     (d:int)) [31]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM INT_FORALL_POS]),3,5,30;
      (?(c1:int).
           (int_le:int->int->bool) ((int_of_num:num->int)0) (c1:int) /\
           (int_lt:int->int->bool)
           ((int_neg:int->int)
           ((int_add:int->int->int) (x:int)
           ((int_mul:int->int->int) (c0:int) (d:int))))
           ((int_mul:int->int->int) (c1:int) (d:int)))
      ==> (?(c:int).
               (int_le:int->int->bool) ((int_of_num:num->int)1)
               ((int_add:int->int->int) (x:int)
               ((int_mul:int->int->int) (c:int) (d:int))) /\
               (int_le:int->int->bool)
               ((int_add:int->int->int) (x:int)
               ((int_mul:int->int->int) (c:int) (d:int)))
               (d:int)) [32]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [TAUT (parse_term "a /\\ b <=> ~(a ==> ~b)"); GSYM NOT_FORALL_THM]),3,5,31;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "?c1. &0 <= c1 /\\ --(x + c0 * d) < c1 * d") MP_TAC),3,5,11,32;
    (?(c:int).
         (int_lt:int->int->bool)
         ((int_add:int->int->int) (x:int)
         ((int_mul:int->int->int) (c:int) (d:int)))
         ((int_of_num:num->int)0))
    ==> (?(c:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1)
             ((int_add:int->int->int) (x:int)
             ((int_mul:int->int->int) (c:int) (d:int))) /\
             (int_le:int->int->bool)
             ((int_add:int->int->int) (x:int)
             ((int_mul:int->int->int) (c:int) (d:int)))
             (d:int)) [33]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "c0:int"))),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPECL [parse_term "x:int"; parse_term "&0"]))
     (MATCH_MP INT_DOWN_MUL_LT))),3,33;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Shadow for restricted class of formulas.                                  *)
(* ------------------------------------------------------------------------- *)

let cform_INDUCT,cform_RECURSION = define_type
  "cform = Lt int
         | Gt int
         | Eq int
         | Ne int
         | Divides int int
         | Ndivides int int
         | And cform cform
         | Or cform cform
         | Nox bool";;

(* ------------------------------------------------------------------------- *)
(* Interpretation of a cform.                                                *)
(* ------------------------------------------------------------------------- *)

let interp = new_recursive_definition cform_RECURSION
  `(interp x (Lt e) <=> x + e < &0) /\
   (interp x (Gt e) <=> x + e > &0) /\
   (interp x (Eq e) <=> (x + e = &0)) /\
   (interp x (Ne e) <=> ~(x + e = &0)) /\
   (interp x (Divides c e) <=> c divides (x + e)) /\
   (interp x (Ndivides c e) <=> ~(c divides (x + e))) /\
   (interp x (And p q) <=> interp x p /\ interp x q) /\
   (interp x (Or p q) <=> interp x p \/ interp x q) /\
   (interp x (Nox P) <=> P)`;;

(* ------------------------------------------------------------------------- *)
(* The "minus infinity" and "plus infinity" variants.                        *)
(* ------------------------------------------------------------------------- *)

let minusinf = new_recursive_definition cform_RECURSION
 `(minusinf (Lt e) = Nox T) /\
  (minusinf (Gt e) = Nox F) /\
  (minusinf (Eq e) = Nox F) /\
  (minusinf (Ne e) = Nox T) /\
  (minusinf (Divides c e) = Divides c e) /\
  (minusinf (Ndivides c e) = Ndivides c e) /\
  (minusinf (And p q) = And (minusinf p) (minusinf q)) /\
  (minusinf (Or p q) = Or (minusinf p) (minusinf q)) /\
  (minusinf (Nox P) = Nox P)`;;

let plusinf = new_recursive_definition cform_RECURSION
 `(plusinf (Lt e) = Nox F) /\
  (plusinf (Gt e) = Nox T) /\
  (plusinf (Eq e) = Nox F) /\
  (plusinf (Ne e) = Nox T) /\
  (plusinf (Divides c e) = Divides c e) /\
  (plusinf (Ndivides c e) = Ndivides c e) /\
  (plusinf (And p q) = And (plusinf p) (plusinf q)) /\
  (plusinf (Or p q) = Or (plusinf p) (plusinf q)) /\
  (plusinf (Nox P) = Nox P)`;;

(* ------------------------------------------------------------------------- *)
(* All the "dividing" things divide the given constant (e.g. their LCM).     *)
(* ------------------------------------------------------------------------- *)

let alldivide = new_recursive_definition cform_RECURSION
 `(alldivide d (Lt e) <=> T) /\
  (alldivide d (Gt e) <=> T) /\
  (alldivide d (Eq e) <=> T) /\
  (alldivide d (Ne e) <=> T) /\
  (alldivide d (Divides c e) <=> c divides d) /\
  (alldivide d (Ndivides c e) <=> c divides d) /\
  (alldivide d (And p q) <=> alldivide d p /\ alldivide d q) /\
  (alldivide d (Or p q) <=> alldivide d p /\ alldivide d q) /\
  (alldivide d (Nox P) <=> T)`;;

(* ------------------------------------------------------------------------- *)
(* A-sets and B-sets.                                                        *)
(* ------------------------------------------------------------------------- *)

let aset = new_recursive_definition cform_RECURSION
 `(aset (Lt e) = {(--e)}) /\
  (aset (Gt e) = {}) /\
  (aset (Eq e) = {(--e + &1)}) /\
  (aset (Ne e) = {(--e)}) /\
  (aset (Divides c e) = {}) /\
  (aset (Ndivides c e) = {}) /\
  (aset (And p q) = (aset p) UNION (aset q)) /\
  (aset (Or p q) = (aset p) UNION (aset q)) /\
  (aset (Nox P) = {})`;;

let bset = new_recursive_definition cform_RECURSION
 `(bset (Lt e) = {}) /\
  (bset (Gt e) = {(--e)}) /\
  (bset (Eq e) = {(--(e + &1))}) /\
  (bset (Ne e) = {(--e)}) /\
  (bset (Divides c e) = {}) /\
  (bset (Ndivides c e) = {}) /\
  (bset (And p q) = (bset p) UNION (bset q)) /\
  (bset (Or p q) = (bset p) UNION (bset q)) /\
  (bset (Nox P) = {})`;;

(* ------------------------------------------------------------------------- *)
(* The key minimality case analysis for the integers.                        *)
(* ------------------------------------------------------------------------- *)

let INT_EXISTS_CASES = Miz3_inline.prove
 (`(?x. P x) <=> (!y. ?x. x < y /\ P x) \/ (?x. P x /\ !y. y < x ==> ~P y)`,
  ("@binding:Examples/cooper.ml:200:4:INT_EXISTS_CASES:0", {miz|parameter P be int->bool;
(?(x:int). (P:int->bool) (x:int)) =
((!(y:int).
      ?(x:int).
          (int_lt:int->int->bool) (x:int) (y:int) /\
          (P:int->bool) (x:int)) \/
 (?(x:int).
      (P:int->bool) (x:int) /\
      (!(y:int).
           (int_lt:int->int->bool) (y:int) (x:int)
           ==> ~(P:int->bool) (y:int)))) [1]
proof
  !(x:int).
      (P:int->bool) (x:int)
      ==> (!(y:int).
               ?(x:int).
                   (int_lt:int->int->bool) (x:int) (y:int) /\
                   (P:int->bool) (x:int)) \/
          (?(x:int).
               (P:int->bool) (x:int) /\
               (!(y:int).
                    (int_lt:int->int->bool) (y:int) (x:int)
                    ==> ~(P:int->bool) (y:int))) [2]
  proof
    let x be int;
    assume (P:int->bool) (x:int) [3];
    (!(x:int).
         (P:int->bool) (x:int)
         ==> (?(y:int).
                  (int_lt:int->int->bool) (y:int) (x:int) /\
                  (P:int->bool) (y:int)))
    ==> (!(y:int).
             ?(x:int).
                 (int_lt:int->int->bool) (x:int) (y:int) /\
                 (P:int->bool) (x:int)) [4]
    proof
      assume !(x:int).
                 (P:int->bool) (x:int)
                 ==> (?(y:int).
                          (int_lt:int->int->bool) (y:int) (x:int) /\
                          (P:int->bool) (y:int)) [5];
      !(y:int).
          ?(x:int).
              (int_lt:int->int->bool) (x:int) (y:int) /\
              (P:int->bool) (x:int) [6]
      proof
        let y be int;
        (int_lt:int->int->bool) (x:int) (y:int)
        ==> (?(x:int).
                 (int_lt:int->int->bool) (x:int) (y:int) /\
                 (P:int->bool) (x:int)) [7]
        proof
          assume (int_lt:int->int->bool) (x:int) (y:int) [8];
        qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),3,5,8;
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_sub:int->int->int) (x:int) (y:int))
        ==> (?(x:int).
                 (int_lt:int->int->bool) (x:int) (y:int) /\
                 (P:int->bool) (x:int)) [9]
        proof
          assume (int_le:int->int->bool) ((int_of_num:num->int)0)
                 ((int_sub:int->int->int) (x:int) (y:int)) [10];
          ?(y:int).
              (int_lt:int->int->bool) (y:int) (x:int) /\
              (P:int->bool) (y:int) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [INT_ARITH (parse_term "z < y /\\ y < x - &n ==> z < x - (&n + &1)")]),3,5,10;
          ?(y:int).
              (int_lt:int->int->bool) (y:int)
              ((int_sub:int->int->int) (x:int)
              ((int_of_num:num->int)0)) /\
              (P:int->bool) (y:int) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_SUB_RZERO; GSYM INT_OF_NUM_SUC]),3,5,10,11;
          !(n:num).
              (?(y:int).
                   (int_lt:int->int->bool) (y:int)
                   ((int_sub:int->int->int) (x:int)
                   ((int_of_num:num->int)(n:num))) /\
                   (P:int->bool) (y:int))
              ==> (?(y:int).
                       (int_lt:int->int->bool) (y:int)
                       ((int_sub:int->int->int) (x:int)
                       ((int_of_num:num->int)((SUC:num->num) (n:num)))) /\
                       (P:int->bool) (y:int)) [13]
          proof
            let n be num;
            assume ?(y:int).
                   (int_lt:int->int->bool) (y:int)
                   ((int_sub:int->int->int) (x:int)
                   ((int_of_num:num->int)(n:num))) /\
                   (P:int->bool) (y:int) [14];
            ?(y:int).
                (int_lt:int->int->bool) (y:int)
                ((int_sub:int->int->int) (x:int)
                ((int_add:int->int->int) ((int_of_num:num->int)(n:num))
                ((int_of_num:num->int)1))) /\
                (P:int->bool) (y:int) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC
  [INT_ARITH (parse_term "z < y /\\ y < x - &n ==> z < x - (&n + &1)")]),3,5,10,14;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [INT_SUB_RZERO; GSYM INT_OF_NUM_SUC]),3,5,10,14,15;
          !(n:num).
              ?(y:int).
                  (int_lt:int->int->bool) (y:int)
                  ((int_sub:int->int->int) (x:int)
                  ((int_of_num:num->int)(n:num))) /\
                  (P:int->bool) (y:int) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (INDUCT_TAC),3,5,10,12,13;
          ((int_le:int->int->bool) ((int_of_num:num->int)0)
           ((int_sub:int->int->int) (x:int) (y:int))
           ==> (?(y':int).
                    (int_lt:int->int->bool) (y':int)
                    ((int_sub:int->int->int) (x:int)
                    ((int_sub:int->int->int) (x:int) (y:int))) /\
                    (P:int->bool) (y':int)))
          ==> (?(x:int).
                   (int_lt:int->int->bool) (x:int) (y:int) /\
                   (P:int->bool) (x:int)) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_ARITH (parse_term "x - (x - y) = y")]),3,5,10;
          (!(i:int).
               (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int)
               ==> (?(y:int).
                        (int_lt:int->int->bool) (y:int)
                        ((int_sub:int->int->int) (x:int) (i:int)) /\
                        (P:int->bool) (y:int)))
          ==> (?(x:int).
                   (int_lt:int->int->bool) (x:int) (y:int) /\
                   (P:int->bool) (x:int)) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "x - y")))),3,5,10,17;
          (!(n:num).
               ?(y:int).
                   (int_lt:int->int->bool) (y:int)
                   ((int_sub:int->int->int) (x:int)
                   ((int_of_num:num->int)(n:num))) /\
                   (P:int->bool) (y:int))
          ==> (?(x:int).
                   (int_lt:int->int->bool) (x:int) (y:int) /\
                   (P:int->bool) (x:int)) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_FORALL_POS]),3,5,10,18;
          ?(x:int).
              (int_lt:int->int->bool) (x:int) (y:int) /\
              (P:int->bool) (x:int) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n. ?y. y < x - &n /\\ P y") MP_TAC),3,5,10,16,19;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),3,5,10,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (DISJ_CASES_TAC (INT_ARITH (parse_term "x < y \\/ &0 <= x - y"))),3,5,7,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "y:int")),3,5,6;
    ~(?(x:int).
          (P:int->bool) (x:int) /\
          (!(y:int).
               (int_lt:int->int->bool) (y:int) (x:int)
               ==> ~(P:int->bool) (y:int)))
    ==> (!(y:int).
             ?(x:int).
                 (int_lt:int->int->bool) (x:int) (y:int) /\
                 (P:int->bool) (x:int)) [21] by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [NOT_EXISTS_THM;
  TAUT (parse_term "~(p /\\ q) <=> p ==> ~q");
  NOT_FORALL_THM;
  NOT_IMP]),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (TAUT (parse_term "(~b ==> a) ==> a \\/ b"))),3,21;
  (?(x:int). (P:int->bool) (x:int))
  ==> (!(y:int).
           ?(x:int).
               (int_lt:int->int->bool) (x:int) (y:int) /\
               (P:int->bool) (x:int)) \/
      (?(x:int).
           (P:int->bool) (x:int) /\
           (!(y:int).
                (int_lt:int->int->bool) (y:int) (x:int)
                ==> ~(P:int->bool) (y:int))) [22]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "x:int"))),2;
  (!(y:int).
       ?(x:int).
           (int_lt:int->int->bool) (x:int) (y:int) /\
           (P:int->bool) (x:int)) \/
  (?(x:int).
       (P:int->bool) (x:int) /\
       (!(y:int).
            (int_lt:int->int->bool) (y:int) (x:int)
            ==> ~(P:int->bool) (y:int)))
  ==> (?(x:int). (P:int->bool) (x:int)) [23] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),22,23;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemmas towards the main theorems (following my book).                     *)
(* ------------------------------------------------------------------------- *)

let MINUSINF_LEMMA = Miz3_inline.prove
 (`!p. ?y. !x. x < y ==> (interp x p <=> interp x (minusinf p))`,
  ("@binding:Examples/cooper.ml:223:4:MINUSINF_LEMMA:0", {miz|!(p:cform).
    ?(y:int).
        !(x:int).
            (int_lt:int->int->bool) (x:int) (y:int)
            ==> (interp:int->cform->bool) (x:int) (p:cform) =
                (interp:int->cform->bool) (x:int)
                ((minusinf:cform->cform) (p:cform)) [1]
proof
  (!(a:int).
       ?(y:int).
           !(x:int).
               (int_lt:int->int->bool) (x:int) (y:int)
               ==> (int_lt:int->int->bool)
                   ((int_add:int->int->int) (x:int) (a:int))
                   ((int_of_num:num->int)0)) /\
  (!(a:int).
       ?(y:int).
           !(x:int).
               (int_lt:int->int->bool) (x:int) (y:int)
               ==> ~(int_gt:int->int->bool)
                    ((int_add:int->int->int) (x:int) (a:int))
                    ((int_of_num:num->int)0)) /\
  (!(a:int).
       ?(y:int).
           !(x:int).
               (int_lt:int->int->bool) (x:int) (y:int)
               ==> ~((int_add:int->int->int) (x:int) (a:int) =
                     (int_of_num:num->int)0)) /\
  (!(a:int).
       ?(y:int).
           !(x:int).
               (int_lt:int->int->bool) (x:int) (y:int)
               ==> ~((int_add:int->int->int) (x:int) (a:int) =
                     (int_of_num:num->int)0)) [2] by MESON_TAC
  [INT_ARITH (parse_term "x < --a ==> x + a < &0");
  INT_GT;
  INT_LT_ANTISYM;
  INT_LT_REFL];
  !(a0:cform) (a1:cform).
      (?(y:int).
           !(x:int).
               (int_lt:int->int->bool) (x:int) (y:int)
               ==> (interp:int->cform->bool) (x:int) (a0:cform) =
                   (interp:int->cform->bool) (x:int)
                   ((minusinf:cform->cform) (a0:cform))) /\
      (?(y:int).
           !(x:int).
               (int_lt:int->int->bool) (x:int) (y:int)
               ==> (interp:int->cform->bool) (x:int) (a1:cform) =
                   (interp:int->cform->bool) (x:int)
                   ((minusinf:cform->cform) (a1:cform)))
      ==> (?(y:int).
               !(x:int).
                   (int_lt:int->int->bool) (x:int) (y:int)
                   ==> ((interp:int->cform->bool) (x:int) (a0:cform) /\
                        (interp:int->cform->bool) (x:int) (a1:cform)) =
                       ((interp:int->cform->bool) (x:int)
                        ((minusinf:cform->cform) (a0:cform)) /\
                        (interp:int->cform->bool) (x:int)
                        ((minusinf:cform->cform) (a1:cform)))) [3]
  proof
    let a0 a1 be cform;
    !(a:int) (b:int).
        (!(x:int).
             (int_lt:int->int->bool) (x:int) (a:int)
             ==> (interp:int->cform->bool) (x:int) (a0:cform) =
                 (interp:int->cform->bool) (x:int)
                 ((minusinf:cform->cform) (a0:cform))) /\
        (!(x:int).
             (int_lt:int->int->bool) (x:int) (b:int)
             ==> (interp:int->cform->bool) (x:int) (a1:cform) =
                 (interp:int->cform->bool) (x:int)
                 ((minusinf:cform->cform) (a1:cform)))
        ==> (?(y:int).
                 !(x:int).
                     (int_lt:int->int->bool) (x:int) (y:int)
                     ==> ((interp:int->cform->bool) (x:int) (a0:cform) /\
                          (interp:int->cform->bool) (x:int) (a1:cform)) =
                         ((interp:int->cform->bool) (x:int)
                          ((minusinf:cform->cform) (a0:cform)) /\
                          (interp:int->cform->bool) (x:int)
                          ((minusinf:cform->cform) (a1:cform)))) [4]
    proof
      let a b be int;
      (!(x:int).
           (int_lt:int->int->bool) (x:int) (b:int)
           ==> (interp:int->cform->bool) (x:int) (a1:cform) =
               (interp:int->cform->bool) (x:int)
               ((minusinf:cform->cform) (a1:cform)))
      ==> (!(x:int).
               (int_lt:int->int->bool) (x:int) (a:int)
               ==> (interp:int->cform->bool) (x:int) (a0:cform) =
                   (interp:int->cform->bool) (x:int)
                   ((minusinf:cform->cform) (a0:cform)))
      ==> (?(y:int).
               !(x:int).
                   (int_lt:int->int->bool) (x:int) (y:int)
                   ==> ((interp:int->cform->bool) (x:int) (a0:cform) /\
                        (interp:int->cform->bool) (x:int) (a1:cform)) =
                       ((interp:int->cform->bool) (x:int)
                        ((minusinf:cform->cform) (a0:cform)) /\
                        (interp:int->cform->bool) (x:int)
                        ((minusinf:cform->cform) (a1:cform)))) [5]
      proof
        assume !(x:int).
                   (int_lt:int->int->bool) (x:int) (b:int)
                   ==> (interp:int->cform->bool) (x:int) (a1:cform) =
                       (interp:int->cform->bool) (x:int)
                       ((minusinf:cform->cform) (a1:cform)) [6];
        assume !(x:int).
                   (int_lt:int->int->bool) (x:int) (a:int)
                   ==> (interp:int->cform->bool) (x:int) (a0:cform) =
                       (interp:int->cform->bool) (x:int)
                       ((minusinf:cform->cform) (a0:cform)) [7];
        !(c:int).
            (!(x:int).
                 (int_lt:int->int->bool) (x:int) (c:int)
                 ==> (int_lt:int->int->bool) (x:int) (a:int) /\
                     (int_lt:int->int->bool) (x:int) (b:int))
            ==> (!(x:int).
                     (int_lt:int->int->bool) (x:int) (c:int)
                     ==> ((interp:int->cform->bool) (x:int) (a0:cform) /\
                          (interp:int->cform->bool) (x:int) (a1:cform)) =
                         ((interp:int->cform->bool) (x:int)
                          ((minusinf:cform->cform) (a0:cform)) /\
                          (interp:int->cform->bool) (x:int)
                          ((minusinf:cform->cform) (a1:cform)))) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC []),7,6;
        (?(c:int).
             !(x:int).
                 (int_lt:int->int->bool) (x:int) (c:int)
                 ==> (int_lt:int->int->bool) (x:int) (a:int) /\
                     (int_lt:int->int->bool) (x:int) (b:int))
        ==> (?(y:int).
                 !(x:int).
                     (int_lt:int->int->bool) (x:int) (y:int)
                     ==> ((interp:int->cform->bool) (x:int) (a0:cform) /\
                          (interp:int->cform->bool) (x:int) (a1:cform)) =
                         ((interp:int->cform->bool) (x:int)
                          ((minusinf:cform->cform) (a0:cform)) /\
                          (interp:int->cform->bool) (x:int)
                          ((minusinf:cform->cform) (a1:cform)))) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),7,6,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPECL [parse_term "a:int"; parse_term "b:int"] INT_DOWN2)),7,6,9;
    qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),5;
    !(y:int) (y':int).
        (!(x:int).
             (int_lt:int->int->bool) (x:int) (y:int)
             ==> (interp:int->cform->bool) (x:int) (a0:cform) =
                 (interp:int->cform->bool) (x:int)
                 ((minusinf:cform->cform) (a0:cform))) /\
        (!(x:int).
             (int_lt:int->int->bool) (x:int) (y':int)
             ==> (interp:int->cform->bool) (x:int) (a1:cform) =
                 (interp:int->cform->bool) (x:int)
                 ((minusinf:cform->cform) (a1:cform)))
        ==> (?(y:int).
                 !(x:int).
                     (int_lt:int->int->bool) (x:int) (y:int)
                     ==> ((interp:int->cform->bool) (x:int) (a0:cform) /\
                          (interp:int->cform->bool) (x:int) (a1:cform)) =
                         ((interp:int->cform->bool) (x:int)
                          ((minusinf:cform->cform) (a0:cform)) /\
                          (interp:int->cform->bool) (x:int)
                          ((minusinf:cform->cform) (a1:cform)))) [10]
      by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:int"; parse_term "b:int"]),4;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]),10;
  !(a0:cform) (a1:cform).
      (?(y:int).
           !(x:int).
               (int_lt:int->int->bool) (x:int) (y:int)
               ==> (interp:int->cform->bool) (x:int) (a0:cform) =
                   (interp:int->cform->bool) (x:int)
                   ((minusinf:cform->cform) (a0:cform))) /\
      (?(y:int).
           !(x:int).
               (int_lt:int->int->bool) (x:int) (y:int)
               ==> (interp:int->cform->bool) (x:int) (a1:cform) =
                   (interp:int->cform->bool) (x:int)
                   ((minusinf:cform->cform) (a1:cform)))
      ==> (?(y:int).
               !(x:int).
                   (int_lt:int->int->bool) (x:int) (y:int)
                   ==> ((interp:int->cform->bool) (x:int) (a0:cform) \/
                        (interp:int->cform->bool) (x:int) (a1:cform)) =
                       ((interp:int->cform->bool) (x:int)
                        ((minusinf:cform->cform) (a0:cform)) \/
                        (interp:int->cform->bool) (x:int)
                        ((minusinf:cform->cform) (a1:cform)))) [11]
  proof
    let a0 a1 be cform;
    !(a:int) (b:int).
        (!(x:int).
             (int_lt:int->int->bool) (x:int) (a:int)
             ==> (interp:int->cform->bool) (x:int) (a0:cform) =
                 (interp:int->cform->bool) (x:int)
                 ((minusinf:cform->cform) (a0:cform))) /\
        (!(x:int).
             (int_lt:int->int->bool) (x:int) (b:int)
             ==> (interp:int->cform->bool) (x:int) (a1:cform) =
                 (interp:int->cform->bool) (x:int)
                 ((minusinf:cform->cform) (a1:cform)))
        ==> (?(y:int).
                 !(x:int).
                     (int_lt:int->int->bool) (x:int) (y:int)
                     ==> ((interp:int->cform->bool) (x:int) (a0:cform) \/
                          (interp:int->cform->bool) (x:int) (a1:cform)) =
                         ((interp:int->cform->bool) (x:int)
                          ((minusinf:cform->cform) (a0:cform)) \/
                          (interp:int->cform->bool) (x:int)
                          ((minusinf:cform->cform) (a1:cform)))) [12]
    proof
      let a b be int;
      (!(x:int).
           (int_lt:int->int->bool) (x:int) (b:int)
           ==> (interp:int->cform->bool) (x:int) (a1:cform) =
               (interp:int->cform->bool) (x:int)
               ((minusinf:cform->cform) (a1:cform)))
      ==> (!(x:int).
               (int_lt:int->int->bool) (x:int) (a:int)
               ==> (interp:int->cform->bool) (x:int) (a0:cform) =
                   (interp:int->cform->bool) (x:int)
                   ((minusinf:cform->cform) (a0:cform)))
      ==> (?(y:int).
               !(x:int).
                   (int_lt:int->int->bool) (x:int) (y:int)
                   ==> ((interp:int->cform->bool) (x:int) (a0:cform) \/
                        (interp:int->cform->bool) (x:int) (a1:cform)) =
                       ((interp:int->cform->bool) (x:int)
                        ((minusinf:cform->cform) (a0:cform)) \/
                        (interp:int->cform->bool) (x:int)
                        ((minusinf:cform->cform) (a1:cform)))) [13]
      proof
        assume !(x:int).
                   (int_lt:int->int->bool) (x:int) (b:int)
                   ==> (interp:int->cform->bool) (x:int) (a1:cform) =
                       (interp:int->cform->bool) (x:int)
                       ((minusinf:cform->cform) (a1:cform)) [14];
        assume !(x:int).
                   (int_lt:int->int->bool) (x:int) (a:int)
                   ==> (interp:int->cform->bool) (x:int) (a0:cform) =
                       (interp:int->cform->bool) (x:int)
                       ((minusinf:cform->cform) (a0:cform)) [15];
        !(c:int).
            (!(x:int).
                 (int_lt:int->int->bool) (x:int) (c:int)
                 ==> (int_lt:int->int->bool) (x:int) (a:int) /\
                     (int_lt:int->int->bool) (x:int) (b:int))
            ==> (!(x:int).
                     (int_lt:int->int->bool) (x:int) (c:int)
                     ==> ((interp:int->cform->bool) (x:int) (a0:cform) \/
                          (interp:int->cform->bool) (x:int) (a1:cform)) =
                         ((interp:int->cform->bool) (x:int)
                          ((minusinf:cform->cform) (a0:cform)) \/
                          (interp:int->cform->bool) (x:int)
                          ((minusinf:cform->cform) (a1:cform)))) [16]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC []),15,14;
        (?(c:int).
             !(x:int).
                 (int_lt:int->int->bool) (x:int) (c:int)
                 ==> (int_lt:int->int->bool) (x:int) (a:int) /\
                     (int_lt:int->int->bool) (x:int) (b:int))
        ==> (?(y:int).
                 !(x:int).
                     (int_lt:int->int->bool) (x:int) (y:int)
                     ==> ((interp:int->cform->bool) (x:int) (a0:cform) \/
                          (interp:int->cform->bool) (x:int) (a1:cform)) =
                         ((interp:int->cform->bool) (x:int)
                          ((minusinf:cform->cform) (a0:cform)) \/
                          (interp:int->cform->bool) (x:int)
                          ((minusinf:cform->cform) (a1:cform)))) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),15,14,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPECL [parse_term "a:int"; parse_term "b:int"] INT_DOWN2)),15,14,17;
    qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),13;
    !(y:int) (y':int).
        (!(x:int).
             (int_lt:int->int->bool) (x:int) (y:int)
             ==> (interp:int->cform->bool) (x:int) (a0:cform) =
                 (interp:int->cform->bool) (x:int)
                 ((minusinf:cform->cform) (a0:cform))) /\
        (!(x:int).
             (int_lt:int->int->bool) (x:int) (y':int)
             ==> (interp:int->cform->bool) (x:int) (a1:cform) =
                 (interp:int->cform->bool) (x:int)
                 ((minusinf:cform->cform) (a1:cform)))
        ==> (?(y:int).
                 !(x:int).
                     (int_lt:int->int->bool) (x:int) (y:int)
                     ==> ((interp:int->cform->bool) (x:int) (a0:cform) \/
                          (interp:int->cform->bool) (x:int) (a1:cform)) =
                         ((interp:int->cform->bool) (x:int)
                          ((minusinf:cform->cform) (a0:cform)) \/
                          (interp:int->cform->bool) (x:int)
                          ((minusinf:cform->cform) (a1:cform)))) [18]
      by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:int"; parse_term "b:int"]),12;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]),18;
  (!(a0:cform) (a1:cform).
       (?(y:int).
            !(x:int).
                (int_lt:int->int->bool) (x:int) (y:int)
                ==> (interp:int->cform->bool) (x:int) (a0:cform) =
                    (interp:int->cform->bool) (x:int)
                    ((minusinf:cform->cform) (a0:cform))) /\
       (?(y:int).
            !(x:int).
                (int_lt:int->int->bool) (x:int) (y:int)
                ==> (interp:int->cform->bool) (x:int) (a1:cform) =
                    (interp:int->cform->bool) (x:int)
                    ((minusinf:cform->cform) (a1:cform)))
       ==> (?(y:int).
                !(x:int).
                    (int_lt:int->int->bool) (x:int) (y:int)
                    ==> ((interp:int->cform->bool) (x:int) (a0:cform) /\
                         (interp:int->cform->bool) (x:int) (a1:cform)) =
                        ((interp:int->cform->bool) (x:int)
                         ((minusinf:cform->cform) (a0:cform)) /\
                         (interp:int->cform->bool) (x:int)
                         ((minusinf:cform->cform) (a1:cform))))) /\
  (!(a0:cform) (a1:cform).
       (?(y:int).
            !(x:int).
                (int_lt:int->int->bool) (x:int) (y:int)
                ==> (interp:int->cform->bool) (x:int) (a0:cform) =
                    (interp:int->cform->bool) (x:int)
                    ((minusinf:cform->cform) (a0:cform))) /\
       (?(y:int).
            !(x:int).
                (int_lt:int->int->bool) (x:int) (y:int)
                ==> (interp:int->cform->bool) (x:int) (a1:cform) =
                    (interp:int->cform->bool) (x:int)
                    ((minusinf:cform->cform) (a1:cform)))
       ==> (?(y:int).
                !(x:int).
                    (int_lt:int->int->bool) (x:int) (y:int)
                    ==> ((interp:int->cform->bool) (x:int) (a0:cform) \/
                         (interp:int->cform->bool) (x:int) (a1:cform)) =
                        ((interp:int->cform->bool) (x:int)
                         ((minusinf:cform->cform) (a0:cform)) \/
                         (interp:int->cform->bool) (x:int)
                         ((minusinf:cform->cform) (a1:cform))))) [19]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,11;
  ((!(a:int).
        ?(y:int).
            !(x:int).
                (int_lt:int->int->bool) (x:int) (y:int)
                ==> (int_lt:int->int->bool)
                    ((int_add:int->int->int) (x:int) (a:int))
                    ((int_of_num:num->int)0)) /\
   (!(a:int).
        ?(y:int).
            !(x:int).
                (int_lt:int->int->bool) (x:int) (y:int)
                ==> ~(int_gt:int->int->bool)
                     ((int_add:int->int->int) (x:int) (a:int))
                     ((int_of_num:num->int)0)) /\
   (!(a:int).
        ?(y:int).
            !(x:int).
                (int_lt:int->int->bool) (x:int) (y:int)
                ==> ~((int_add:int->int->int) (x:int) (a:int) =
                      (int_of_num:num->int)0)) /\
   (!(a:int).
        ?(y:int).
            !(x:int).
                (int_lt:int->int->bool) (x:int) (y:int)
                ==> ~((int_add:int->int->int) (x:int) (a:int) =
                      (int_of_num:num->int)0))) /\
  (!(a0:cform) (a1:cform).
       (?(y:int).
            !(x:int).
                (int_lt:int->int->bool) (x:int) (y:int)
                ==> (interp:int->cform->bool) (x:int) (a0:cform) =
                    (interp:int->cform->bool) (x:int)
                    ((minusinf:cform->cform) (a0:cform))) /\
       (?(y:int).
            !(x:int).
                (int_lt:int->int->bool) (x:int) (y:int)
                ==> (interp:int->cform->bool) (x:int) (a1:cform) =
                    (interp:int->cform->bool) (x:int)
                    ((minusinf:cform->cform) (a1:cform)))
       ==> (?(y:int).
                !(x:int).
                    (int_lt:int->int->bool) (x:int) (y:int)
                    ==> ((interp:int->cform->bool) (x:int) (a0:cform) /\
                         (interp:int->cform->bool) (x:int) (a1:cform)) =
                        ((interp:int->cform->bool) (x:int)
                         ((minusinf:cform->cform) (a0:cform)) /\
                         (interp:int->cform->bool) (x:int)
                         ((minusinf:cform->cform) (a1:cform))))) /\
  (!(a0:cform) (a1:cform).
       (?(y:int).
            !(x:int).
                (int_lt:int->int->bool) (x:int) (y:int)
                ==> (interp:int->cform->bool) (x:int) (a0:cform) =
                    (interp:int->cform->bool) (x:int)
                    ((minusinf:cform->cform) (a0:cform))) /\
       (?(y:int).
            !(x:int).
                (int_lt:int->int->bool) (x:int) (y:int)
                ==> (interp:int->cform->bool) (x:int) (a1:cform) =
                    (interp:int->cform->bool) (x:int)
                    ((minusinf:cform->cform) (a1:cform)))
       ==> (?(y:int).
                !(x:int).
                    (int_lt:int->int->bool) (x:int) (y:int)
                    ==> ((interp:int->cform->bool) (x:int) (a0:cform) \/
                         (interp:int->cform->bool) (x:int) (a1:cform)) =
                        ((interp:int->cform->bool) (x:int)
                         ((minusinf:cform->cform) (a0:cform)) \/
                         (interp:int->cform->bool) (x:int)
                         ((minusinf:cform->cform) (a1:cform))))) [20]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,19;
  (!(a:int).
       ?(y:int).
           !(x:int).
               (int_lt:int->int->bool) (x:int) (y:int)
               ==> (int_lt:int->int->bool)
                   ((int_add:int->int->int) (x:int) (a:int))
                   ((int_of_num:num->int)0)) /\
  (!(a:int).
       ?(y:int).
           !(x:int).
               (int_lt:int->int->bool) (x:int) (y:int)
               ==> ~(int_gt:int->int->bool)
                    ((int_add:int->int->int) (x:int) (a:int))
                    ((int_of_num:num->int)0)) /\
  (!(a:int).
       ?(y:int).
           !(x:int).
               (int_lt:int->int->bool) (x:int) (y:int)
               ==> ~((int_add:int->int->int) (x:int) (a:int) =
                     (int_of_num:num->int)0)) /\
  (!(a:int).
       ?(y:int).
           !(x:int).
               (int_lt:int->int->bool) (x:int) (y:int)
               ==> ~((int_add:int->int->int) (x:int) (a:int) =
                     (int_of_num:num->int)0)) /\
  (!(a0:cform) (a1:cform).
       (?(y:int).
            !(x:int).
                (int_lt:int->int->bool) (x:int) (y:int)
                ==> (interp:int->cform->bool) (x:int) (a0:cform) =
                    (interp:int->cform->bool) (x:int)
                    ((minusinf:cform->cform) (a0:cform))) /\
       (?(y:int).
            !(x:int).
                (int_lt:int->int->bool) (x:int) (y:int)
                ==> (interp:int->cform->bool) (x:int) (a1:cform) =
                    (interp:int->cform->bool) (x:int)
                    ((minusinf:cform->cform) (a1:cform)))
       ==> (?(y:int).
                !(x:int).
                    (int_lt:int->int->bool) (x:int) (y:int)
                    ==> ((interp:int->cform->bool) (x:int) (a0:cform) /\
                         (interp:int->cform->bool) (x:int) (a1:cform)) =
                        ((interp:int->cform->bool) (x:int)
                         ((minusinf:cform->cform) (a0:cform)) /\
                         (interp:int->cform->bool) (x:int)
                         ((minusinf:cform->cform) (a1:cform))))) /\
  (!(a0:cform) (a1:cform).
       (?(y:int).
            !(x:int).
                (int_lt:int->int->bool) (x:int) (y:int)
                ==> (interp:int->cform->bool) (x:int) (a0:cform) =
                    (interp:int->cform->bool) (x:int)
                    ((minusinf:cform->cform) (a0:cform))) /\
       (?(y:int).
            !(x:int).
                (int_lt:int->int->bool) (x:int) (y:int)
                ==> (interp:int->cform->bool) (x:int) (a1:cform) =
                    (interp:int->cform->bool) (x:int)
                    ((minusinf:cform->cform) (a1:cform)))
       ==> (?(y:int).
                !(x:int).
                    (int_lt:int->int->bool) (x:int) (y:int)
                    ==> ((interp:int->cform->bool) (x:int) (a0:cform) \/
                         (interp:int->cform->bool) (x:int) (a1:cform)) =
                        ((interp:int->cform->bool) (x:int)
                         ((minusinf:cform->cform) (a0:cform)) \/
                         (interp:int->cform->bool) (x:int)
                         ((minusinf:cform->cform) (a1:cform))))) [21]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(a /\\ b /\\ c /\\ d) /\\ (e /\\ f) ==> a /\\ b /\\ c /\\ d /\\ e /\\ f"))),20;
  (!(a:int).
       ?(y:int).
           !(x:int).
               (int_lt:int->int->bool) (x:int) (y:int)
               ==> (interp:int->cform->bool) (x:int)
                   ((Lt:int->cform) (a:int)) =
                   (interp:int->cform->bool) (x:int)
                   ((minusinf:cform->cform) ((Lt:int->cform) (a:int)))) /\
  (!(a:int).
       ?(y:int).
           !(x:int).
               (int_lt:int->int->bool) (x:int) (y:int)
               ==> (interp:int->cform->bool) (x:int)
                   ((Gt:int->cform) (a:int)) =
                   (interp:int->cform->bool) (x:int)
                   ((minusinf:cform->cform) ((Gt:int->cform) (a:int)))) /\
  (!(a:int).
       ?(y:int).
           !(x:int).
               (int_lt:int->int->bool) (x:int) (y:int)
               ==> (interp:int->cform->bool) (x:int)
                   ((Eq:int->cform) (a:int)) =
                   (interp:int->cform->bool) (x:int)
                   ((minusinf:cform->cform) ((Eq:int->cform) (a:int)))) /\
  (!(a:int).
       ?(y:int).
           !(x:int).
               (int_lt:int->int->bool) (x:int) (y:int)
               ==> (interp:int->cform->bool) (x:int)
                   ((Ne:int->cform) (a:int)) =
                   (interp:int->cform->bool) (x:int)
                   ((minusinf:cform->cform) ((Ne:int->cform) (a:int)))) /\
  (!(a0:int) (a1:int).
       ?(y:int).
           !(x:int).
               (int_lt:int->int->bool) (x:int) (y:int)
               ==> (interp:int->cform->bool) (x:int)
                   ((Divides:int->int->cform) (a0:int) (a1:int)) =
                   (interp:int->cform->bool) (x:int)
                   ((minusinf:cform->cform)
                   ((Divides:int->int->cform) (a0:int) (a1:int)))) /\
  (!(a0:int) (a1:int).
       ?(y:int).
           !(x:int).
               (int_lt:int->int->bool) (x:int) (y:int)
               ==> (interp:int->cform->bool) (x:int)
                   ((Ndivides:int->int->cform) (a0:int) (a1:int)) =
                   (interp:int->cform->bool) (x:int)
                   ((minusinf:cform->cform)
                   ((Ndivides:int->int->cform) (a0:int) (a1:int)))) /\
  (!(a0:cform) (a1:cform).
       (?(y:int).
            !(x:int).
                (int_lt:int->int->bool) (x:int) (y:int)
                ==> (interp:int->cform->bool) (x:int) (a0:cform) =
                    (interp:int->cform->bool) (x:int)
                    ((minusinf:cform->cform) (a0:cform))) /\
       (?(y:int).
            !(x:int).
                (int_lt:int->int->bool) (x:int) (y:int)
                ==> (interp:int->cform->bool) (x:int) (a1:cform) =
                    (interp:int->cform->bool) (x:int)
                    ((minusinf:cform->cform) (a1:cform)))
       ==> (?(y:int).
                !(x:int).
                    (int_lt:int->int->bool) (x:int) (y:int)
                    ==> (interp:int->cform->bool) (x:int)
                        ((And:cform->cform->cform) (a0:cform)
                        (a1:cform)) =
                        (interp:int->cform->bool) (x:int)
                        ((minusinf:cform->cform)
                        ((And:cform->cform->cform) (a0:cform)
                        (a1:cform))))) /\
  (!(a0:cform) (a1:cform).
       (?(y:int).
            !(x:int).
                (int_lt:int->int->bool) (x:int) (y:int)
                ==> (interp:int->cform->bool) (x:int) (a0:cform) =
                    (interp:int->cform->bool) (x:int)
                    ((minusinf:cform->cform) (a0:cform))) /\
       (?(y:int).
            !(x:int).
                (int_lt:int->int->bool) (x:int) (y:int)
                ==> (interp:int->cform->bool) (x:int) (a1:cform) =
                    (interp:int->cform->bool) (x:int)
                    ((minusinf:cform->cform) (a1:cform)))
       ==> (?(y:int).
                !(x:int).
                    (int_lt:int->int->bool) (x:int) (y:int)
                    ==> (interp:int->cform->bool) (x:int)
                        ((Or:cform->cform->cform) (a0:cform)
                        (a1:cform)) =
                        (interp:int->cform->bool) (x:int)
                        ((minusinf:cform->cform)
                        ((Or:cform->cform->cform) (a0:cform)
                        (a1:cform))))) /\
  (!(a:bool).
       ?(y:int).
           !(x:int).
               (int_lt:int->int->bool) (x:int) (y:int)
               ==> (interp:int->cform->bool) (x:int)
                   ((Nox:bool->cform) (a:bool)) =
                   (interp:int->cform->bool) (x:int)
                   ((minusinf:cform->cform)
                   ((Nox:bool->cform) (a:bool)))) [22]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interp; minusinf]),21;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC cform_INDUCT),22;
|miz}));;

let MINUSINF_REPEATS = Miz3_inline.prove
 (`!p c d x. alldivide d p
             ==> (interp x (minusinf p) <=> interp (x + c * d) (minusinf p))`,
  ("@binding:Examples/cooper.ml:240:4:MINUSINF_REPEATS:0", {miz|!(p:cform) (c:int) (d:int) (x:int).
    (alldivide:int->cform->bool) (d:int) (p:cform)
    ==> (interp:int->cform->bool) (x:int)
        ((minusinf:cform->cform) (p:cform)) =
        (interp:int->cform->bool)
        ((int_add:int->int->int) (x:int)
        ((int_mul:int->int->int) (c:int) (d:int)))
        ((minusinf:cform->cform) (p:cform)) [1]
proof
  (!(a0:int) (a1:int) (c:int) (d:int) (x:int).
       (int_divides:int->int->bool) (a0:int) (d:int)
       ==> (int_divides:int->int->bool) (a0:int)
           ((int_add:int->int->int)
            ((int_add:int->int->int) (x:int) (a1:int))
           ((int_mul:int->int->int) (c:int) (d:int))) =
           (int_divides:int->int->bool) (a0:int)
           ((int_add:int->int->int) (x:int) (a1:int))) /\
  (!(a0:int) (a1:int) (c:int) (d:int) (x:int).
       (int_divides:int->int->bool) (a0:int) (d:int)
       ==> ~(int_divides:int->int->bool) (a0:int)
            ((int_add:int->int->int)
             ((int_add:int->int->int) (x:int) (a1:int))
            ((int_mul:int->int->int) (c:int) (d:int))) =
           ~(int_divides:int->int->bool) (a0:int)
            ((int_add:int->int->int) (x:int) (a1:int))) [2]
    by MESON_TAC [DIVIDES_LMUL; DIVIDES_ADD_REVL; DIVIDES_ADD];
  (!(a0:int) (a1:int) (c:int) (d:int) (x:int).
       (int_divides:int->int->bool) (a0:int) (d:int)
       ==> (int_divides:int->int->bool) (a0:int)
           ((int_add:int->int->int)
            ((int_add:int->int->int) (x:int)
            ((int_mul:int->int->int) (c:int) (d:int)))
           (a1:int)) =
           (int_divides:int->int->bool) (a0:int)
           ((int_add:int->int->int) (x:int) (a1:int))) /\
  (!(a0:int) (a1:int) (c:int) (d:int) (x:int).
       (int_divides:int->int->bool) (a0:int) (d:int)
       ==> ~(int_divides:int->int->bool) (a0:int)
            ((int_add:int->int->int)
             ((int_add:int->int->int) (x:int)
             ((int_mul:int->int->int) (c:int) (d:int)))
            (a1:int)) =
           ~(int_divides:int->int->bool) (a0:int)
            ((int_add:int->int->int) (x:int) (a1:int))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [INT_ARITH (parse_term "(x + d) + y = (x + y) + d")]),2;
  (!(a:int) (c:int) (d:int) (x:int).
       (alldivide:int->cform->bool) (d:int) ((Lt:int->cform) (a:int))
       ==> (interp:int->cform->bool)
           ((int_add:int->int->int) (x:int)
           ((int_mul:int->int->int) (c:int) (d:int)))
           ((minusinf:cform->cform) ((Lt:int->cform) (a:int))) =
           (interp:int->cform->bool) (x:int)
           ((minusinf:cform->cform) ((Lt:int->cform) (a:int)))) /\
  (!(a:int) (c:int) (d:int) (x:int).
       (alldivide:int->cform->bool) (d:int) ((Gt:int->cform) (a:int))
       ==> (interp:int->cform->bool)
           ((int_add:int->int->int) (x:int)
           ((int_mul:int->int->int) (c:int) (d:int)))
           ((minusinf:cform->cform) ((Gt:int->cform) (a:int))) =
           (interp:int->cform->bool) (x:int)
           ((minusinf:cform->cform) ((Gt:int->cform) (a:int)))) /\
  (!(a:int) (c:int) (d:int) (x:int).
       (alldivide:int->cform->bool) (d:int) ((Eq:int->cform) (a:int))
       ==> (interp:int->cform->bool)
           ((int_add:int->int->int) (x:int)
           ((int_mul:int->int->int) (c:int) (d:int)))
           ((minusinf:cform->cform) ((Eq:int->cform) (a:int))) =
           (interp:int->cform->bool) (x:int)
           ((minusinf:cform->cform) ((Eq:int->cform) (a:int)))) /\
  (!(a:int) (c:int) (d:int) (x:int).
       (alldivide:int->cform->bool) (d:int) ((Ne:int->cform) (a:int))
       ==> (interp:int->cform->bool)
           ((int_add:int->int->int) (x:int)
           ((int_mul:int->int->int) (c:int) (d:int)))
           ((minusinf:cform->cform) ((Ne:int->cform) (a:int))) =
           (interp:int->cform->bool) (x:int)
           ((minusinf:cform->cform) ((Ne:int->cform) (a:int)))) /\
  (!(a0:int) (a1:int) (c:int) (d:int) (x:int).
       (alldivide:int->cform->bool) (d:int)
       ((Divides:int->int->cform) (a0:int) (a1:int))
       ==> (interp:int->cform->bool)
           ((int_add:int->int->int) (x:int)
           ((int_mul:int->int->int) (c:int) (d:int)))
           ((minusinf:cform->cform)
           ((Divides:int->int->cform) (a0:int) (a1:int))) =
           (interp:int->cform->bool) (x:int)
           ((minusinf:cform->cform)
           ((Divides:int->int->cform) (a0:int) (a1:int)))) /\
  (!(a0:int) (a1:int) (c:int) (d:int) (x:int).
       (alldivide:int->cform->bool) (d:int)
       ((Ndivides:int->int->cform) (a0:int) (a1:int))
       ==> (interp:int->cform->bool)
           ((int_add:int->int->int) (x:int)
           ((int_mul:int->int->int) (c:int) (d:int)))
           ((minusinf:cform->cform)
           ((Ndivides:int->int->cform) (a0:int) (a1:int))) =
           (interp:int->cform->bool) (x:int)
           ((minusinf:cform->cform)
           ((Ndivides:int->int->cform) (a0:int) (a1:int)))) /\
  (!(a0:cform) (a1:cform).
       (!(c:int) (d:int) (x:int).
            (alldivide:int->cform->bool) (d:int) (a0:cform)
            ==> (interp:int->cform->bool)
                ((int_add:int->int->int) (x:int)
                ((int_mul:int->int->int) (c:int) (d:int)))
                ((minusinf:cform->cform) (a0:cform)) =
                (interp:int->cform->bool) (x:int)
                ((minusinf:cform->cform) (a0:cform))) /\
       (!(c:int) (d:int) (x:int).
            (alldivide:int->cform->bool) (d:int) (a1:cform)
            ==> (interp:int->cform->bool)
                ((int_add:int->int->int) (x:int)
                ((int_mul:int->int->int) (c:int) (d:int)))
                ((minusinf:cform->cform) (a1:cform)) =
                (interp:int->cform->bool) (x:int)
                ((minusinf:cform->cform) (a1:cform)))
       ==> (!(c:int) (d:int) (x:int).
                (alldivide:int->cform->bool) (d:int)
                ((And:cform->cform->cform) (a0:cform) (a1:cform))
                ==> (interp:int->cform->bool)
                    ((int_add:int->int->int) (x:int)
                    ((int_mul:int->int->int) (c:int) (d:int)))
                    ((minusinf:cform->cform)
                    ((And:cform->cform->cform) (a0:cform) (a1:cform))) =
                    (interp:int->cform->bool) (x:int)
                    ((minusinf:cform->cform)
                    ((And:cform->cform->cform) (a0:cform) (a1:cform))))) /\
  (!(a0:cform) (a1:cform).
       (!(c:int) (d:int) (x:int).
            (alldivide:int->cform->bool) (d:int) (a0:cform)
            ==> (interp:int->cform->bool)
                ((int_add:int->int->int) (x:int)
                ((int_mul:int->int->int) (c:int) (d:int)))
                ((minusinf:cform->cform) (a0:cform)) =
                (interp:int->cform->bool) (x:int)
                ((minusinf:cform->cform) (a0:cform))) /\
       (!(c:int) (d:int) (x:int).
            (alldivide:int->cform->bool) (d:int) (a1:cform)
            ==> (interp:int->cform->bool)
                ((int_add:int->int->int) (x:int)
                ((int_mul:int->int->int) (c:int) (d:int)))
                ((minusinf:cform->cform) (a1:cform)) =
                (interp:int->cform->bool) (x:int)
                ((minusinf:cform->cform) (a1:cform)))
       ==> (!(c:int) (d:int) (x:int).
                (alldivide:int->cform->bool) (d:int)
                ((Or:cform->cform->cform) (a0:cform) (a1:cform))
                ==> (interp:int->cform->bool)
                    ((int_add:int->int->int) (x:int)
                    ((int_mul:int->int->int) (c:int) (d:int)))
                    ((minusinf:cform->cform)
                    ((Or:cform->cform->cform) (a0:cform) (a1:cform))) =
                    (interp:int->cform->bool) (x:int)
                    ((minusinf:cform->cform)
                    ((Or:cform->cform->cform) (a0:cform) (a1:cform))))) /\
  (!(a:bool) (c:int) (d:int) (x:int).
       (alldivide:int->cform->bool) (d:int)
       ((Nox:bool->cform) (a:bool))
       ==> (interp:int->cform->bool)
           ((int_add:int->int->int) (x:int)
           ((int_mul:int->int->int) (c:int) (d:int)))
           ((minusinf:cform->cform) ((Nox:bool->cform) (a:bool))) =
           (interp:int->cform->bool) (x:int)
           ((minusinf:cform->cform) ((Nox:bool->cform) (a:bool)))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [interp; minusinf; alldivide]),3;
  !(p:cform) (c:int) (d:int) (x:int).
      (alldivide:int->cform->bool) (d:int) (p:cform)
      ==> (interp:int->cform->bool)
          ((int_add:int->int->int) (x:int)
          ((int_mul:int->int->int) (c:int) (d:int)))
          ((minusinf:cform->cform) (p:cform)) =
          (interp:int->cform->bool) (x:int)
          ((minusinf:cform->cform) (p:cform)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC cform_INDUCT),4;
qed by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV SYM_CONV)),5;
|miz}));;

let NOMINIMAL_EQUIV = Miz3_inline.prove
 (`alldivide d p /\ &0 < d
   ==> ((!y. ?x. x < y /\ interp x p) <=>
        ?j. &1 <= j /\ j <= d /\ interp j (minusinf p))`,
  ("@binding:Examples/cooper.ml:248:4:NOMINIMAL_EQUIV:0", {miz|parameter d be int;
parameter p be cform;
(alldivide:int->cform->bool) (d:int) (p:cform) /\
(int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
==> (!(y:int).
         ?(x:int).
             (int_lt:int->int->bool) (x:int) (y:int) /\
             (interp:int->cform->bool) (x:int) (p:cform)) =
    (?(j:int).
         (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
         (int_le:int->int->bool) (j:int) (d:int) /\
         (interp:int->cform->bool) (j:int)
         ((minusinf:cform->cform) (p:cform))) [1] by ASM_MESON_TAC
  [MINUSINF_LEMMA;
  MINUSINF_REPEATS;
  INT_DOWN_MUL_LT;
  INT_DOWN2;
  INT_MOD_LEMMA];
|miz}));;

let BDISJ_REPEATS_LEMMA = Miz3_inline.prove
 (`!d p. alldivide d p /\ &0 < d
         ==> !x. interp x p /\ ~(interp (x - d) p)
                 ==> ?j b. &1 <= j /\ j <= d /\ b IN bset p /\ (x = b + j)`,
  ("@binding:Examples/cooper.ml:255:4:BDISJ_REPEATS_LEMMA:0", {miz|!(d:int) (p:cform).
    (alldivide:int->cform->bool) (d:int) (p:cform) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
    ==> (!(x:int).
             (interp:int->cform->bool) (x:int) (p:cform) /\
             ~(interp:int->cform->bool)
              ((int_sub:int->int->int) (x:int) (d:int))
              (p:cform)
             ==> (?(j:int) (b:int).
                      (int_le:int->int->bool) ((int_of_num:num->int)1)
                      (j:int) /\
                      (int_le:int->int->bool) (j:int) (d:int) /\
                      (b:int) IN (bset:cform->int->bool) (p:cform) /\
                      (x:int) = (int_add:int->int->int) (b:int) (j:int))) [1]
proof
  let d be int;
  (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
  ==> (!(p:cform).
           (alldivide:int->cform->bool) (d:int) (p:cform)
           ==> (!(x:int).
                    (interp:int->cform->bool) (x:int) (p:cform) /\
                    ~(interp:int->cform->bool)
                     ((int_sub:int->int->int) (x:int) (d:int))
                     (p:cform)
                    ==> (?(j:int) (b:int).
                             (int_le:int->int->bool)
                             ((int_of_num:num->int)1)
                             (j:int) /\
                             (int_le:int->int->bool) (j:int) (d:int) /\
                             (b:int) IN
                             (bset:cform->int->bool) (p:cform) /\
                             (x:int) =
                             (int_add:int->int->int) (b:int) (j:int)))) [2]
  proof
    assume (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int) [3];
    !(x:int) (a:int).
        ~(int_lt:int->int->bool)
         ((int_add:int->int->int)
          ((int_sub:int->int->int) (x:int) (d:int))
         (a:int))
         ((int_of_num:num->int)0)
        ==> (int_lt:int->int->bool)
            ((int_add:int->int->int) (x:int) (a:int))
            ((int_of_num:num->int)0)
        ==> (F:bool) [4]
    proof
      let x a be int;
      assume ~(int_lt:int->int->bool)
              ((int_add:int->int->int)
               ((int_sub:int->int->int) (x:int) (d:int))
              (a:int))
              ((int_of_num:num->int)0) [5];
      assume (int_lt:int->int->bool)
             ((int_add:int->int->int) (x:int) (a:int))
             ((int_of_num:num->int)0) [6];
      ~(~(int_lt:int->int->bool)
         ((int_add:int->int->int)
          ((int_sub:int->int->int) (x:int) (d:int))
         (a:int))
         ((int_of_num:num->int)0) /\
        (int_lt:int->int->bool)
        ((int_add:int->int->int) (x:int) (a:int))
        ((int_of_num:num->int)0) /\
        (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)) [7]
        by INT_ARITH_TAC;
      ~(int_lt:int->int->bool)
       ((int_add:int->int->int)
        ((int_sub:int->int->int) (x:int) (d:int))
       (a:int))
       ((int_of_num:num->int)0) /\
      (int_lt:int->int->bool) ((int_add:int->int->int) (x:int) (a:int))
      ((int_of_num:num->int)0) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
      ==> (F:bool) [8]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_SING]),7;
      (F:bool) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),3,6,5,8;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),3,6,5,9;
    !(a:int) (x:int).
        ~(int_gt:int->int->bool)
         ((int_add:int->int->int)
          ((int_sub:int->int->int) (x:int) (d:int))
         (a:int))
         ((int_of_num:num->int)0)
        ==> (int_gt:int->int->bool)
            ((int_add:int->int->int) (x:int) (a:int))
            ((int_of_num:num->int)0)
        ==> (?(j:int) (b:int).
                 (int_le:int->int->bool) ((int_of_num:num->int)1)
                 (j:int) /\
                 (int_le:int->int->bool) (j:int) (d:int) /\
                 (b:int) IN {(int_neg:int->int) (a:int)} /\
                 (x:int) = (int_add:int->int->int) (b:int) (j:int)) [10]
    proof
      let a x be int;
      assume ~(int_gt:int->int->bool)
              ((int_add:int->int->int)
               ((int_sub:int->int->int) (x:int) (d:int))
              (a:int))
              ((int_of_num:num->int)0) [11];
      assume (int_gt:int->int->bool)
             ((int_add:int->int->int) (x:int) (a:int))
             ((int_of_num:num->int)0) [12];
      ~(int_gt:int->int->bool)
       ((int_add:int->int->int)
        ((int_sub:int->int->int) (x:int) (d:int))
       (a:int))
       ((int_of_num:num->int)0) /\
      (int_gt:int->int->bool) ((int_add:int->int->int) (x:int) (a:int))
      ((int_of_num:num->int)0) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
      ==> (int_le:int->int->bool) ((int_of_num:num->int)1)
          ((int_add:int->int->int) (x:int) (a:int)) /\
          (int_le:int->int->bool)
          ((int_add:int->int->int) (x:int) (a:int))
          (d:int) /\
          (x:int) =
          (int_add:int->int->int) ((int_neg:int->int) (a:int))
          ((int_add:int->int->int) (x:int) (a:int)) [13]
        by INT_ARITH_TAC;
      ~(int_gt:int->int->bool)
       ((int_add:int->int->int)
        ((int_sub:int->int->int) (x:int) (d:int))
       (a:int))
       ((int_of_num:num->int)0) /\
      (int_gt:int->int->bool) ((int_add:int->int->int) (x:int) (a:int))
      ((int_of_num:num->int)0) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
      ==> (int_le:int->int->bool) ((int_of_num:num->int)1)
          ((int_add:int->int->int) (x:int) (a:int)) /\
          (int_le:int->int->bool)
          ((int_add:int->int->int) (x:int) (a:int))
          (d:int) /\
          (int_neg:int->int) (a:int) IN {(int_neg:int->int) (a:int)} /\
          (x:int) =
          (int_add:int->int->int) ((int_neg:int->int) (a:int))
          ((int_add:int->int->int) (x:int) (a:int)) [14]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_SING]),13;
      (int_le:int->int->bool) ((int_of_num:num->int)1)
      ((int_add:int->int->int) (x:int) (a:int)) /\
      (int_le:int->int->bool) ((int_add:int->int->int) (x:int) (a:int))
      (d:int) /\
      (int_neg:int->int) (a:int) IN {(int_neg:int->int) (a:int)} /\
      (x:int) =
      (int_add:int->int->int) ((int_neg:int->int) (a:int))
      ((int_add:int->int->int) (x:int) (a:int)) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),3,12,11,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "x + a"; parse_term "--a"]),3,12,11,15;
    !(a:int) (x:int).
        ~((int_add:int->int->int)
          ((int_sub:int->int->int) (x:int) (d:int))
          (a:int) =
          (int_of_num:num->int)0)
        ==> (int_add:int->int->int) (x:int) (a:int) =
            (int_of_num:num->int)0
        ==> (?(j:int) (b:int).
                 (int_le:int->int->bool) ((int_of_num:num->int)1)
                 (j:int) /\
                 (int_le:int->int->bool) (j:int) (d:int) /\
                 (b:int) IN
                 {(int_neg:int->int)
                  ((int_add:int->int->int) (a:int)
                  ((int_of_num:num->int)1))} /\
                 (x:int) = (int_add:int->int->int) (b:int) (j:int)) [16]
    proof
      let a x be int;
      assume ~((int_add:int->int->int)
               ((int_sub:int->int->int) (x:int) (d:int))
               (a:int) =
               (int_of_num:num->int)0) [17];
      assume (int_add:int->int->int) (x:int) (a:int) =
             (int_of_num:num->int)0 [18];
      ~((int_add:int->int->int)
        ((int_sub:int->int->int) (x:int) (d:int))
        (a:int) =
        (int_of_num:num->int)0) /\
      (int_add:int->int->int) (x:int) (a:int) = (int_of_num:num->int)0 /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
      ==> (int_le:int->int->bool) ((int_of_num:num->int)1)
          ((int_of_num:num->int)1) /\
          (int_le:int->int->bool) ((int_of_num:num->int)1) (d:int) /\
          (int_sub:int->int->int) ((int_neg:int->int) (a:int))
          ((int_of_num:num->int)1) =
          (int_neg:int->int)
          ((int_add:int->int->int) (a:int) ((int_of_num:num->int)1)) /\
          (x:int) =
          (int_add:int->int->int)
          ((int_sub:int->int->int) ((int_neg:int->int) (a:int))
          ((int_of_num:num->int)1))
          ((int_of_num:num->int)1) [19] by INT_ARITH_TAC;
      ~((int_add:int->int->int)
        ((int_sub:int->int->int) (x:int) (d:int))
        (a:int) =
        (int_of_num:num->int)0) /\
      (int_add:int->int->int) (x:int) (a:int) = (int_of_num:num->int)0 /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
      ==> (int_le:int->int->bool) ((int_of_num:num->int)1)
          ((int_of_num:num->int)1) /\
          (int_le:int->int->bool) ((int_of_num:num->int)1) (d:int) /\
          (int_sub:int->int->int) ((int_neg:int->int) (a:int))
          ((int_of_num:num->int)1) IN
          {(int_neg:int->int)
           ((int_add:int->int->int) (a:int) ((int_of_num:num->int)1))} /\
          (x:int) =
          (int_add:int->int->int)
          ((int_sub:int->int->int) ((int_neg:int->int) (a:int))
          ((int_of_num:num->int)1))
          ((int_of_num:num->int)1) [20]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_SING]),19;
      (int_le:int->int->bool) ((int_of_num:num->int)1)
      ((int_of_num:num->int)1) /\
      (int_le:int->int->bool) ((int_of_num:num->int)1) (d:int) /\
      (int_sub:int->int->int) ((int_neg:int->int) (a:int))
      ((int_of_num:num->int)1) IN
      {(int_neg:int->int)
       ((int_add:int->int->int) (a:int) ((int_of_num:num->int)1))} /\
      (x:int) =
      (int_add:int->int->int)
      ((int_sub:int->int->int) ((int_neg:int->int) (a:int))
      ((int_of_num:num->int)1))
      ((int_of_num:num->int)1) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),3,18,17,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "&1"; parse_term "--a - &1"]),3,18,17,21;
    !(a:int) (x:int).
        (int_add:int->int->int)
        ((int_sub:int->int->int) (x:int) (d:int))
        (a:int) =
        (int_of_num:num->int)0
        ==> ~((int_add:int->int->int) (x:int) (a:int) =
              (int_of_num:num->int)0)
        ==> (?(j:int) (b:int).
                 (int_le:int->int->bool) ((int_of_num:num->int)1)
                 (j:int) /\
                 (int_le:int->int->bool) (j:int) (d:int) /\
                 (b:int) IN {(int_neg:int->int) (a:int)} /\
                 (x:int) = (int_add:int->int->int) (b:int) (j:int)) [22]
    proof
      let a x be int;
      assume (int_add:int->int->int)
             ((int_sub:int->int->int) (x:int) (d:int))
             (a:int) =
             (int_of_num:num->int)0 [23];
      assume ~((int_add:int->int->int) (x:int) (a:int) =
               (int_of_num:num->int)0) [24];
      (int_add:int->int->int) ((int_sub:int->int->int) (x:int) (d:int))
      (a:int) =
      (int_of_num:num->int)0 /\
      ~((int_add:int->int->int) (x:int) (a:int) =
        (int_of_num:num->int)0) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
      ==> (int_le:int->int->bool) ((int_of_num:num->int)1) (d:int) /\
          (int_le:int->int->bool) (d:int) (d:int) /\
          (x:int) =
          (int_add:int->int->int) ((int_neg:int->int) (a:int)) (d:int) [25]
        by INT_ARITH_TAC;
      (int_add:int->int->int) ((int_sub:int->int->int) (x:int) (d:int))
      (a:int) =
      (int_of_num:num->int)0 /\
      ~((int_add:int->int->int) (x:int) (a:int) =
        (int_of_num:num->int)0) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
      ==> (int_le:int->int->bool) ((int_of_num:num->int)1) (d:int) /\
          (int_le:int->int->bool) (d:int) (d:int) /\
          (int_neg:int->int) (a:int) IN {(int_neg:int->int) (a:int)} /\
          (x:int) =
          (int_add:int->int->int) ((int_neg:int->int) (a:int)) (d:int) [26]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_SING]),25;
      (int_le:int->int->bool) ((int_of_num:num->int)1) (d:int) /\
      (int_le:int->int->bool) (d:int) (d:int) /\
      (int_neg:int->int) (a:int) IN {(int_neg:int->int) (a:int)} /\
      (x:int) =
      (int_add:int->int->int) ((int_neg:int->int) (a:int)) (d:int) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),3,24,23,26;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "d:int"; parse_term "--a"]),3,24,23,27;
    !(x:int) (a1:int) (a0:int).
        ~(int_divides:int->int->bool) (a0:int)
         ((int_add:int->int->int)
          ((int_sub:int->int->int) (x:int) (d:int))
         (a1:int))
        ==> (int_divides:int->int->bool) (a0:int)
            ((int_add:int->int->int) (x:int) (a1:int))
        ==> (int_divides:int->int->bool) (a0:int) (d:int)
        ==> (F:bool) [28]
    proof
      let x a1 a0 be int;
      assume ~(int_divides:int->int->bool) (a0:int)
              ((int_add:int->int->int)
               ((int_sub:int->int->int) (x:int) (d:int))
              (a1:int)) [29];
      assume (int_divides:int->int->bool) (a0:int)
             ((int_add:int->int->int) (x:int) (a1:int)) [30];
      assume (int_divides:int->int->bool) (a0:int) (d:int) [31];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC
  [INT_ARITH (parse_term "(x - y) + z = (x + z) - y"); DIVIDES_SUB]),3,31,30,29;
    !(x:int) (a1:int) (a0:int).
        (int_divides:int->int->bool) (a0:int)
        ((int_add:int->int->int)
         ((int_sub:int->int->int) (x:int) (d:int))
        (a1:int))
        ==> ~(int_divides:int->int->bool) (a0:int)
             ((int_add:int->int->int) (x:int) (a1:int))
        ==> (int_divides:int->int->bool) (a0:int) (d:int)
        ==> (F:bool) [32]
    proof
      let x a1 a0 be int;
      assume (int_divides:int->int->bool) (a0:int)
             ((int_add:int->int->int)
              ((int_sub:int->int->int) (x:int) (d:int))
             (a1:int)) [33];
      assume ~(int_divides:int->int->bool) (a0:int)
              ((int_add:int->int->int) (x:int) (a1:int)) [34];
      assume (int_divides:int->int->bool) (a0:int) (d:int) [35];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC
  [INT_ARITH (parse_term "(x - y) + z = (x + z) - y");
  INT_ARITH (parse_term "(x - y) + y = x");
  DIVIDES_ADD]),3,35,34,33;
    (!(a:int) (x:int).
         ~((int_lt:int->int->bool)
           ((int_add:int->int->int) (x:int) (a:int))
           ((int_of_num:num->int)0) /\
           ~(int_lt:int->int->bool)
            ((int_add:int->int->int)
             ((int_sub:int->int->int) (x:int) (d:int))
            (a:int))
            ((int_of_num:num->int)0))) /\
    (!(a:int) (x:int).
         (int_gt:int->int->bool)
         ((int_add:int->int->int) (x:int) (a:int))
         ((int_of_num:num->int)0) /\
         ~(int_gt:int->int->bool)
          ((int_add:int->int->int)
           ((int_sub:int->int->int) (x:int) (d:int))
          (a:int))
          ((int_of_num:num->int)0)
         ==> (?(j:int) (b:int).
                  (int_le:int->int->bool) ((int_of_num:num->int)1)
                  (j:int) /\
                  (int_le:int->int->bool) (j:int) (d:int) /\
                  (b:int) IN {(int_neg:int->int) (a:int)} /\
                  (x:int) = (int_add:int->int->int) (b:int) (j:int))) /\
    (!(a:int) (x:int).
         (int_add:int->int->int) (x:int) (a:int) =
         (int_of_num:num->int)0 /\
         ~((int_add:int->int->int)
           ((int_sub:int->int->int) (x:int) (d:int))
           (a:int) =
           (int_of_num:num->int)0)
         ==> (?(j:int) (b:int).
                  (int_le:int->int->bool) ((int_of_num:num->int)1)
                  (j:int) /\
                  (int_le:int->int->bool) (j:int) (d:int) /\
                  (b:int) IN
                  {(int_neg:int->int)
                   ((int_add:int->int->int) (a:int)
                   ((int_of_num:num->int)1))} /\
                  (x:int) = (int_add:int->int->int) (b:int) (j:int))) /\
    (!(a:int) (x:int).
         ~((int_add:int->int->int) (x:int) (a:int) =
           (int_of_num:num->int)0) /\
         (int_add:int->int->int)
         ((int_sub:int->int->int) (x:int) (d:int))
         (a:int) =
         (int_of_num:num->int)0
         ==> (?(j:int) (b:int).
                  (int_le:int->int->bool) ((int_of_num:num->int)1)
                  (j:int) /\
                  (int_le:int->int->bool) (j:int) (d:int) /\
                  (b:int) IN {(int_neg:int->int) (a:int)} /\
                  (x:int) = (int_add:int->int->int) (b:int) (j:int))) /\
    (!(a0:int) (a1:int).
         (int_divides:int->int->bool) (a0:int) (d:int)
         ==> (!(x:int).
                  ~((int_divides:int->int->bool) (a0:int)
                    ((int_add:int->int->int) (x:int) (a1:int)) /\
                    ~(int_divides:int->int->bool) (a0:int)
                     ((int_add:int->int->int)
                      ((int_sub:int->int->int) (x:int) (d:int))
                     (a1:int))))) /\
    (!(a0:int) (a1:int).
         (int_divides:int->int->bool) (a0:int) (d:int)
         ==> (!(x:int).
                  ~(~(int_divides:int->int->bool) (a0:int)
                     ((int_add:int->int->int) (x:int) (a1:int)) /\
                    (int_divides:int->int->bool) (a0:int)
                    ((int_add:int->int->int)
                     ((int_sub:int->int->int) (x:int) (d:int))
                    (a1:int))))) [36]
      by MIZ3_HOL_BRANCHES [""] 6 (REPEAT STRIP_TAC),3,4,10,16,22,28,32;
    (!(a0:cform) (a1:cform).
         ((alldivide:int->cform->bool) (d:int) (a0:cform)
          ==> (!(x:int).
                   (interp:int->cform->bool) (x:int) (a0:cform) /\
                   ~(interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a0:cform)
                   ==> (?(j:int) (b:int).
                            (int_le:int->int->bool)
                            ((int_of_num:num->int)1)
                            (j:int) /\
                            (int_le:int->int->bool) (j:int) (d:int) /\
                            (b:int) IN
                            (bset:cform->int->bool) (a0:cform) /\
                            (x:int) =
                            (int_add:int->int->int) (b:int) (j:int)))) /\
         ((alldivide:int->cform->bool) (d:int) (a1:cform)
          ==> (!(x:int).
                   (interp:int->cform->bool) (x:int) (a1:cform) /\
                   ~(interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a1:cform)
                   ==> (?(j:int) (b:int).
                            (int_le:int->int->bool)
                            ((int_of_num:num->int)1)
                            (j:int) /\
                            (int_le:int->int->bool) (j:int) (d:int) /\
                            (b:int) IN
                            (bset:cform->int->bool) (a1:cform) /\
                            (x:int) =
                            (int_add:int->int->int) (b:int) (j:int))))
         ==> (alldivide:int->cform->bool) (d:int) (a0:cform) /\
             (alldivide:int->cform->bool) (d:int) (a1:cform)
         ==> (!(x:int).
                  ((interp:int->cform->bool) (x:int) (a0:cform) /\
                   (interp:int->cform->bool) (x:int) (a1:cform)) /\
                  ~((interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a0:cform) /\
                    (interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a1:cform))
                  ==> (?(j:int) (b:int).
                           (int_le:int->int->bool)
                           ((int_of_num:num->int)1)
                           (j:int) /\
                           (int_le:int->int->bool) (j:int) (d:int) /\
                           (b:int) IN
                           (bset:cform->int->bool) (a0:cform) UNION
                           (bset:cform->int->bool) (a1:cform) /\
                           (x:int) =
                           (int_add:int->int->int) (b:int) (j:int)))) /\
    (!(a0:cform) (a1:cform).
         ((alldivide:int->cform->bool) (d:int) (a0:cform)
          ==> (!(x:int).
                   (interp:int->cform->bool) (x:int) (a0:cform) /\
                   ~(interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a0:cform)
                   ==> (?(j:int) (b:int).
                            (int_le:int->int->bool)
                            ((int_of_num:num->int)1)
                            (j:int) /\
                            (int_le:int->int->bool) (j:int) (d:int) /\
                            (b:int) IN
                            (bset:cform->int->bool) (a0:cform) /\
                            (x:int) =
                            (int_add:int->int->int) (b:int) (j:int)))) /\
         ((alldivide:int->cform->bool) (d:int) (a1:cform)
          ==> (!(x:int).
                   (interp:int->cform->bool) (x:int) (a1:cform) /\
                   ~(interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a1:cform)
                   ==> (?(j:int) (b:int).
                            (int_le:int->int->bool)
                            ((int_of_num:num->int)1)
                            (j:int) /\
                            (int_le:int->int->bool) (j:int) (d:int) /\
                            (b:int) IN
                            (bset:cform->int->bool) (a1:cform) /\
                            (x:int) =
                            (int_add:int->int->int) (b:int) (j:int))))
         ==> (alldivide:int->cform->bool) (d:int) (a0:cform) /\
             (alldivide:int->cform->bool) (d:int) (a1:cform)
         ==> (!(x:int).
                  ((interp:int->cform->bool) (x:int) (a0:cform) \/
                   (interp:int->cform->bool) (x:int) (a1:cform)) /\
                  ~((interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a0:cform) \/
                    (interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a1:cform))
                  ==> (?(j:int) (b:int).
                           (int_le:int->int->bool)
                           ((int_of_num:num->int)1)
                           (j:int) /\
                           (int_le:int->int->bool) (j:int) (d:int) /\
                           (b:int) IN
                           (bset:cform->int->bool) (a0:cform) UNION
                           (bset:cform->int->bool) (a1:cform) /\
                           (x:int) =
                           (int_add:int->int->int) (b:int) (j:int)))) /\
    (!(a:bool). ~((a:bool) /\ ~(a:bool))) [37] by MIZ3_HOL_CONTEXT [""] (SIMP_TAC
  [TAUT (parse_term "~a \\/ a");
  TAUT (parse_term "(a \\/ b) /\\ c <=> a /\\ c \\/ b /\\ c");
  TAUT (parse_term "a /\\ (b \\/ c) <=> a /\\ b \\/ a /\\ c");
  TAUT (parse_term "a \\/ b ==> c <=> (a ==> c) /\\ (b ==> c)");
  DE_MORGAN_THM;
  IN_UNION;
  EXISTS_OR_THM;
  FORALL_AND_THM]),3;
    ((!(a:int) (x:int).
          ~((int_lt:int->int->bool)
            ((int_add:int->int->int) (x:int) (a:int))
            ((int_of_num:num->int)0) /\
            ~(int_lt:int->int->bool)
             ((int_add:int->int->int)
              ((int_sub:int->int->int) (x:int) (d:int))
             (a:int))
             ((int_of_num:num->int)0))) /\
     (!(a:int) (x:int).
          (int_gt:int->int->bool)
          ((int_add:int->int->int) (x:int) (a:int))
          ((int_of_num:num->int)0) /\
          ~(int_gt:int->int->bool)
           ((int_add:int->int->int)
            ((int_sub:int->int->int) (x:int) (d:int))
           (a:int))
           ((int_of_num:num->int)0)
          ==> (?(j:int) (b:int).
                   (int_le:int->int->bool) ((int_of_num:num->int)1)
                   (j:int) /\
                   (int_le:int->int->bool) (j:int) (d:int) /\
                   (b:int) IN {(int_neg:int->int) (a:int)} /\
                   (x:int) = (int_add:int->int->int) (b:int) (j:int))) /\
     (!(a:int) (x:int).
          (int_add:int->int->int) (x:int) (a:int) =
          (int_of_num:num->int)0 /\
          ~((int_add:int->int->int)
            ((int_sub:int->int->int) (x:int) (d:int))
            (a:int) =
            (int_of_num:num->int)0)
          ==> (?(j:int) (b:int).
                   (int_le:int->int->bool) ((int_of_num:num->int)1)
                   (j:int) /\
                   (int_le:int->int->bool) (j:int) (d:int) /\
                   (b:int) IN
                   {(int_neg:int->int)
                    ((int_add:int->int->int) (a:int)
                    ((int_of_num:num->int)1))} /\
                   (x:int) = (int_add:int->int->int) (b:int) (j:int))) /\
     (!(a:int) (x:int).
          ~((int_add:int->int->int) (x:int) (a:int) =
            (int_of_num:num->int)0) /\
          (int_add:int->int->int)
          ((int_sub:int->int->int) (x:int) (d:int))
          (a:int) =
          (int_of_num:num->int)0
          ==> (?(j:int) (b:int).
                   (int_le:int->int->bool) ((int_of_num:num->int)1)
                   (j:int) /\
                   (int_le:int->int->bool) (j:int) (d:int) /\
                   (b:int) IN {(int_neg:int->int) (a:int)} /\
                   (x:int) = (int_add:int->int->int) (b:int) (j:int))) /\
     (!(a0:int) (a1:int).
          (int_divides:int->int->bool) (a0:int) (d:int)
          ==> (!(x:int).
                   ~((int_divides:int->int->bool) (a0:int)
                     ((int_add:int->int->int) (x:int) (a1:int)) /\
                     ~(int_divides:int->int->bool) (a0:int)
                      ((int_add:int->int->int)
                       ((int_sub:int->int->int) (x:int) (d:int))
                      (a1:int))))) /\
     (!(a0:int) (a1:int).
          (int_divides:int->int->bool) (a0:int) (d:int)
          ==> (!(x:int).
                   ~(~(int_divides:int->int->bool) (a0:int)
                      ((int_add:int->int->int) (x:int) (a1:int)) /\
                     (int_divides:int->int->bool) (a0:int)
                     ((int_add:int->int->int)
                      ((int_sub:int->int->int) (x:int) (d:int))
                     (a1:int)))))) /\
    (!(a0:cform) (a1:cform).
         ((alldivide:int->cform->bool) (d:int) (a0:cform)
          ==> (!(x:int).
                   (interp:int->cform->bool) (x:int) (a0:cform) /\
                   ~(interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a0:cform)
                   ==> (?(j:int) (b:int).
                            (int_le:int->int->bool)
                            ((int_of_num:num->int)1)
                            (j:int) /\
                            (int_le:int->int->bool) (j:int) (d:int) /\
                            (b:int) IN
                            (bset:cform->int->bool) (a0:cform) /\
                            (x:int) =
                            (int_add:int->int->int) (b:int) (j:int)))) /\
         ((alldivide:int->cform->bool) (d:int) (a1:cform)
          ==> (!(x:int).
                   (interp:int->cform->bool) (x:int) (a1:cform) /\
                   ~(interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a1:cform)
                   ==> (?(j:int) (b:int).
                            (int_le:int->int->bool)
                            ((int_of_num:num->int)1)
                            (j:int) /\
                            (int_le:int->int->bool) (j:int) (d:int) /\
                            (b:int) IN
                            (bset:cform->int->bool) (a1:cform) /\
                            (x:int) =
                            (int_add:int->int->int) (b:int) (j:int))))
         ==> (alldivide:int->cform->bool) (d:int) (a0:cform) /\
             (alldivide:int->cform->bool) (d:int) (a1:cform)
         ==> (!(x:int).
                  ((interp:int->cform->bool) (x:int) (a0:cform) /\
                   (interp:int->cform->bool) (x:int) (a1:cform)) /\
                  ~((interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a0:cform) /\
                    (interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a1:cform))
                  ==> (?(j:int) (b:int).
                           (int_le:int->int->bool)
                           ((int_of_num:num->int)1)
                           (j:int) /\
                           (int_le:int->int->bool) (j:int) (d:int) /\
                           (b:int) IN
                           (bset:cform->int->bool) (a0:cform) UNION
                           (bset:cform->int->bool) (a1:cform) /\
                           (x:int) =
                           (int_add:int->int->int) (b:int) (j:int)))) /\
    (!(a0:cform) (a1:cform).
         ((alldivide:int->cform->bool) (d:int) (a0:cform)
          ==> (!(x:int).
                   (interp:int->cform->bool) (x:int) (a0:cform) /\
                   ~(interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a0:cform)
                   ==> (?(j:int) (b:int).
                            (int_le:int->int->bool)
                            ((int_of_num:num->int)1)
                            (j:int) /\
                            (int_le:int->int->bool) (j:int) (d:int) /\
                            (b:int) IN
                            (bset:cform->int->bool) (a0:cform) /\
                            (x:int) =
                            (int_add:int->int->int) (b:int) (j:int)))) /\
         ((alldivide:int->cform->bool) (d:int) (a1:cform)
          ==> (!(x:int).
                   (interp:int->cform->bool) (x:int) (a1:cform) /\
                   ~(interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a1:cform)
                   ==> (?(j:int) (b:int).
                            (int_le:int->int->bool)
                            ((int_of_num:num->int)1)
                            (j:int) /\
                            (int_le:int->int->bool) (j:int) (d:int) /\
                            (b:int) IN
                            (bset:cform->int->bool) (a1:cform) /\
                            (x:int) =
                            (int_add:int->int->int) (b:int) (j:int))))
         ==> (alldivide:int->cform->bool) (d:int) (a0:cform) /\
             (alldivide:int->cform->bool) (d:int) (a1:cform)
         ==> (!(x:int).
                  ((interp:int->cform->bool) (x:int) (a0:cform) \/
                   (interp:int->cform->bool) (x:int) (a1:cform)) /\
                  ~((interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a0:cform) \/
                    (interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a1:cform))
                  ==> (?(j:int) (b:int).
                           (int_le:int->int->bool)
                           ((int_of_num:num->int)1)
                           (j:int) /\
                           (int_le:int->int->bool) (j:int) (d:int) /\
                           (b:int) IN
                           (bset:cform->int->bool) (a0:cform) UNION
                           (bset:cform->int->bool) (a1:cform) /\
                           (x:int) =
                           (int_add:int->int->int) (b:int) (j:int)))) /\
    (!(a:bool). ~((a:bool) /\ ~(a:bool))) [38]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,36,37;
    (!(a:int) (x:int).
         ~((int_lt:int->int->bool)
           ((int_add:int->int->int) (x:int) (a:int))
           ((int_of_num:num->int)0) /\
           ~(int_lt:int->int->bool)
            ((int_add:int->int->int)
             ((int_sub:int->int->int) (x:int) (d:int))
            (a:int))
            ((int_of_num:num->int)0))) /\
    (!(a:int) (x:int).
         (int_gt:int->int->bool)
         ((int_add:int->int->int) (x:int) (a:int))
         ((int_of_num:num->int)0) /\
         ~(int_gt:int->int->bool)
          ((int_add:int->int->int)
           ((int_sub:int->int->int) (x:int) (d:int))
          (a:int))
          ((int_of_num:num->int)0)
         ==> (?(j:int) (b:int).
                  (int_le:int->int->bool) ((int_of_num:num->int)1)
                  (j:int) /\
                  (int_le:int->int->bool) (j:int) (d:int) /\
                  (b:int) IN {(int_neg:int->int) (a:int)} /\
                  (x:int) = (int_add:int->int->int) (b:int) (j:int))) /\
    (!(a:int) (x:int).
         (int_add:int->int->int) (x:int) (a:int) =
         (int_of_num:num->int)0 /\
         ~((int_add:int->int->int)
           ((int_sub:int->int->int) (x:int) (d:int))
           (a:int) =
           (int_of_num:num->int)0)
         ==> (?(j:int) (b:int).
                  (int_le:int->int->bool) ((int_of_num:num->int)1)
                  (j:int) /\
                  (int_le:int->int->bool) (j:int) (d:int) /\
                  (b:int) IN
                  {(int_neg:int->int)
                   ((int_add:int->int->int) (a:int)
                   ((int_of_num:num->int)1))} /\
                  (x:int) = (int_add:int->int->int) (b:int) (j:int))) /\
    (!(a:int) (x:int).
         ~((int_add:int->int->int) (x:int) (a:int) =
           (int_of_num:num->int)0) /\
         (int_add:int->int->int)
         ((int_sub:int->int->int) (x:int) (d:int))
         (a:int) =
         (int_of_num:num->int)0
         ==> (?(j:int) (b:int).
                  (int_le:int->int->bool) ((int_of_num:num->int)1)
                  (j:int) /\
                  (int_le:int->int->bool) (j:int) (d:int) /\
                  (b:int) IN {(int_neg:int->int) (a:int)} /\
                  (x:int) = (int_add:int->int->int) (b:int) (j:int))) /\
    (!(a0:int) (a1:int).
         (int_divides:int->int->bool) (a0:int) (d:int)
         ==> (!(x:int).
                  ~((int_divides:int->int->bool) (a0:int)
                    ((int_add:int->int->int) (x:int) (a1:int)) /\
                    ~(int_divides:int->int->bool) (a0:int)
                     ((int_add:int->int->int)
                      ((int_sub:int->int->int) (x:int) (d:int))
                     (a1:int))))) /\
    (!(a0:int) (a1:int).
         (int_divides:int->int->bool) (a0:int) (d:int)
         ==> (!(x:int).
                  ~(~(int_divides:int->int->bool) (a0:int)
                     ((int_add:int->int->int) (x:int) (a1:int)) /\
                    (int_divides:int->int->bool) (a0:int)
                    ((int_add:int->int->int)
                     ((int_sub:int->int->int) (x:int) (d:int))
                    (a1:int))))) /\
    (!(a0:cform) (a1:cform).
         ((alldivide:int->cform->bool) (d:int) (a0:cform)
          ==> (!(x:int).
                   (interp:int->cform->bool) (x:int) (a0:cform) /\
                   ~(interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a0:cform)
                   ==> (?(j:int) (b:int).
                            (int_le:int->int->bool)
                            ((int_of_num:num->int)1)
                            (j:int) /\
                            (int_le:int->int->bool) (j:int) (d:int) /\
                            (b:int) IN
                            (bset:cform->int->bool) (a0:cform) /\
                            (x:int) =
                            (int_add:int->int->int) (b:int) (j:int)))) /\
         ((alldivide:int->cform->bool) (d:int) (a1:cform)
          ==> (!(x:int).
                   (interp:int->cform->bool) (x:int) (a1:cform) /\
                   ~(interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a1:cform)
                   ==> (?(j:int) (b:int).
                            (int_le:int->int->bool)
                            ((int_of_num:num->int)1)
                            (j:int) /\
                            (int_le:int->int->bool) (j:int) (d:int) /\
                            (b:int) IN
                            (bset:cform->int->bool) (a1:cform) /\
                            (x:int) =
                            (int_add:int->int->int) (b:int) (j:int))))
         ==> (alldivide:int->cform->bool) (d:int) (a0:cform) /\
             (alldivide:int->cform->bool) (d:int) (a1:cform)
         ==> (!(x:int).
                  ((interp:int->cform->bool) (x:int) (a0:cform) /\
                   (interp:int->cform->bool) (x:int) (a1:cform)) /\
                  ~((interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a0:cform) /\
                    (interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a1:cform))
                  ==> (?(j:int) (b:int).
                           (int_le:int->int->bool)
                           ((int_of_num:num->int)1)
                           (j:int) /\
                           (int_le:int->int->bool) (j:int) (d:int) /\
                           (b:int) IN
                           (bset:cform->int->bool) (a0:cform) UNION
                           (bset:cform->int->bool) (a1:cform) /\
                           (x:int) =
                           (int_add:int->int->int) (b:int) (j:int)))) /\
    (!(a0:cform) (a1:cform).
         ((alldivide:int->cform->bool) (d:int) (a0:cform)
          ==> (!(x:int).
                   (interp:int->cform->bool) (x:int) (a0:cform) /\
                   ~(interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a0:cform)
                   ==> (?(j:int) (b:int).
                            (int_le:int->int->bool)
                            ((int_of_num:num->int)1)
                            (j:int) /\
                            (int_le:int->int->bool) (j:int) (d:int) /\
                            (b:int) IN
                            (bset:cform->int->bool) (a0:cform) /\
                            (x:int) =
                            (int_add:int->int->int) (b:int) (j:int)))) /\
         ((alldivide:int->cform->bool) (d:int) (a1:cform)
          ==> (!(x:int).
                   (interp:int->cform->bool) (x:int) (a1:cform) /\
                   ~(interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a1:cform)
                   ==> (?(j:int) (b:int).
                            (int_le:int->int->bool)
                            ((int_of_num:num->int)1)
                            (j:int) /\
                            (int_le:int->int->bool) (j:int) (d:int) /\
                            (b:int) IN
                            (bset:cform->int->bool) (a1:cform) /\
                            (x:int) =
                            (int_add:int->int->int) (b:int) (j:int))))
         ==> (alldivide:int->cform->bool) (d:int) (a0:cform) /\
             (alldivide:int->cform->bool) (d:int) (a1:cform)
         ==> (!(x:int).
                  ((interp:int->cform->bool) (x:int) (a0:cform) \/
                   (interp:int->cform->bool) (x:int) (a1:cform)) /\
                  ~((interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a0:cform) \/
                    (interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a1:cform))
                  ==> (?(j:int) (b:int).
                           (int_le:int->int->bool)
                           ((int_of_num:num->int)1)
                           (j:int) /\
                           (int_le:int->int->bool) (j:int) (d:int) /\
                           (b:int) IN
                           (bset:cform->int->bool) (a0:cform) UNION
                           (bset:cform->int->bool) (a1:cform) /\
                           (x:int) =
                           (int_add:int->int->int) (b:int) (j:int)))) /\
    (!(a:bool). ~((a:bool) /\ ~(a:bool))) [39]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(a /\\ b /\\ c /\\ d /\\ e /\\ f) /\\ g /\\ h\n                     ==> a /\\ b /\\ c /\\ d /\\ e /\\ f /\\ g /\\ h"))),3,38;
    (!(a:int).
         (alldivide:int->cform->bool) (d:int) ((Lt:int->cform) (a:int))
         ==> (!(x:int).
                  (interp:int->cform->bool) (x:int)
                  ((Lt:int->cform) (a:int)) /\
                  ~(interp:int->cform->bool)
                   ((int_sub:int->int->int) (x:int) (d:int))
                   ((Lt:int->cform) (a:int))
                  ==> (?(j:int) (b:int).
                           (int_le:int->int->bool)
                           ((int_of_num:num->int)1)
                           (j:int) /\
                           (int_le:int->int->bool) (j:int) (d:int) /\
                           (b:int) IN
                           (bset:cform->int->bool)
                           ((Lt:int->cform) (a:int)) /\
                           (x:int) =
                           (int_add:int->int->int) (b:int) (j:int)))) /\
    (!(a:int).
         (alldivide:int->cform->bool) (d:int) ((Gt:int->cform) (a:int))
         ==> (!(x:int).
                  (interp:int->cform->bool) (x:int)
                  ((Gt:int->cform) (a:int)) /\
                  ~(interp:int->cform->bool)
                   ((int_sub:int->int->int) (x:int) (d:int))
                   ((Gt:int->cform) (a:int))
                  ==> (?(j:int) (b:int).
                           (int_le:int->int->bool)
                           ((int_of_num:num->int)1)
                           (j:int) /\
                           (int_le:int->int->bool) (j:int) (d:int) /\
                           (b:int) IN
                           (bset:cform->int->bool)
                           ((Gt:int->cform) (a:int)) /\
                           (x:int) =
                           (int_add:int->int->int) (b:int) (j:int)))) /\
    (!(a:int).
         (alldivide:int->cform->bool) (d:int) ((Eq:int->cform) (a:int))
         ==> (!(x:int).
                  (interp:int->cform->bool) (x:int)
                  ((Eq:int->cform) (a:int)) /\
                  ~(interp:int->cform->bool)
                   ((int_sub:int->int->int) (x:int) (d:int))
                   ((Eq:int->cform) (a:int))
                  ==> (?(j:int) (b:int).
                           (int_le:int->int->bool)
                           ((int_of_num:num->int)1)
                           (j:int) /\
                           (int_le:int->int->bool) (j:int) (d:int) /\
                           (b:int) IN
                           (bset:cform->int->bool)
                           ((Eq:int->cform) (a:int)) /\
                           (x:int) =
                           (int_add:int->int->int) (b:int) (j:int)))) /\
    (!(a:int).
         (alldivide:int->cform->bool) (d:int) ((Ne:int->cform) (a:int))
         ==> (!(x:int).
                  (interp:int->cform->bool) (x:int)
                  ((Ne:int->cform) (a:int)) /\
                  ~(interp:int->cform->bool)
                   ((int_sub:int->int->int) (x:int) (d:int))
                   ((Ne:int->cform) (a:int))
                  ==> (?(j:int) (b:int).
                           (int_le:int->int->bool)
                           ((int_of_num:num->int)1)
                           (j:int) /\
                           (int_le:int->int->bool) (j:int) (d:int) /\
                           (b:int) IN
                           (bset:cform->int->bool)
                           ((Ne:int->cform) (a:int)) /\
                           (x:int) =
                           (int_add:int->int->int) (b:int) (j:int)))) /\
    (!(a0:int) (a1:int).
         (alldivide:int->cform->bool) (d:int)
         ((Divides:int->int->cform) (a0:int) (a1:int))
         ==> (!(x:int).
                  (interp:int->cform->bool) (x:int)
                  ((Divides:int->int->cform) (a0:int) (a1:int)) /\
                  ~(interp:int->cform->bool)
                   ((int_sub:int->int->int) (x:int) (d:int))
                   ((Divides:int->int->cform) (a0:int) (a1:int))
                  ==> (?(j:int) (b:int).
                           (int_le:int->int->bool)
                           ((int_of_num:num->int)1)
                           (j:int) /\
                           (int_le:int->int->bool) (j:int) (d:int) /\
                           (b:int) IN
                           (bset:cform->int->bool)
                           ((Divides:int->int->cform) (a0:int)
                           (a1:int)) /\
                           (x:int) =
                           (int_add:int->int->int) (b:int) (j:int)))) /\
    (!(a0:int) (a1:int).
         (alldivide:int->cform->bool) (d:int)
         ((Ndivides:int->int->cform) (a0:int) (a1:int))
         ==> (!(x:int).
                  (interp:int->cform->bool) (x:int)
                  ((Ndivides:int->int->cform) (a0:int) (a1:int)) /\
                  ~(interp:int->cform->bool)
                   ((int_sub:int->int->int) (x:int) (d:int))
                   ((Ndivides:int->int->cform) (a0:int) (a1:int))
                  ==> (?(j:int) (b:int).
                           (int_le:int->int->bool)
                           ((int_of_num:num->int)1)
                           (j:int) /\
                           (int_le:int->int->bool) (j:int) (d:int) /\
                           (b:int) IN
                           (bset:cform->int->bool)
                           ((Ndivides:int->int->cform) (a0:int)
                           (a1:int)) /\
                           (x:int) =
                           (int_add:int->int->int) (b:int) (j:int)))) /\
    (!(a0:cform) (a1:cform).
         ((alldivide:int->cform->bool) (d:int) (a0:cform)
          ==> (!(x:int).
                   (interp:int->cform->bool) (x:int) (a0:cform) /\
                   ~(interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a0:cform)
                   ==> (?(j:int) (b:int).
                            (int_le:int->int->bool)
                            ((int_of_num:num->int)1)
                            (j:int) /\
                            (int_le:int->int->bool) (j:int) (d:int) /\
                            (b:int) IN
                            (bset:cform->int->bool) (a0:cform) /\
                            (x:int) =
                            (int_add:int->int->int) (b:int) (j:int)))) /\
         ((alldivide:int->cform->bool) (d:int) (a1:cform)
          ==> (!(x:int).
                   (interp:int->cform->bool) (x:int) (a1:cform) /\
                   ~(interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a1:cform)
                   ==> (?(j:int) (b:int).
                            (int_le:int->int->bool)
                            ((int_of_num:num->int)1)
                            (j:int) /\
                            (int_le:int->int->bool) (j:int) (d:int) /\
                            (b:int) IN
                            (bset:cform->int->bool) (a1:cform) /\
                            (x:int) =
                            (int_add:int->int->int) (b:int) (j:int))))
         ==> (alldivide:int->cform->bool) (d:int)
             ((And:cform->cform->cform) (a0:cform) (a1:cform))
         ==> (!(x:int).
                  (interp:int->cform->bool) (x:int)
                  ((And:cform->cform->cform) (a0:cform) (a1:cform)) /\
                  ~(interp:int->cform->bool)
                   ((int_sub:int->int->int) (x:int) (d:int))
                   ((And:cform->cform->cform) (a0:cform) (a1:cform))
                  ==> (?(j:int) (b:int).
                           (int_le:int->int->bool)
                           ((int_of_num:num->int)1)
                           (j:int) /\
                           (int_le:int->int->bool) (j:int) (d:int) /\
                           (b:int) IN
                           (bset:cform->int->bool)
                           ((And:cform->cform->cform) (a0:cform)
                           (a1:cform)) /\
                           (x:int) =
                           (int_add:int->int->int) (b:int) (j:int)))) /\
    (!(a0:cform) (a1:cform).
         ((alldivide:int->cform->bool) (d:int) (a0:cform)
          ==> (!(x:int).
                   (interp:int->cform->bool) (x:int) (a0:cform) /\
                   ~(interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a0:cform)
                   ==> (?(j:int) (b:int).
                            (int_le:int->int->bool)
                            ((int_of_num:num->int)1)
                            (j:int) /\
                            (int_le:int->int->bool) (j:int) (d:int) /\
                            (b:int) IN
                            (bset:cform->int->bool) (a0:cform) /\
                            (x:int) =
                            (int_add:int->int->int) (b:int) (j:int)))) /\
         ((alldivide:int->cform->bool) (d:int) (a1:cform)
          ==> (!(x:int).
                   (interp:int->cform->bool) (x:int) (a1:cform) /\
                   ~(interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (a1:cform)
                   ==> (?(j:int) (b:int).
                            (int_le:int->int->bool)
                            ((int_of_num:num->int)1)
                            (j:int) /\
                            (int_le:int->int->bool) (j:int) (d:int) /\
                            (b:int) IN
                            (bset:cform->int->bool) (a1:cform) /\
                            (x:int) =
                            (int_add:int->int->int) (b:int) (j:int))))
         ==> (alldivide:int->cform->bool) (d:int)
             ((Or:cform->cform->cform) (a0:cform) (a1:cform))
         ==> (!(x:int).
                  (interp:int->cform->bool) (x:int)
                  ((Or:cform->cform->cform) (a0:cform) (a1:cform)) /\
                  ~(interp:int->cform->bool)
                   ((int_sub:int->int->int) (x:int) (d:int))
                   ((Or:cform->cform->cform) (a0:cform) (a1:cform))
                  ==> (?(j:int) (b:int).
                           (int_le:int->int->bool)
                           ((int_of_num:num->int)1)
                           (j:int) /\
                           (int_le:int->int->bool) (j:int) (d:int) /\
                           (b:int) IN
                           (bset:cform->int->bool)
                           ((Or:cform->cform->cform) (a0:cform)
                           (a1:cform)) /\
                           (x:int) =
                           (int_add:int->int->int) (b:int) (j:int)))) /\
    (!(a:bool).
         (alldivide:int->cform->bool) (d:int)
         ((Nox:bool->cform) (a:bool))
         ==> (!(x:int).
                  (interp:int->cform->bool) (x:int)
                  ((Nox:bool->cform) (a:bool)) /\
                  ~(interp:int->cform->bool)
                   ((int_sub:int->int->int) (x:int) (d:int))
                   ((Nox:bool->cform) (a:bool))
                  ==> (?(j:int) (b:int).
                           (int_le:int->int->bool)
                           ((int_of_num:num->int)1)
                           (j:int) /\
                           (int_le:int->int->bool) (j:int) (d:int) /\
                           (b:int) IN
                           (bset:cform->int->bool)
                           ((Nox:bool->cform) (a:bool)) /\
                           (x:int) =
                           (int_add:int->int->int) (b:int) (j:int)))) [40]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [interp; alldivide; bset; NOT_IN_EMPTY]),3,39;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC cform_INDUCT),3,40;
  !(p:cform).
      (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
      ==> (alldivide:int->cform->bool) (d:int) (p:cform)
      ==> (!(x:int).
               (interp:int->cform->bool) (x:int) (p:cform) /\
               ~(interp:int->cform->bool)
                ((int_sub:int->int->int) (x:int) (d:int))
                (p:cform)
               ==> (?(j:int) (b:int).
                        (int_le:int->int->bool)
                        ((int_of_num:num->int)1)
                        (j:int) /\
                        (int_le:int->int->bool) (j:int) (d:int) /\
                        (b:int) IN (bset:cform->int->bool) (p:cform) /\
                        (x:int) =
                        (int_add:int->int->int) (b:int) (j:int))) [41]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a /\\ b ==> c <=> b ==> a ==> c")]),41;
|miz}));;

let MAINTHM_B = Miz3_inline.prove
 (`!p d. alldivide d p /\ &0 < d
         ==> ((?x. interp x p) <=>
              ?j. &1 <= j /\ j <= d /\
                  (interp j (minusinf p) \/
                   ?b. b IN bset p /\ interp (b + j) p))`,
  ("@binding:Examples/cooper.ml:283:4:MAINTHM_B:0", {miz|!(p:cform) (d:int).
    (alldivide:int->cform->bool) (d:int) (p:cform) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
    ==> (?(x:int). (interp:int->cform->bool) (x:int) (p:cform)) =
        (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             ((interp:int->cform->bool) (j:int)
              ((minusinf:cform->cform) (p:cform)) \/
              (?(b:int).
                   (b:int) IN (bset:cform->int->bool) (p:cform) /\
                   (interp:int->cform->bool)
                   ((int_add:int->int->int) (b:int) (j:int))
                   (p:cform)))) [1]
proof
  !(d:int) (p:cform).
      (alldivide:int->cform->bool) (d:int) (p:cform) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
      ==> (?(x:int). (interp:int->cform->bool) (x:int) (p:cform)) =
          (?(j:int).
               (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
               (int_le:int->int->bool) (j:int) (d:int) /\
               ((interp:int->cform->bool) (j:int)
                ((minusinf:cform->cform) (p:cform)) \/
                (?(b:int).
                     (b:int) IN (bset:cform->int->bool) (p:cform) /\
                     (interp:int->cform->bool)
                     ((int_add:int->int->int) (b:int) (j:int))
                     (p:cform)))) [2]
  proof
    let d be int;
    let p be cform;
    (alldivide:int->cform->bool) (d:int) (p:cform) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
    ==> (?(x:int). (interp:int->cform->bool) (x:int) (p:cform)) =
        (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             ((interp:int->cform->bool) (j:int)
              ((minusinf:cform->cform) (p:cform)) \/
              (?(b:int).
                   (b:int) IN (bset:cform->int->bool) (p:cform) /\
                   (interp:int->cform->bool)
                   ((int_add:int->int->int) (b:int) (j:int))
                   (p:cform)))) [3]
    proof
      assume (alldivide:int->cform->bool) (d:int) (p:cform) /\
             (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int) [4];
      (?(x:int). (interp:int->cform->bool) (x:int) (p:cform)) =
      ((!(y:int).
            ?(x:int).
                (int_lt:int->int->bool) (x:int) (y:int) /\
                (interp:int->cform->bool) (x:int) (p:cform)) \/
       (?(x:int).
            (interp:int->cform->bool) (x:int) (p:cform) /\
            (!(y:int).
                 (int_lt:int->int->bool) (y:int) (x:int)
                 ==> ~(interp:int->cform->bool) (y:int) (p:cform)))) [5]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [GSYM INT_EXISTS_CASES]),4;
      (!(y:int).
           ?(x:int).
               (int_lt:int->int->bool) (x:int) (y:int) /\
               (interp:int->cform->bool) (x:int) (p:cform)) =
      (?(j:int).
           (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
           (int_le:int->int->bool) (j:int) (d:int) /\
           (interp:int->cform->bool) (j:int)
           ((minusinf:cform->cform) (p:cform))) [6]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [NOMINIMAL_EQUIV]),4;
      !(x:int).
          (interp:int->cform->bool) (x:int) (p:cform)
          ==> ((int_lt:int->int->bool)
               ((int_sub:int->int->int) (x:int) (d:int))
               (x:int)
               ==> ~(interp:int->cform->bool)
                    ((int_sub:int->int->int) (x:int) (d:int))
                    (p:cform))
          ==> (?(j:int).
                   (int_le:int->int->bool) ((int_of_num:num->int)1)
                   (j:int) /\
                   (int_le:int->int->bool) (j:int) (d:int) /\
                   (?(b:int).
                        (b:int) IN (bset:cform->int->bool) (p:cform) /\
                        (interp:int->cform->bool)
                        ((int_add:int->int->int) (b:int) (j:int))
                        (p:cform))) [7]
      proof
        let x be int;
        assume (interp:int->cform->bool) (x:int) (p:cform) [8];
        ~(interp:int->cform->bool)
         ((int_sub:int->int->int) (x:int) (d:int))
         (p:cform)
        ==> (?(j:int).
                 (int_le:int->int->bool) ((int_of_num:num->int)1)
                 (j:int) /\
                 (int_le:int->int->bool) (j:int) (d:int) /\
                 (?(b:int).
                      (b:int) IN (bset:cform->int->bool) (p:cform) /\
                      (interp:int->cform->bool)
                      ((int_add:int->int->int) (b:int) (j:int))
                      (p:cform))) [9]
        proof
          assume ~(interp:int->cform->bool)
                  ((int_sub:int->int->int) (x:int) (d:int))
                  (p:cform) [10];
          ((interp:int->cform->bool) (x:int) (p:cform) /\
           ~(interp:int->cform->bool)
            ((int_sub:int->int->int) (x:int) (d:int))
            (p:cform)
           ==> (?(j:int) (b:int).
                    (int_le:int->int->bool) ((int_of_num:num->int)1)
                    (j:int) /\
                    (int_le:int->int->bool) (j:int) (d:int) /\
                    (b:int) IN (bset:cform->int->bool) (p:cform) /\
                    (x:int) = (int_add:int->int->int) (b:int) (j:int)))
          ==> (?(j:int).
                   (int_le:int->int->bool) ((int_of_num:num->int)1)
                   (j:int) /\
                   (int_le:int->int->bool) (j:int) (d:int) /\
                   (?(b:int).
                        (b:int) IN (bset:cform->int->bool) (p:cform) /\
                        (interp:int->cform->bool)
                        ((int_add:int->int->int) (b:int) (j:int))
                        (p:cform))) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),4,8,10;
          (!(x:int).
               (interp:int->cform->bool) (x:int) (p:cform) /\
               ~(interp:int->cform->bool)
                ((int_sub:int->int->int) (x:int) (d:int))
                (p:cform)
               ==> (?(j:int) (b:int).
                        (int_le:int->int->bool)
                        ((int_of_num:num->int)1)
                        (j:int) /\
                        (int_le:int->int->bool) (j:int) (d:int) /\
                        (b:int) IN (bset:cform->int->bool) (p:cform) /\
                        (x:int) =
                        (int_add:int->int->int) (b:int) (j:int)))
          ==> (?(j:int).
                   (int_le:int->int->bool) ((int_of_num:num->int)1)
                   (j:int) /\
                   (int_le:int->int->bool) (j:int) (d:int) /\
                   (?(b:int).
                        (b:int) IN (bset:cform->int->bool) (p:cform) /\
                        (interp:int->cform->bool)
                        ((int_add:int->int->int) (b:int) (j:int))
                        (p:cform))) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "x:int")))),4,8,10,11;
          ((alldivide:int->cform->bool) (d:int) (p:cform) /\
           (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
           ==> (!(x:int).
                    (interp:int->cform->bool) (x:int) (p:cform) /\
                    ~(interp:int->cform->bool)
                     ((int_sub:int->int->int) (x:int) (d:int))
                     (p:cform)
                    ==> (?(j:int) (b:int).
                             (int_le:int->int->bool)
                             ((int_of_num:num->int)1)
                             (j:int) /\
                             (int_le:int->int->bool) (j:int) (d:int) /\
                             (b:int) IN
                             (bset:cform->int->bool) (p:cform) /\
                             (x:int) =
                             (int_add:int->int->int) (b:int) (j:int))))
          ==> (?(j:int).
                   (int_le:int->int->bool) ((int_of_num:num->int)1)
                   (j:int) /\
                   (int_le:int->int->bool) (j:int) (d:int) /\
                   (?(b:int).
                        (b:int) IN (bset:cform->int->bool) (p:cform) /\
                        (interp:int->cform->bool)
                        ((int_add:int->int->int) (b:int) (j:int))
                        (p:cform))) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,8,10,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPECL [parse_term "d:int"; parse_term "p:cform"] BDISJ_REPEATS_LEMMA)),4,8,10,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INT_ARITH (parse_term "&0 < d ==> x - d < x")]),4,8,9;
      (?(x:int).
           (interp:int->cform->bool) (x:int) (p:cform) /\
           (!(y:int).
                (int_lt:int->int->bool) (y:int) (x:int)
                ==> ~(interp:int->cform->bool) (y:int) (p:cform)))
      ==> (?(j:int).
               (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
               (int_le:int->int->bool) (j:int) (d:int) /\
               (?(b:int).
                    (b:int) IN (bset:cform->int->bool) (p:cform) /\
                    (interp:int->cform->bool)
                    ((int_add:int->int->int) (b:int) (j:int))
                    (p:cform))) [14]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "x:int")
     (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC (SPEC (parse_term "x - d")))))),4,7;
      (?(j:int).
           (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
           (int_le:int->int->bool) (j:int) (d:int) /\
           (?(b:int).
                (b:int) IN (bset:cform->int->bool) (p:cform) /\
                (interp:int->cform->bool)
                ((int_add:int->int->int) (b:int) (j:int))
                (p:cform)))
      ==> (?(x:int). (interp:int->cform->bool) (x:int) (p:cform)) [15]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
      (?(x:int). (interp:int->cform->bool) (x:int) (p:cform)) =
      ((!(y:int).
            ?(x:int).
                (int_lt:int->int->bool) (x:int) (y:int) /\
                (interp:int->cform->bool) (x:int) (p:cform)) \/
       (?(x:int).
            (interp:int->cform->bool) (x:int) (p:cform) /\
            (!(y:int).
                 (int_lt:int->int->bool) (y:int) (x:int)
                 ==> ~(interp:int->cform->bool) (y:int) (p:cform)))) /\
      (!(y:int).
           ?(x:int).
               (int_lt:int->int->bool) (x:int) (y:int) /\
               (interp:int->cform->bool) (x:int) (p:cform)) =
      (?(j:int).
           (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
           (int_le:int->int->bool) (j:int) (d:int) /\
           (interp:int->cform->bool) (j:int)
           ((minusinf:cform->cform) (p:cform))) /\
      ((?(x:int).
            (interp:int->cform->bool) (x:int) (p:cform) /\
            (!(y:int).
                 (int_lt:int->int->bool) (y:int) (x:int)
                 ==> ~(interp:int->cform->bool) (y:int) (p:cform)))
       ==> (?(j:int).
                (int_le:int->int->bool) ((int_of_num:num->int)1)
                (j:int) /\
                (int_le:int->int->bool) (j:int) (d:int) /\
                (?(b:int).
                     (b:int) IN (bset:cform->int->bool) (p:cform) /\
                     (interp:int->cform->bool)
                     ((int_add:int->int->int) (b:int) (j:int))
                     (p:cform)))) /\
      ((?(j:int).
            (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
            (int_le:int->int->bool) (j:int) (d:int) /\
            (?(b:int).
                 (b:int) IN (bset:cform->int->bool) (p:cform) /\
                 (interp:int->cform->bool)
                 ((int_add:int->int->int) (b:int) (j:int))
                 (p:cform)))
       ==> (?(x:int). (interp:int->cform->bool) (x:int) (p:cform))) [16]
        by MIZ3_HOL_BRANCHES [""] 4 (REPEAT CONJ_TAC),4,5,6,14,15;
      ?(a2:bool).
          (?(x:int). (interp:int->cform->bool) (x:int) (p:cform)) =
          ((!(y:int).
                ?(x:int).
                    (int_lt:int->int->bool) (x:int) (y:int) /\
                    (interp:int->cform->bool) (x:int) (p:cform)) \/
           (a2:bool)) /\
          (!(y:int).
               ?(x:int).
                   (int_lt:int->int->bool) (x:int) (y:int) /\
                   (interp:int->cform->bool) (x:int) (p:cform)) =
          (?(j:int).
               (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
               (int_le:int->int->bool) (j:int) (d:int) /\
               (interp:int->cform->bool) (j:int)
               ((minusinf:cform->cform) (p:cform))) /\
          ((a2:bool)
           ==> (?(j:int).
                    (int_le:int->int->bool) ((int_of_num:num->int)1)
                    (j:int) /\
                    (int_le:int->int->bool) (j:int) (d:int) /\
                    (?(b:int).
                         (b:int) IN (bset:cform->int->bool) (p:cform) /\
                         (interp:int->cform->bool)
                         ((int_add:int->int->int) (b:int) (j:int))
                         (p:cform)))) /\
          ((?(j:int).
                (int_le:int->int->bool) ((int_of_num:num->int)1)
                (j:int) /\
                (int_le:int->int->bool) (j:int) (d:int) /\
                (?(b:int).
                     (b:int) IN (bset:cform->int->bool) (p:cform) /\
                     (interp:int->cform->bool)
                     ((int_add:int->int->int) (b:int) (j:int))
                     (p:cform)))
           ==> (?(x:int). (interp:int->cform->bool) (x:int) (p:cform))) [17]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "?x. interp x p /\\ !y. y < x ==> ~(interp y p)")),4,16;
      ?(a1:bool) (a2:bool).
          (?(x:int). (interp:int->cform->bool) (x:int) (p:cform)) =
          ((a1:bool) \/ (a2:bool)) /\
          (a1:bool) =
          (?(j:int).
               (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
               (int_le:int->int->bool) (j:int) (d:int) /\
               (interp:int->cform->bool) (j:int)
               ((minusinf:cform->cform) (p:cform))) /\
          ((a2:bool)
           ==> (?(j:int).
                    (int_le:int->int->bool) ((int_of_num:num->int)1)
                    (j:int) /\
                    (int_le:int->int->bool) (j:int) (d:int) /\
                    (?(b:int).
                         (b:int) IN (bset:cform->int->bool) (p:cform) /\
                         (interp:int->cform->bool)
                         ((int_add:int->int->int) (b:int) (j:int))
                         (p:cform)))) /\
          ((?(j:int).
                (int_le:int->int->bool) ((int_of_num:num->int)1)
                (j:int) /\
                (int_le:int->int->bool) (j:int) (d:int) /\
                (?(b:int).
                     (b:int) IN (bset:cform->int->bool) (p:cform) /\
                     (interp:int->cform->bool)
                     ((int_add:int->int->int) (b:int) (j:int))
                     (p:cform)))
           ==> (?(x:int). (interp:int->cform->bool) (x:int) (p:cform))) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "!y. ?x. x < y /\\ interp x p")),4,17;
      (?(x:int). (interp:int->cform->bool) (x:int) (p:cform)) =
      ((?(j:int).
            (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
            (int_le:int->int->bool) (j:int) (d:int) /\
            (interp:int->cform->bool) (j:int)
            ((minusinf:cform->cform) (p:cform))) \/
       (?(j:int).
            (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
            (int_le:int->int->bool) (j:int) (d:int) /\
            (?(b:int).
                 (b:int) IN (bset:cform->int->bool) (p:cform) /\
                 (interp:int->cform->bool)
                 ((int_add:int->int->int) (b:int) (j:int))
                 (p:cform)))) [19]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "!a1 a2. (a <=> a1 \\/ a2) /\\ (a1 <=> b) /\\ (a2 ==> c) /\\ (c ==> a)\n            ==> (a <=> b \\/ c)"))),4,18;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [TAUT (parse_term "a /\\ (b \\/ c) <=> a /\\ b \\/ a /\\ c");
  EXISTS_OR_THM]),4,19;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Deduce the other one by a symmetry argument rather than a similar proof.  *)
(* ------------------------------------------------------------------------- *)

let mirror = new_recursive_definition cform_RECURSION
 `(mirror (Lt e) = Gt(--e)) /\
  (mirror (Gt e) = Lt(--e)) /\
  (mirror (Eq e) = Eq(--e)) /\
  (mirror (Ne e) = Ne(--e)) /\
  (mirror (Divides c e) = Divides c (--e)) /\
  (mirror (Ndivides c e) = Ndivides c (--e)) /\
  (mirror (And p q) = And (mirror p) (mirror q)) /\
  (mirror (Or p q) = Or (mirror p) (mirror q)) /\
  (mirror (Nox P) = Nox P)`;;

let INTERP_MIRROR_LEMMA = Miz3_inline.prove
 (`!p x. interp (--x) (mirror p) <=> interp x p`,
  ("@binding:Examples/cooper.ml:324:4:INTERP_MIRROR_LEMMA:0", {miz|!(p:cform) (x:int).
    (interp:int->cform->bool) ((int_neg:int->int) (x:int))
    ((mirror:cform->cform) (p:cform)) =
    (interp:int->cform->bool) (x:int) (p:cform) [1]
proof
  (!(a:int) (x:int).
       (int_gt:int->int->bool)
       ((int_neg:int->int) ((int_add:int->int->int) (x:int) (a:int)))
       ((int_of_num:num->int)0) =
       (int_lt:int->int->bool)
       ((int_add:int->int->int) (x:int) (a:int))
       ((int_of_num:num->int)0)) /\
  (!(a:int) (x:int).
       (int_lt:int->int->bool)
       ((int_neg:int->int) ((int_add:int->int->int) (x:int) (a:int)))
       ((int_of_num:num->int)0) =
       (int_gt:int->int->bool)
       ((int_add:int->int->int) (x:int) (a:int))
       ((int_of_num:num->int)0)) /\
  (!(a:int) (x:int).
       ((int_neg:int->int) ((int_add:int->int->int) (x:int) (a:int)) =
        (int_of_num:num->int)0) =
       (int_add:int->int->int) (x:int) (a:int) =
       (int_of_num:num->int)0) /\
  (!(a:int) (x:int).
       ~((int_neg:int->int) ((int_add:int->int->int) (x:int) (a:int)) =
         (int_of_num:num->int)0) =
       ~((int_add:int->int->int) (x:int) (a:int) =
         (int_of_num:num->int)0)) [2] by INT_ARITH_TAC;
  (!(a:int) (x:int).
       (int_gt:int->int->bool)
       ((int_add:int->int->int) ((int_neg:int->int) (x:int))
       ((int_neg:int->int) (a:int)))
       ((int_of_num:num->int)0) =
       (int_lt:int->int->bool)
       ((int_add:int->int->int) (x:int) (a:int))
       ((int_of_num:num->int)0)) /\
  (!(a:int) (x:int).
       (int_lt:int->int->bool)
       ((int_add:int->int->int) ((int_neg:int->int) (x:int))
       ((int_neg:int->int) (a:int)))
       ((int_of_num:num->int)0) =
       (int_gt:int->int->bool)
       ((int_add:int->int->int) (x:int) (a:int))
       ((int_of_num:num->int)0)) /\
  (!(a:int) (x:int).
       ((int_add:int->int->int) ((int_neg:int->int) (x:int))
        ((int_neg:int->int) (a:int)) =
        (int_of_num:num->int)0) =
       (int_add:int->int->int) (x:int) (a:int) =
       (int_of_num:num->int)0) /\
  (!(a:int) (x:int).
       ~((int_add:int->int->int) ((int_neg:int->int) (x:int))
         ((int_neg:int->int) (a:int)) =
         (int_of_num:num->int)0) =
       ~((int_add:int->int->int) (x:int) (a:int) =
         (int_of_num:num->int)0)) /\
  (!(a0:int) (a1:int) (x:int).
       (int_divides:int->int->bool) (a0:int)
       ((int_add:int->int->int) ((int_neg:int->int) (x:int))
       ((int_neg:int->int) (a1:int))) =
       (int_divides:int->int->bool) (a0:int)
       ((int_add:int->int->int) (x:int) (a1:int))) /\
  (!(a0:int) (a1:int) (x:int).
       ~(int_divides:int->int->bool) (a0:int)
        ((int_add:int->int->int) ((int_neg:int->int) (x:int))
        ((int_neg:int->int) (a1:int))) =
       ~(int_divides:int->int->bool) (a0:int)
        ((int_add:int->int->int) (x:int) (a1:int))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_NEG_ADD; DIVIDES_RNEG]),2;
  (!(a:int) (x:int).
       (interp:int->cform->bool) ((int_neg:int->int) (x:int))
       ((mirror:cform->cform) ((Lt:int->cform) (a:int))) =
       (interp:int->cform->bool) (x:int) ((Lt:int->cform) (a:int))) /\
  (!(a:int) (x:int).
       (interp:int->cform->bool) ((int_neg:int->int) (x:int))
       ((mirror:cform->cform) ((Gt:int->cform) (a:int))) =
       (interp:int->cform->bool) (x:int) ((Gt:int->cform) (a:int))) /\
  (!(a:int) (x:int).
       (interp:int->cform->bool) ((int_neg:int->int) (x:int))
       ((mirror:cform->cform) ((Eq:int->cform) (a:int))) =
       (interp:int->cform->bool) (x:int) ((Eq:int->cform) (a:int))) /\
  (!(a:int) (x:int).
       (interp:int->cform->bool) ((int_neg:int->int) (x:int))
       ((mirror:cform->cform) ((Ne:int->cform) (a:int))) =
       (interp:int->cform->bool) (x:int) ((Ne:int->cform) (a:int))) /\
  (!(a0:int) (a1:int) (x:int).
       (interp:int->cform->bool) ((int_neg:int->int) (x:int))
       ((mirror:cform->cform)
       ((Divides:int->int->cform) (a0:int) (a1:int))) =
       (interp:int->cform->bool) (x:int)
       ((Divides:int->int->cform) (a0:int) (a1:int))) /\
  (!(a0:int) (a1:int) (x:int).
       (interp:int->cform->bool) ((int_neg:int->int) (x:int))
       ((mirror:cform->cform)
       ((Ndivides:int->int->cform) (a0:int) (a1:int))) =
       (interp:int->cform->bool) (x:int)
       ((Ndivides:int->int->cform) (a0:int) (a1:int))) /\
  (!(a0:cform) (a1:cform).
       (!(x:int).
            (interp:int->cform->bool) ((int_neg:int->int) (x:int))
            ((mirror:cform->cform) (a0:cform)) =
            (interp:int->cform->bool) (x:int) (a0:cform)) /\
       (!(x:int).
            (interp:int->cform->bool) ((int_neg:int->int) (x:int))
            ((mirror:cform->cform) (a1:cform)) =
            (interp:int->cform->bool) (x:int) (a1:cform))
       ==> (!(x:int).
                (interp:int->cform->bool) ((int_neg:int->int) (x:int))
                ((mirror:cform->cform)
                ((And:cform->cform->cform) (a0:cform) (a1:cform))) =
                (interp:int->cform->bool) (x:int)
                ((And:cform->cform->cform) (a0:cform) (a1:cform)))) /\
  (!(a0:cform) (a1:cform).
       (!(x:int).
            (interp:int->cform->bool) ((int_neg:int->int) (x:int))
            ((mirror:cform->cform) (a0:cform)) =
            (interp:int->cform->bool) (x:int) (a0:cform)) /\
       (!(x:int).
            (interp:int->cform->bool) ((int_neg:int->int) (x:int))
            ((mirror:cform->cform) (a1:cform)) =
            (interp:int->cform->bool) (x:int) (a1:cform))
       ==> (!(x:int).
                (interp:int->cform->bool) ((int_neg:int->int) (x:int))
                ((mirror:cform->cform)
                ((Or:cform->cform->cform) (a0:cform) (a1:cform))) =
                (interp:int->cform->bool) (x:int)
                ((Or:cform->cform->cform) (a0:cform) (a1:cform)))) /\
  (!(a:bool) (x:int).
       (interp:int->cform->bool) ((int_neg:int->int) (x:int))
       ((mirror:cform->cform) ((Nox:bool->cform) (a:bool))) =
       (interp:int->cform->bool) (x:int) ((Nox:bool->cform) (a:bool))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [mirror; interp]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC cform_INDUCT),4;
|miz}));;

let INTERP_MIRROR = Miz3_inline.prove
 (`!p x. interp x (mirror p) <=> interp (--x) p`,
  ("@binding:Examples/cooper.ml:329:4:INTERP_MIRROR:0", {miz|!(p:cform) (x:int).
    (interp:int->cform->bool) (x:int) ((mirror:cform->cform) (p:cform)) =
    (interp:int->cform->bool) ((int_neg:int->int) (x:int)) (p:cform) [1] by MESON_TAC [INTERP_MIRROR_LEMMA; INT_NEG_NEG];
|miz}));;

let BSET_MIRROR = Miz3_inline.prove
 (`!p. bset(mirror p) = IMAGE (--) (aset p)`,
  ("@binding:Examples/cooper.ml:333:4:BSET_MIRROR:0", {miz|!(p:cform).
    (bset:cform->int->bool) ((mirror:cform->cform) (p:cform)) =
    (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int)
    ((aset:cform->int->bool) (p:cform)) [1]
proof
  (!(a:int).
       {(int_neg:int->int) ((int_neg:int->int) (a:int))} =
       (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int)
       {(int_neg:int->int) (a:int)}) /\
  {} = (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int) {} /\
  (!(a:int).
       {(int_neg:int->int)
        ((int_add:int->int->int) ((int_neg:int->int) (a:int))
        ((int_of_num:num->int)1))} =
       (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int)
       {(int_add:int->int->int) ((int_neg:int->int) (a:int))
        ((int_of_num:num->int)1)}) /\
  (!(a:int).
       {(int_neg:int->int) ((int_neg:int->int) (a:int))} =
       (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int)
       {(int_neg:int->int) (a:int)}) /\
  {} = (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int) {} /\
  {} = (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int) {} /\
  (!(a0:cform) (a1:cform).
       (bset:cform->int->bool) ((mirror:cform->cform) (a0:cform)) =
       (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int)
       ((aset:cform->int->bool) (a0:cform)) /\
       (bset:cform->int->bool) ((mirror:cform->cform) (a1:cform)) =
       (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int)
       ((aset:cform->int->bool) (a1:cform))
       ==> (IMAGE:(int->int)->(int->bool)->int->bool)
           (int_neg:int->int)
           ((aset:cform->int->bool) (a0:cform)) UNION
           (IMAGE:(int->int)->(int->bool)->int->bool)
           (int_neg:int->int)
           ((aset:cform->int->bool) (a1:cform)) =
           (IMAGE:(int->int)->(int->bool)->int->bool)
           (int_neg:int->int)
           ((aset:cform->int->bool) (a0:cform) UNION
            (aset:cform->int->bool) (a1:cform))) /\
  (!(a0:cform) (a1:cform).
       (bset:cform->int->bool) ((mirror:cform->cform) (a0:cform)) =
       (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int)
       ((aset:cform->int->bool) (a0:cform)) /\
       (bset:cform->int->bool) ((mirror:cform->cform) (a1:cform)) =
       (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int)
       ((aset:cform->int->bool) (a1:cform))
       ==> (IMAGE:(int->int)->(int->bool)->int->bool)
           (int_neg:int->int)
           ((aset:cform->int->bool) (a0:cform)) UNION
           (IMAGE:(int->int)->(int->bool)->int->bool)
           (int_neg:int->int)
           ((aset:cform->int->bool) (a1:cform)) =
           (IMAGE:(int->int)->(int->bool)->int->bool)
           (int_neg:int->int)
           ((aset:cform->int->bool) (a0:cform) UNION
            (aset:cform->int->bool) (a1:cform))) /\
  {} = (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int) {} [2]
    by REWRITE_TAC [IMAGE_CLAUSES; IMAGE_UNION];
  (!(a:int).
       (bset:cform->int->bool)
       ((mirror:cform->cform) ((Lt:int->cform) (a:int))) =
       (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int)
       ((aset:cform->int->bool) ((Lt:int->cform) (a:int)))) /\
  (!(a:int).
       (bset:cform->int->bool)
       ((mirror:cform->cform) ((Gt:int->cform) (a:int))) =
       (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int)
       ((aset:cform->int->bool) ((Gt:int->cform) (a:int)))) /\
  (!(a:int).
       (bset:cform->int->bool)
       ((mirror:cform->cform) ((Eq:int->cform) (a:int))) =
       (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int)
       ((aset:cform->int->bool) ((Eq:int->cform) (a:int)))) /\
  (!(a:int).
       (bset:cform->int->bool)
       ((mirror:cform->cform) ((Ne:int->cform) (a:int))) =
       (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int)
       ((aset:cform->int->bool) ((Ne:int->cform) (a:int)))) /\
  (!(a0:int) (a1:int).
       (bset:cform->int->bool)
       ((mirror:cform->cform)
       ((Divides:int->int->cform) (a0:int) (a1:int))) =
       (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int)
       ((aset:cform->int->bool)
       ((Divides:int->int->cform) (a0:int) (a1:int)))) /\
  (!(a0:int) (a1:int).
       (bset:cform->int->bool)
       ((mirror:cform->cform)
       ((Ndivides:int->int->cform) (a0:int) (a1:int))) =
       (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int)
       ((aset:cform->int->bool)
       ((Ndivides:int->int->cform) (a0:int) (a1:int)))) /\
  (!(a0:cform) (a1:cform).
       (bset:cform->int->bool) ((mirror:cform->cform) (a0:cform)) =
       (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int)
       ((aset:cform->int->bool) (a0:cform)) /\
       (bset:cform->int->bool) ((mirror:cform->cform) (a1:cform)) =
       (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int)
       ((aset:cform->int->bool) (a1:cform))
       ==> (bset:cform->int->bool)
           ((mirror:cform->cform)
           ((And:cform->cform->cform) (a0:cform) (a1:cform))) =
           (IMAGE:(int->int)->(int->bool)->int->bool)
           (int_neg:int->int)
           ((aset:cform->int->bool)
           ((And:cform->cform->cform) (a0:cform) (a1:cform)))) /\
  (!(a0:cform) (a1:cform).
       (bset:cform->int->bool) ((mirror:cform->cform) (a0:cform)) =
       (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int)
       ((aset:cform->int->bool) (a0:cform)) /\
       (bset:cform->int->bool) ((mirror:cform->cform) (a1:cform)) =
       (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int)
       ((aset:cform->int->bool) (a1:cform))
       ==> (bset:cform->int->bool)
           ((mirror:cform->cform)
           ((Or:cform->cform->cform) (a0:cform) (a1:cform))) =
           (IMAGE:(int->int)->(int->bool)->int->bool)
           (int_neg:int->int)
           ((aset:cform->int->bool)
           ((Or:cform->cform->cform) (a0:cform) (a1:cform)))) /\
  (!(a:bool).
       (bset:cform->int->bool)
       ((mirror:cform->cform) ((Nox:bool->cform) (a:bool))) =
       (IMAGE:(int->int)->(int->bool)->int->bool) (int_neg:int->int)
       ((aset:cform->int->bool) ((Nox:bool->cform) (a:bool)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [mirror; aset; bset]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC cform_INDUCT),3;
|miz}));;

let MINUSINF_MIRROR = Miz3_inline.prove
 (`!p. minusinf (mirror p) = mirror (plusinf p)`,
  ("@binding:Examples/cooper.ml:339:4:MINUSINF_MIRROR:0", {miz|!(p:cform).
    (minusinf:cform->cform) ((mirror:cform->cform) (p:cform)) =
    (mirror:cform->cform) ((plusinf:cform->cform) (p:cform)) [1]
proof
  (!(a:int).
       (minusinf:cform->cform)
       ((mirror:cform->cform) ((Lt:int->cform) (a:int))) =
       (mirror:cform->cform)
       ((plusinf:cform->cform) ((Lt:int->cform) (a:int)))) /\
  (!(a:int).
       (minusinf:cform->cform)
       ((mirror:cform->cform) ((Gt:int->cform) (a:int))) =
       (mirror:cform->cform)
       ((plusinf:cform->cform) ((Gt:int->cform) (a:int)))) /\
  (!(a:int).
       (minusinf:cform->cform)
       ((mirror:cform->cform) ((Eq:int->cform) (a:int))) =
       (mirror:cform->cform)
       ((plusinf:cform->cform) ((Eq:int->cform) (a:int)))) /\
  (!(a:int).
       (minusinf:cform->cform)
       ((mirror:cform->cform) ((Ne:int->cform) (a:int))) =
       (mirror:cform->cform)
       ((plusinf:cform->cform) ((Ne:int->cform) (a:int)))) /\
  (!(a0:int) (a1:int).
       (minusinf:cform->cform)
       ((mirror:cform->cform)
       ((Divides:int->int->cform) (a0:int) (a1:int))) =
       (mirror:cform->cform)
       ((plusinf:cform->cform)
       ((Divides:int->int->cform) (a0:int) (a1:int)))) /\
  (!(a0:int) (a1:int).
       (minusinf:cform->cform)
       ((mirror:cform->cform)
       ((Ndivides:int->int->cform) (a0:int) (a1:int))) =
       (mirror:cform->cform)
       ((plusinf:cform->cform)
       ((Ndivides:int->int->cform) (a0:int) (a1:int)))) /\
  (!(a0:cform) (a1:cform).
       (minusinf:cform->cform) ((mirror:cform->cform) (a0:cform)) =
       (mirror:cform->cform) ((plusinf:cform->cform) (a0:cform)) /\
       (minusinf:cform->cform) ((mirror:cform->cform) (a1:cform)) =
       (mirror:cform->cform) ((plusinf:cform->cform) (a1:cform))
       ==> (minusinf:cform->cform)
           ((mirror:cform->cform)
           ((And:cform->cform->cform) (a0:cform) (a1:cform))) =
           (mirror:cform->cform)
           ((plusinf:cform->cform)
           ((And:cform->cform->cform) (a0:cform) (a1:cform)))) /\
  (!(a0:cform) (a1:cform).
       (minusinf:cform->cform) ((mirror:cform->cform) (a0:cform)) =
       (mirror:cform->cform) ((plusinf:cform->cform) (a0:cform)) /\
       (minusinf:cform->cform) ((mirror:cform->cform) (a1:cform)) =
       (mirror:cform->cform) ((plusinf:cform->cform) (a1:cform))
       ==> (minusinf:cform->cform)
           ((mirror:cform->cform)
           ((Or:cform->cform->cform) (a0:cform) (a1:cform))) =
           (mirror:cform->cform)
           ((plusinf:cform->cform)
           ((Or:cform->cform->cform) (a0:cform) (a1:cform)))) /\
  (!(a:bool).
       (minusinf:cform->cform)
       ((mirror:cform->cform) ((Nox:bool->cform) (a:bool))) =
       (mirror:cform->cform)
       ((plusinf:cform->cform) ((Nox:bool->cform) (a:bool)))) [2]
    by SIMP_TAC [plusinf; minusinf; mirror];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC cform_INDUCT),2;
|miz}));;

let PLUSINF_MIRROR = Miz3_inline.prove
 (`!p. plusinf p = mirror(minusinf (mirror p))`,
  ("@binding:Examples/cooper.ml:343:4:PLUSINF_MIRROR:0", {miz|!(p:cform).
    (plusinf:cform->cform) (p:cform) =
    (mirror:cform->cform)
    ((minusinf:cform->cform) ((mirror:cform->cform) (p:cform))) [1]
proof
  (!(a:int).
       (plusinf:cform->cform) ((Lt:int->cform) (a:int)) =
       (mirror:cform->cform)
       ((minusinf:cform->cform)
       ((mirror:cform->cform) ((Lt:int->cform) (a:int))))) /\
  (!(a:int).
       (plusinf:cform->cform) ((Gt:int->cform) (a:int)) =
       (mirror:cform->cform)
       ((minusinf:cform->cform)
       ((mirror:cform->cform) ((Gt:int->cform) (a:int))))) /\
  (!(a:int).
       (plusinf:cform->cform) ((Eq:int->cform) (a:int)) =
       (mirror:cform->cform)
       ((minusinf:cform->cform)
       ((mirror:cform->cform) ((Eq:int->cform) (a:int))))) /\
  (!(a:int).
       (plusinf:cform->cform) ((Ne:int->cform) (a:int)) =
       (mirror:cform->cform)
       ((minusinf:cform->cform)
       ((mirror:cform->cform) ((Ne:int->cform) (a:int))))) /\
  (!(a0:int) (a1:int).
       (plusinf:cform->cform)
       ((Divides:int->int->cform) (a0:int) (a1:int)) =
       (mirror:cform->cform)
       ((minusinf:cform->cform)
       ((mirror:cform->cform)
       ((Divides:int->int->cform) (a0:int) (a1:int))))) /\
  (!(a0:int) (a1:int).
       (plusinf:cform->cform)
       ((Ndivides:int->int->cform) (a0:int) (a1:int)) =
       (mirror:cform->cform)
       ((minusinf:cform->cform)
       ((mirror:cform->cform)
       ((Ndivides:int->int->cform) (a0:int) (a1:int))))) /\
  (!(a0:cform) (a1:cform).
       (plusinf:cform->cform) (a0:cform) =
       (mirror:cform->cform)
       ((minusinf:cform->cform) ((mirror:cform->cform) (a0:cform))) /\
       (plusinf:cform->cform) (a1:cform) =
       (mirror:cform->cform)
       ((minusinf:cform->cform) ((mirror:cform->cform) (a1:cform)))
       ==> (plusinf:cform->cform)
           ((And:cform->cform->cform) (a0:cform) (a1:cform)) =
           (mirror:cform->cform)
           ((minusinf:cform->cform)
           ((mirror:cform->cform)
           ((And:cform->cform->cform) (a0:cform) (a1:cform))))) /\
  (!(a0:cform) (a1:cform).
       (plusinf:cform->cform) (a0:cform) =
       (mirror:cform->cform)
       ((minusinf:cform->cform) ((mirror:cform->cform) (a0:cform))) /\
       (plusinf:cform->cform) (a1:cform) =
       (mirror:cform->cform)
       ((minusinf:cform->cform) ((mirror:cform->cform) (a1:cform)))
       ==> (plusinf:cform->cform)
           ((Or:cform->cform->cform) (a0:cform) (a1:cform)) =
           (mirror:cform->cform)
           ((minusinf:cform->cform)
           ((mirror:cform->cform)
           ((Or:cform->cform->cform) (a0:cform) (a1:cform))))) /\
  (!(a:bool).
       (plusinf:cform->cform) ((Nox:bool->cform) (a:bool)) =
       (mirror:cform->cform)
       ((minusinf:cform->cform)
       ((mirror:cform->cform) ((Nox:bool->cform) (a:bool))))) [2]
    by SIMP_TAC [plusinf; minusinf; mirror; INT_NEG_NEG];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC cform_INDUCT),2;
|miz}));;

let ALLDIVIDE_MIRROR = Miz3_inline.prove
 (`!p d. alldivide d (mirror p) = alldivide d p`,
  ("@binding:Examples/cooper.ml:348:4:ALLDIVIDE_MIRROR:0", {miz|!(p:cform) (d:int).
    (alldivide:int->cform->bool) (d:int)
    ((mirror:cform->cform) (p:cform)) =
    (alldivide:int->cform->bool) (d:int) (p:cform) [1]
proof
  (!(a:int) (d:int).
       (alldivide:int->cform->bool) (d:int)
       ((mirror:cform->cform) ((Lt:int->cform) (a:int))) =
       (alldivide:int->cform->bool) (d:int) ((Lt:int->cform) (a:int))) /\
  (!(a:int) (d:int).
       (alldivide:int->cform->bool) (d:int)
       ((mirror:cform->cform) ((Gt:int->cform) (a:int))) =
       (alldivide:int->cform->bool) (d:int) ((Gt:int->cform) (a:int))) /\
  (!(a:int) (d:int).
       (alldivide:int->cform->bool) (d:int)
       ((mirror:cform->cform) ((Eq:int->cform) (a:int))) =
       (alldivide:int->cform->bool) (d:int) ((Eq:int->cform) (a:int))) /\
  (!(a:int) (d:int).
       (alldivide:int->cform->bool) (d:int)
       ((mirror:cform->cform) ((Ne:int->cform) (a:int))) =
       (alldivide:int->cform->bool) (d:int) ((Ne:int->cform) (a:int))) /\
  (!(a0:int) (a1:int) (d:int).
       (alldivide:int->cform->bool) (d:int)
       ((mirror:cform->cform)
       ((Divides:int->int->cform) (a0:int) (a1:int))) =
       (alldivide:int->cform->bool) (d:int)
       ((Divides:int->int->cform) (a0:int) (a1:int))) /\
  (!(a0:int) (a1:int) (d:int).
       (alldivide:int->cform->bool) (d:int)
       ((mirror:cform->cform)
       ((Ndivides:int->int->cform) (a0:int) (a1:int))) =
       (alldivide:int->cform->bool) (d:int)
       ((Ndivides:int->int->cform) (a0:int) (a1:int))) /\
  (!(a0:cform) (a1:cform).
       (!(d:int).
            (alldivide:int->cform->bool) (d:int)
            ((mirror:cform->cform) (a0:cform)) =
            (alldivide:int->cform->bool) (d:int) (a0:cform)) /\
       (!(d:int).
            (alldivide:int->cform->bool) (d:int)
            ((mirror:cform->cform) (a1:cform)) =
            (alldivide:int->cform->bool) (d:int) (a1:cform))
       ==> (!(d:int).
                (alldivide:int->cform->bool) (d:int)
                ((mirror:cform->cform)
                ((And:cform->cform->cform) (a0:cform) (a1:cform))) =
                (alldivide:int->cform->bool) (d:int)
                ((And:cform->cform->cform) (a0:cform) (a1:cform)))) /\
  (!(a0:cform) (a1:cform).
       (!(d:int).
            (alldivide:int->cform->bool) (d:int)
            ((mirror:cform->cform) (a0:cform)) =
            (alldivide:int->cform->bool) (d:int) (a0:cform)) /\
       (!(d:int).
            (alldivide:int->cform->bool) (d:int)
            ((mirror:cform->cform) (a1:cform)) =
            (alldivide:int->cform->bool) (d:int) (a1:cform))
       ==> (!(d:int).
                (alldivide:int->cform->bool) (d:int)
                ((mirror:cform->cform)
                ((Or:cform->cform->cform) (a0:cform) (a1:cform))) =
                (alldivide:int->cform->bool) (d:int)
                ((Or:cform->cform->cform) (a0:cform) (a1:cform)))) /\
  (!(a:bool) (d:int).
       (alldivide:int->cform->bool) (d:int)
       ((mirror:cform->cform) ((Nox:bool->cform) (a:bool))) =
       (alldivide:int->cform->bool) (d:int)
       ((Nox:bool->cform) (a:bool))) [2] by SIMP_TAC [mirror; alldivide];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC cform_INDUCT),2;
|miz}));;

let EXISTS_NEG = Miz3_inline.prove
 (`(?x. P(--x)) <=> (?x. P(x))`,
  ("@binding:Examples/cooper.ml:352:4:EXISTS_NEG:0", {miz|parameter P be int->bool;
(?(x:int). (P:int->bool) ((int_neg:int->int) (x:int))) =
(?(x:int). (P:int->bool) (x:int)) [1] by MESON_TAC [INT_NEG_NEG];
|miz}));;

let FORALL_NEG = Miz3_inline.prove
 (`(!x. P(--x)) <=> (!x. P x)`,
  ("@binding:Examples/cooper.ml:356:4:FORALL_NEG:0", {miz|parameter P be int->bool;
(!(x:int). (P:int->bool) ((int_neg:int->int) (x:int))) =
(!(x:int). (P:int->bool) (x:int)) [1] by MESON_TAC [INT_NEG_NEG];
|miz}));;

let EXISTS_MOD_IMP = Miz3_inline.prove
 (`!P d. (!c x. P(x + c * d) <=> P(x)) /\ (?j. &1 <= j /\ j <= d /\ P(--j))
         ==> ?j. &1 <= j /\ j <= d /\ P(j)`,
  ("@binding:Examples/cooper.ml:360:4:EXISTS_MOD_IMP:0", {miz|!(P:int->bool) (d:int).
    (!(c:int) (x:int).
         (P:int->bool)
         ((int_add:int->int->int) (x:int)
         ((int_mul:int->int->int) (c:int) (d:int))) =
         (P:int->bool) (x:int)) /\
    (?(j:int).
         (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
         (int_le:int->int->bool) (j:int) (d:int) /\
         (P:int->bool) ((int_neg:int->int) (j:int)))
    ==> (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             (P:int->bool) (j:int)) [1]
proof
  !(j:int) (d:int) (P:int->bool).
      (P:int->bool) ((int_neg:int->int) (j:int))
      ==> (int_le:int->int->bool) (j:int) (d:int)
      ==> (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int)
      ==> (!(c:int) (x:int).
               (P:int->bool)
               ((int_add:int->int->int) (x:int)
               ((int_mul:int->int->int) (c:int) (d:int))) =
               (P:int->bool) (x:int))
      ==> (?(j:int).
               (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
               (int_le:int->int->bool) (j:int) (d:int) /\
               (P:int->bool) (j:int)) [2]
  proof
    let j d be int;
    let P be int->bool;
    assume (P:int->bool) ((int_neg:int->int) (j:int)) [3];
    assume (int_le:int->int->bool) (j:int) (d:int) [4];
    assume (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) [5];
    assume !(c:int) (x:int).
               (P:int->bool)
               ((int_add:int->int->int) (x:int)
               ((int_mul:int->int->int) (c:int) (d:int))) =
               (P:int->bool) (x:int) [6];
    (d:int) = (j:int)
    ==> (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             (P:int->bool) (j:int)) [7]
    proof
      assume (d:int) = (j:int) [8];
      (P:int->bool) (j:int)
      ==> (?(j':int).
               (int_le:int->int->bool) ((int_of_num:num->int)1)
               (j':int) /\
               (int_le:int->int->bool) (j':int) (j:int) /\
               (P:int->bool) (j':int)) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [INT_LE_REFL]),5,4,3,8;
      (P:int->bool)
      ((int_add:int->int->int) (d:int)
      ((int_mul:int->int->int)
       ((int_neg:int->int) ((int_of_num:num->int)2))
      (d:int))) =
      (P:int->bool) (d:int)
      ==> (?(j:int).
               (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
               (int_le:int->int->bool) (j:int) (d:int) /\
               (P:int->bool) (j:int)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [INT_ARITH (parse_term "d + --(&2) * d = --d")]),5,4,3,8,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "--(&2)"; parse_term "d:int"]))),6,5,4,3,8,10;
    ~((d:int) = (j:int))
    ==> (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             (P:int->bool) (j:int)) [11]
    proof
      assume ~((d:int) = (j:int)) [12];
      (P:int->bool) ((int_sub:int->int->int) (d:int) (j:int))
      ==> (?(j:int).
               (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
               (int_le:int->int->bool) (j:int) (d:int) /\
               (P:int->bool) (j:int)) [13]
      proof
        assume (P:int->bool) ((int_sub:int->int->int) (d:int) (j:int)) [14];
        ~((d:int) = (j:int))
        ==> (int_le:int->int->bool) (j:int) (d:int)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)1)
            ((int_sub:int->int->int) (d:int) (j:int)) /\
            (int_le:int->int->bool)
            ((int_sub:int->int->int) (d:int) (j:int))
            (d:int) [15]
          by MIZ3_HOL_CONTEXT [""; ""] (INT_ARITH_TAC),3,14;
        (int_le:int->int->bool) ((int_of_num:num->int)1)
        ((int_sub:int->int->int) (d:int) (j:int)) /\
        (int_le:int->int->bool)
        ((int_sub:int->int->int) (d:int) (j:int))
        (d:int) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "&1 <= j"; parse_term "j <= d"; parse_term "~(d:int = j)"]),5,4,3,12,14,15;
        (int_le:int->int->bool) ((int_of_num:num->int)1)
        ((int_sub:int->int->int) (d:int) (j:int)) /\
        (int_le:int->int->bool)
        ((int_sub:int->int->int) (d:int) (j:int))
        (d:int) /\
        (P:int->bool) ((int_sub:int->int->int) (d:int) (j:int)) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,12,14,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "d - j")),5,4,3,12,14,17;
      (P:int->bool)
      ((int_add:int->int->int) ((int_neg:int->int) (j:int))
      ((int_mul:int->int->int) ((int_of_num:num->int)1) (d:int))) =
      (P:int->bool) ((int_neg:int->int) (j:int))
      ==> (?(j:int).
               (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
               (int_le:int->int->bool) (j:int) (d:int) /\
               (P:int->bool) (j:int)) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [INT_ARITH (parse_term "--j + &1 * d = d - j")]),5,4,3,12,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "&1"; parse_term "--j"]))),6,5,4,3,12,18;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "d:int = j")),6,5,4,3,7,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let EXISTS_MOD_EQ = Miz3_inline.prove
 (`!P d. (!c x. P(x + c * d) <=> P(x))
         ==> ((?j. &1 <= j /\ j <= d /\ P(--j)) <=>
              (?j. &1 <= j /\ j <= d /\ P(j)))`,
  ("@binding:Examples/cooper.ml:373:4:EXISTS_MOD_EQ:0", {miz|!(P:int->bool) (d:int).
    (!(c:int) (x:int).
         (P:int->bool)
         ((int_add:int->int->int) (x:int)
         ((int_mul:int->int->int) (c:int) (d:int))) =
         (P:int->bool) (x:int))
    ==> (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             (P:int->bool) ((int_neg:int->int) (j:int))) =
        (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             (P:int->bool) (j:int)) [1]
proof
  !(d:int) (P:int->bool).
      (!(c:int) (x:int).
           (P:int->bool)
           ((int_add:int->int->int) (x:int)
           ((int_mul:int->int->int) (c:int) (d:int))) =
           (P:int->bool) (x:int))
      ==> (?(j:int).
               (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
               (int_le:int->int->bool) (j:int) (d:int) /\
               (P:int->bool) ((int_neg:int->int) (j:int))) =
          (?(j:int).
               (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
               (int_le:int->int->bool) (j:int) (d:int) /\
               (P:int->bool) (j:int)) [2]
  proof
    let d be int;
    let P be int->bool;
    assume !(c:int) (x:int).
               (P:int->bool)
               ((int_add:int->int->int) (x:int)
               ((int_mul:int->int->int) (c:int) (d:int))) =
               (P:int->bool) (x:int) [3];
    ((!(c:int) (x:int).
          (P:int->bool)
          ((int_add:int->int->int) (x:int)
          ((int_mul:int->int->int) (c:int) (d:int))) =
          (P:int->bool) (x:int)) /\
     (?(j:int).
          (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
          (int_le:int->int->bool) (j:int) (d:int) /\
          (P:int->bool) ((int_neg:int->int) (j:int)))
     ==> (?(j:int).
              (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
              (int_le:int->int->bool) (j:int) (d:int) /\
              (P:int->bool) (j:int)))
    ==> (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             (P:int->bool) ((int_neg:int->int) (j:int)))
    ==> (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             (P:int->bool) (j:int)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_NEG_NEG]),3;
    (!(d:int).
         (!(c:int) (x:int).
              (P:int->bool)
              ((int_add:int->int->int) (x:int)
              ((int_mul:int->int->int) (c:int) (d:int))) =
              (P:int->bool) (x:int)) /\
         (?(j:int).
              (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
              (int_le:int->int->bool) (j:int) (d:int) /\
              (P:int->bool) ((int_neg:int->int) (j:int)))
         ==> (?(j:int).
                  (int_le:int->int->bool) ((int_of_num:num->int)1)
                  (j:int) /\
                  (int_le:int->int->bool) (j:int) (d:int) /\
                  (P:int->bool) (j:int)))
    ==> (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             (P:int->bool) ((int_neg:int->int) (j:int)))
    ==> (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             (P:int->bool) (j:int)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "d:int")))),3,4;
    (?(j:int).
         (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
         (int_le:int->int->bool) (j:int) (d:int) /\
         (P:int->bool) ((int_neg:int->int) (j:int)))
    ==> (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             (P:int->bool) (j:int)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "P:int->bool") EXISTS_MOD_IMP)),3,5;
    ((!(c:int) (x:int).
          (P:int->bool)
          ((int_neg:int->int)
          ((int_add:int->int->int) (x:int)
          ((int_mul:int->int->int) (c:int) (d:int)))) =
          (P:int->bool) ((int_neg:int->int) (x:int))) /\
     (?(j:int).
          (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
          (int_le:int->int->bool) (j:int) (d:int) /\
          (P:int->bool) (j:int))
     ==> (?(j:int).
              (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
              (int_le:int->int->bool) (j:int) (d:int) /\
              (P:int->bool) ((int_neg:int->int) (j:int))))
    ==> (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             (P:int->bool) (j:int))
    ==> (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             (P:int->bool) ((int_neg:int->int) (j:int))) [7]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [INT_ARITH (parse_term "--(x + c * d) = --x + --c * d"); FORALL_NEG]),3;
    ((!(c:int) (x:int).
          (\(x:int). (P:int->bool) ((int_neg:int->int) (x:int)))
          ((int_add:int->int->int) (x:int)
          ((int_mul:int->int->int) (c:int) (d:int))) =
          (\(x:int). (P:int->bool) ((int_neg:int->int) (x:int)))
          (x:int)) /\
     (?(j:int).
          (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
          (int_le:int->int->bool) (j:int) (d:int) /\
          (\(x:int). (P:int->bool) ((int_neg:int->int) (x:int)))
          ((int_neg:int->int) (j:int)))
     ==> (?(j:int).
              (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
              (int_le:int->int->bool) (j:int) (d:int) /\
              (\(x:int). (P:int->bool) ((int_neg:int->int) (x:int)))
              (j:int)))
    ==> (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             (P:int->bool) (j:int))
    ==> (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             (P:int->bool) ((int_neg:int->int) (j:int))) [8]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_NEG_NEG])),3,7;
    (!(d:int).
         (!(c:int) (x:int).
              (\(x:int). (P:int->bool) ((int_neg:int->int) (x:int)))
              ((int_add:int->int->int) (x:int)
              ((int_mul:int->int->int) (c:int) (d:int))) =
              (\(x:int). (P:int->bool) ((int_neg:int->int) (x:int)))
              (x:int)) /\
         (?(j:int).
              (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
              (int_le:int->int->bool) (j:int) (d:int) /\
              (\(x:int). (P:int->bool) ((int_neg:int->int) (x:int)))
              ((int_neg:int->int) (j:int)))
         ==> (?(j:int).
                  (int_le:int->int->bool) ((int_of_num:num->int)1)
                  (j:int) /\
                  (int_le:int->int->bool) (j:int) (d:int) /\
                  (\(x:int).
                       (P:int->bool) ((int_neg:int->int) (x:int)))
                  (j:int)))
    ==> (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             (P:int->bool) (j:int))
    ==> (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             (P:int->bool) ((int_neg:int->int) (j:int))) [9]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "d:int"))))),3,8;
    (?(j:int).
         (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
         (int_le:int->int->bool) (j:int) (d:int) /\
         (P:int->bool) (j:int))
    ==> (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             (P:int->bool) ((int_neg:int->int) (j:int))) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "\\x. P(--x):bool") EXISTS_MOD_IMP)),3,9;
  qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),3,6,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MAINTHM_A = Miz3_inline.prove
 (`!p d. alldivide d p /\ &0 < d
         ==> ((?x. interp x p) <=>
              ?j. &1 <= j /\ j <= d /\
                  (interp j (plusinf p) \/
                   ?a. a IN aset p /\ interp (a - j) p))`,
  ("@binding:Examples/cooper.ml:384:4:MAINTHM_A:0", {miz|!(p:cform) (d:int).
    (alldivide:int->cform->bool) (d:int) (p:cform) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
    ==> (?(x:int). (interp:int->cform->bool) (x:int) (p:cform)) =
        (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             ((interp:int->cform->bool) (j:int)
              ((plusinf:cform->cform) (p:cform)) \/
              (?(a:int).
                   (a:int) IN (aset:cform->int->bool) (p:cform) /\
                   (interp:int->cform->bool)
                   ((int_sub:int->int->int) (a:int) (j:int))
                   (p:cform)))) [1]
proof
  !(d:int) (p:cform).
      (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
      ==> (alldivide:int->cform->bool) (d:int) (p:cform)
      ==> (?(x:int). (interp:int->cform->bool) (x:int) (p:cform)) =
          (?(j:int).
               (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
               (int_le:int->int->bool) (j:int) (d:int) /\
               ((interp:int->cform->bool) (j:int)
                ((plusinf:cform->cform) (p:cform)) \/
                (?(a:int).
                     (a:int) IN (aset:cform->int->bool) (p:cform) /\
                     (interp:int->cform->bool)
                     ((int_sub:int->int->int) (a:int) (j:int))
                     (p:cform)))) [2]
  proof
    let d be int;
    let p be cform;
    assume (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int) [3];
    assume (alldivide:int->cform->bool) (d:int) (p:cform) [4];
    !(q:cform).
        (alldivide:int->cform->bool) (d:int) (q:cform)
        ==> (?(j:int).
                 (int_le:int->int->bool) ((int_of_num:num->int)1)
                 (j:int) /\
                 (int_le:int->int->bool) (j:int) (d:int) /\
                 (interp:int->cform->bool) (j:int)
                 ((minusinf:cform->cform) (q:cform))) =
            (?(j:int).
                 (int_le:int->int->bool) ((int_of_num:num->int)1)
                 (j:int) /\
                 (int_le:int->int->bool) (j:int) (d:int) /\
                 (interp:int->cform->bool) ((int_neg:int->int) (j:int))
                 ((minusinf:cform->cform) (q:cform))) [5]
    proof
      let q be cform;
      assume (alldivide:int->cform->bool) (d:int) (q:cform) [6];
      !(c:int) (x:int).
          (interp:int->cform->bool) (x:int)
          ((minusinf:cform->cform) (q:cform)) =
          (interp:int->cform->bool)
          ((int_add:int->int->int) (x:int)
          ((int_mul:int->int->int) (c:int) (d:int)))
          ((minusinf:cform->cform) (q:cform)) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [GSYM MINUSINF_REPEATS]),4,3,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (GSYM EXISTS_MOD_EQ)),4,3,6,7;
    !(q:cform).
        (alldivide:int->cform->bool) (d:int) (q:cform)
        ==> (?(j:int).
                 (int_le:int->int->bool) ((int_of_num:num->int)1)
                 (j:int) /\
                 (int_le:int->int->bool) (j:int) (d:int) /\
                 (interp:int->cform->bool) (j:int)
                 ((minusinf:cform->cform) (q:cform))) =
            (?(j:int).
                 (int_le:int->int->bool) ((int_of_num:num->int)1)
                 (j:int) /\
                 (int_le:int->int->bool) (j:int) (d:int) /\
                 (interp:int->cform->bool) (j:int)
                 ((mirror:cform->cform)
                 ((minusinf:cform->cform) (q:cform)))) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INTERP_MIRROR]),4,3,5;
    (alldivide:int->cform->bool) (d:int)
    ((mirror:cform->cform) (p:cform))
    ==> (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             (interp:int->cform->bool) (j:int)
             ((minusinf:cform->cform)
             ((mirror:cform->cform) (p:cform)))) =
        (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             (interp:int->cform->bool) (j:int)
             ((mirror:cform->cform)
             ((minusinf:cform->cform)
             ((mirror:cform->cform) (p:cform))))) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "mirror p"), (parse_term "q:cform"))),4,3,8;
    (?(j:int).
         (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
         (int_le:int->int->bool) (j:int) (d:int) /\
         (interp:int->cform->bool) (j:int)
         ((minusinf:cform->cform) ((mirror:cform->cform) (p:cform)))) =
    (?(j:int).
         (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
         (int_le:int->int->bool) (j:int) (d:int) /\
         (interp:int->cform->bool) (j:int)
         ((mirror:cform->cform)
         ((minusinf:cform->cform) ((mirror:cform->cform) (p:cform))))) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM ALLDIVIDE_MIRROR]))),4,3,9;
    (?(j:int).
         (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
         (int_le:int->int->bool) (j:int) (d:int) /\
         (interp:int->cform->bool) (j:int)
         ((minusinf:cform->cform) ((mirror:cform->cform) (p:cform)))) =
    (?(j:int).
         (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
         (int_le:int->int->bool) (j:int) (d:int) /\
         (interp:int->cform->bool) (j:int)
         ((plusinf:cform->cform) (p:cform))) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [PLUSINF_MIRROR]),4,3,10;
    (?(j:int).
         (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
         (int_le:int->int->bool) (j:int) (d:int) /\
         (?(b:int).
              (?(x:int).
                   (b:int) = (int_neg:int->int) (x:int) /\
                   (x:int) IN (aset:cform->int->bool) (p:cform)) /\
              (interp:int->cform->bool)
              ((int_sub:int->int->int) ((int_neg:int->int) (b:int))
              (j:int))
              (p:cform))) =
    (?(j:int).
         (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
         (int_le:int->int->bool) (j:int) (d:int) /\
         (?(a:int).
              (a:int) IN (aset:cform->int->bool) (p:cform) /\
              (interp:int->cform->bool)
              ((int_sub:int->int->int) (a:int) (j:int))
              (p:cform))) [12]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [INT_NEG_NEG]),4,3;
    (?(j:int).
         (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
         (int_le:int->int->bool) (j:int) (d:int) /\
         (?(b:int).
              (b:int) IN
              (IMAGE:(int->int)->(int->bool)->int->bool)
              (int_neg:int->int)
              ((aset:cform->int->bool) (p:cform)) /\
              (interp:int->cform->bool)
              ((int_neg:int->int)
              ((int_add:int->int->int) (b:int) (j:int)))
              (p:cform))) =
    (?(j:int).
         (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
         (int_le:int->int->bool) (j:int) (d:int) /\
         (?(a:int).
              (a:int) IN (aset:cform->int->bool) (p:cform) /\
              (interp:int->cform->bool)
              ((int_sub:int->int->int) (a:int) (j:int))
              (p:cform))) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INT_ARITH (parse_term "--(b + j) = --b - j"); IN_IMAGE]),4,3,12;
    (?(j:int).
         (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
         (int_le:int->int->bool) (j:int) (d:int) /\
         (?(b:int).
              (b:int) IN
              (bset:cform->int->bool) ((mirror:cform->cform) (p:cform)) /\
              (interp:int->cform->bool)
              ((int_add:int->int->int) (b:int) (j:int))
              ((mirror:cform->cform) (p:cform)))) =
    (?(j:int).
         (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
         (int_le:int->int->bool) (j:int) (d:int) /\
         (?(a:int).
              (a:int) IN (aset:cform->int->bool) (p:cform) /\
              (interp:int->cform->bool)
              ((int_sub:int->int->int) (a:int) (j:int))
              (p:cform))) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INTERP_MIRROR; MINUSINF_MIRROR; BSET_MIRROR]),4,3,13;
    ((?(j:int).
          (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
          (int_le:int->int->bool) (j:int) (d:int) /\
          (interp:int->cform->bool) (j:int)
          ((minusinf:cform->cform) ((mirror:cform->cform) (p:cform)))) \/
     (?(j:int).
          (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
          (int_le:int->int->bool) (j:int) (d:int) /\
          (?(b:int).
               (b:int) IN
               (bset:cform->int->bool)
               ((mirror:cform->cform) (p:cform)) /\
               (interp:int->cform->bool)
               ((int_add:int->int->int) (b:int) (j:int))
               ((mirror:cform->cform) (p:cform))))) =
    ((?(j:int).
          (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
          (int_le:int->int->bool) (j:int) (d:int) /\
          (interp:int->cform->bool) (j:int)
          ((plusinf:cform->cform) (p:cform))) \/
     (?(j:int).
          (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
          (int_le:int->int->bool) (j:int) (d:int) /\
          (?(a:int).
               (a:int) IN (aset:cform->int->bool) (p:cform) /\
               (interp:int->cform->bool)
               ((int_sub:int->int->int) (a:int) (j:int))
               (p:cform)))) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (BINOP_TAC),4,3,11,14;
    (?(j:int).
         (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
         (int_le:int->int->bool) (j:int) (d:int) /\
         ((interp:int->cform->bool) (j:int)
          ((minusinf:cform->cform) ((mirror:cform->cform) (p:cform))) \/
          (?(b:int).
               (b:int) IN
               (bset:cform->int->bool)
               ((mirror:cform->cform) (p:cform)) /\
               (interp:int->cform->bool)
               ((int_add:int->int->int) (b:int) (j:int))
               ((mirror:cform->cform) (p:cform))))) =
    (?(j:int).
         (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
         (int_le:int->int->bool) (j:int) (d:int) /\
         ((interp:int->cform->bool) (j:int)
          ((plusinf:cform->cform) (p:cform)) \/
          (?(a:int).
               (a:int) IN (aset:cform->int->bool) (p:cform) /\
               (interp:int->cform->bool)
               ((int_sub:int->int->int) (a:int) (j:int))
               (p:cform)))) [16] by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [TAUT (parse_term "a /\\ (b \\/ c) <=> a /\\ b \\/ a /\\ c");
  TAUT (parse_term "(a \\/ b) /\\ c <=> a /\\ c \\/ b /\\ c");
  EXISTS_OR_THM]),4,3,15;
    (?(x:int).
         (interp:int->cform->bool) (x:int)
         ((mirror:cform->cform) (p:cform))) =
    (?(j:int).
         (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
         (int_le:int->int->bool) (j:int) (d:int) /\
         ((interp:int->cform->bool) (j:int)
          ((minusinf:cform->cform) ((mirror:cform->cform) (p:cform))) \/
          (?(b:int).
               (b:int) IN
               (bset:cform->int->bool)
               ((mirror:cform->cform) (p:cform)) /\
               (interp:int->cform->bool)
               ((int_add:int->int->int) (b:int) (j:int))
               ((mirror:cform->cform) (p:cform)))))
    ==> (?(x:int).
             (interp:int->cform->bool) (x:int)
             ((mirror:cform->cform) (p:cform))) =
        (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             ((interp:int->cform->bool) (j:int)
              ((plusinf:cform->cform) (p:cform)) \/
              (?(a:int).
                   (a:int) IN (aset:cform->int->bool) (p:cform) /\
                   (interp:int->cform->bool)
                   ((int_sub:int->int->int) (a:int) (j:int))
                   (p:cform)))) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,16;
    ((alldivide:int->cform->bool) (d:int)
     ((mirror:cform->cform) (p:cform)) /\
     (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
     ==> (?(x:int).
              (interp:int->cform->bool) (x:int)
              ((mirror:cform->cform) (p:cform))) =
         (?(j:int).
              (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
              (int_le:int->int->bool) (j:int) (d:int) /\
              ((interp:int->cform->bool) (j:int)
               ((minusinf:cform->cform)
               ((mirror:cform->cform) (p:cform))) \/
               (?(b:int).
                    (b:int) IN
                    (bset:cform->int->bool)
                    ((mirror:cform->cform) (p:cform)) /\
                    (interp:int->cform->bool)
                    ((int_add:int->int->int) (b:int) (j:int))
                    ((mirror:cform->cform) (p:cform))))))
    ==> (?(x:int).
             (interp:int->cform->bool) (x:int)
             ((mirror:cform->cform) (p:cform))) =
        (?(j:int).
             (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
             (int_le:int->int->bool) (j:int) (d:int) /\
             ((interp:int->cform->bool) (j:int)
              ((plusinf:cform->cform) (p:cform)) \/
              (?(a:int).
                   (a:int) IN (aset:cform->int->bool) (p:cform) /\
                   (interp:int->cform->bool)
                   ((int_sub:int->int->int) (a:int) (j:int))
                   (p:cform)))) [18]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ALLDIVIDE_MIRROR]),4,3,17;
    (?(x:int).
         (interp:int->cform->bool) (x:int)
         ((mirror:cform->cform) (p:cform))) =
    (?(j:int).
         (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
         (int_le:int->int->bool) (j:int) (d:int) /\
         ((interp:int->cform->bool) (j:int)
          ((plusinf:cform->cform) (p:cform)) \/
          (?(a:int).
               (a:int) IN (aset:cform->int->bool) (p:cform) /\
               (interp:int->cform->bool)
               ((int_sub:int->int->int) (a:int) (j:int))
               (p:cform)))) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPECL [parse_term "mirror p"; parse_term "d:int"] MAINTHM_B)),4,3,18;
    (?(x:int).
         (interp:int->cform->bool) ((int_neg:int->int) (x:int))
         (p:cform)) =
    (?(j:int).
         (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
         (int_le:int->int->bool) (j:int) (d:int) /\
         ((interp:int->cform->bool) (j:int)
          ((plusinf:cform->cform) (p:cform)) \/
          (?(a:int).
               (a:int) IN (aset:cform->int->bool) (p:cform) /\
               (interp:int->cform->bool)
               ((int_sub:int->int->int) (a:int) (j:int))
               (p:cform)))) [20]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM INTERP_MIRROR]),4,3,19;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM EXISTS_NEG]),4,3,20;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Proforma for elimination of coefficient of main variable.                 *)
(* ------------------------------------------------------------------------- *)

let EXISTS_MULTIPLE_THM_1 = Miz3_inline.prove
 (`(?x. P(&1 * x)) <=> ?x. P(x)`,
  ("@binding:Examples/cooper.ml:411:4:EXISTS_MULTIPLE_THM_1:0", {miz|parameter P be int->bool;
(?(x:int).
     (P:int->bool)
     ((int_mul:int->int->int) ((int_of_num:num->int)1) (x:int))) =
(?(x:int). (P:int->bool) (x:int)) [1] by REWRITE_TAC [INT_MUL_LID];
|miz}));;

let EXISTS_MULTIPLE_THM = Miz3_inline.prove
 (`(?x. P(c * x)) <=> ?x. c divides x /\ P(x)`,
  ("@binding:Examples/cooper.ml:415:4:EXISTS_MULTIPLE_THM:0", {miz|parameter c be int;
parameter P be int->bool;
(?(x:int). (P:int->bool) ((int_mul:int->int->int) (c:int) (x:int))) =
(?(x:int).
     (int_divides:int->int->bool) (c:int) (x:int) /\
     (P:int->bool) (x:int)) [1] by MESON_TAC [divides];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Ordering of variables determined by a list, *with* trivial default.       *)
(* ------------------------------------------------------------------------- *)

let rec earlier vars x y =
  match vars with
    z::ovs -> if z = y then false
              else if z = x then true
              else earlier ovs x y
  | [] -> x < y;;

(* ------------------------------------------------------------------------- *)
(* Conversion of integer constant to ML rational number.                     *)
(* This is a tweaked copy of the real-type versions in "real.ml".            *)
(* ------------------------------------------------------------------------- *)

let is_num_const =
  let ptm = `&` in
  fun tm -> try let l,r = dest_comb tm in
                l = ptm && is_numeral r
            with Failure _ -> false;;

let mk_num_const,dest_num_const =
  let ptm = `&` in
  (fun n -> mk_comb(ptm,mk_numeral n)),
  (fun tm -> let l,r = dest_comb tm in
             if l = ptm then dest_numeral r
             else failwith "dest_num_const");;

let is_int_const =
  let ptm = `(--)` in
  fun tm ->
    is_num_const tm ||
    try let l,r = dest_comb tm in
        l = ptm && is_num_const r
    with Failure _ -> false;;

let mk_int_const,dest_int_const =
  let ptm = `(--)` in
  (fun n -> if n </ num 0 then mk_comb(ptm,mk_num_const(minus_num n))
            else mk_num_const n),
  (fun tm -> if try rator tm = ptm with Failure _ -> false then
               minus_num (dest_num_const(rand tm))
             else dest_num_const tm);;

(* ------------------------------------------------------------------------- *)
(* Similar tweaks of all the REAL_INT_..._CONV arith convs in real.ml        *)
(* ------------------------------------------------------------------------- *)

let INT_LE_CONV,INT_LT_CONV,
    INT_GE_CONV,INT_GT_CONV,INT_EQ_CONV =
  let tth =
    TAUT `(F /\ F <=> F) /\ (F /\ T <=> F) /\
          (T /\ F <=> F) /\ (T /\ T <=> T)` in
  let nth = TAUT `(~T <=> F) /\ (~F <=> T)` in
  let NUM2_EQ_CONV =
    COMB2_CONV (RAND_CONV NUM_EQ_CONV) NUM_EQ_CONV THENC
    GEN_REWRITE_CONV I [tth] in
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
                GSYM NOT_LE; GSYM INT_NOT_LE] THEN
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
    ("@binding:Examples/cooper.ml:542:12:__miz3_local_22631:0", {miz|parameter x be num;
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
    ("@binding:Examples/cooper.ml:549:13:__miz3_local_22790:0", {miz|parameter x be num;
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
    ("@binding:Examples/cooper.ml:573:13:__miz3_local_23582:0", {miz|parameter m be num;
-- &m + &m = &0 /\ &m + -- &m = &0 by REWRITE_TAC [INT_ADD_LINV; INT_ADD_RINV];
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
        if rator l = neg_tm then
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
  let n = `n:num` and x = `x:num` in
  let pth1,pth2 = (CONJ_PAIR o prove)
   (`(&x pow n = &(x EXP n)) /\
     ((--(&x)) pow n = if EVEN n then &(x EXP n) else --(&(x EXP n)))`,
    REWRITE_TAC[INT_OF_NUM_POW; INT_POW_NEG]) in
  let tth = Miz3_inline.prove
   (`((if T then x:int else y) = x) /\ ((if F then x:int else y) = y)`,
    ("@binding:Examples/cooper.ml:651:12:__miz3_local_26922:0", {miz|parameter x y be int;
(if true then x else y) = x /\ (if false then x else y) = y by REWRITE_TAC [];
|miz})) in
  let neg_tm = `(--)` in
  (GEN_REWRITE_CONV I [pth1] THENC RAND_CONV NUM_EXP_CONV) ORELSEC
  (GEN_REWRITE_CONV I [pth2] THENC
   RATOR_CONV(RATOR_CONV(RAND_CONV NUM_EVEN_CONV)) THENC
   GEN_REWRITE_CONV I [tth] THENC
   (fun tm -> if rator tm = neg_tm then RAND_CONV(RAND_CONV NUM_EXP_CONV) tm
              else RAND_CONV NUM_EXP_CONV  tm));;

(* ------------------------------------------------------------------------- *)
(* Handy utility functions for int arithmetic terms.                         *)
(* ------------------------------------------------------------------------- *)

let dest_add = dest_binop `(+)`;;
let dest_mul = dest_binop `(*)`;;
let dest_pow = dest_binop `(pow)`;;
let dest_sub = dest_binop `(-)`;;

let is_add = is_binop `(+)`;;
let is_mul = is_binop `(*)`;;
let is_pow = is_binop `(pow)`;;
let is_sub = is_binop `(-)`;;

(* ------------------------------------------------------------------------- *)
(* Instantiate the normalizer.                                               *)
(* ------------------------------------------------------------------------- *)

let POLYNOMIAL_NORMALIZERS =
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
    ("@binding:Examples/cooper.ml:681:12:__miz3_local_28153:0", {miz|(!(x:int) (y:int) (z:int).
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
    ("@binding:Examples/cooper.ml:693:12:__miz3_local_28556:0", {miz|(!(x:int).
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
  and is_semiring_constant = is_int_const
  and SEMIRING_ADD_CONV = INT_ADD_CONV
  and SEMIRING_MUL_CONV = INT_MUL_CONV
  and SEMIRING_POW_CONV = INT_POW_CONV in
  let NORMALIZERS =
   SEMIRING_NORMALIZERS_CONV sth rth
    (is_semiring_constant,
     SEMIRING_ADD_CONV,SEMIRING_MUL_CONV,SEMIRING_POW_CONV) in
  fun vars -> NORMALIZERS(earlier vars);;

let POLYNOMIAL_NEG_CONV vars =
  let cnv,_,_,_,_,_ = POLYNOMIAL_NORMALIZERS vars in cnv;;

let POLYNOMIAL_ADD_CONV vars =
  let _,cnv,_,_,_,_ = POLYNOMIAL_NORMALIZERS vars in cnv;;

let POLYNOMIAL_SUB_CONV vars =
  let _,_,cnv,_,_,_ = POLYNOMIAL_NORMALIZERS vars in cnv;;

let POLYNOMIAL_MUL_CONV vars =
  let _,_,_,cnv,_,_ = POLYNOMIAL_NORMALIZERS vars in cnv;;

let POLYNOMIAL_POW_CONV vars =
  let _,_,_,_,cnv,_ = POLYNOMIAL_NORMALIZERS vars in cnv;;

let POLYNOMIAL_CONV vars =
  let _,_,_,_,_,cnv = POLYNOMIAL_NORMALIZERS vars in cnv;;

(* ------------------------------------------------------------------------- *)
(* Slight variants of these functions for procedure below.                   *)
(* ------------------------------------------------------------------------- *)

let LINEAR_CMUL =
  let mul_tm = `(*)` in
  fun vars n tm ->
    POLYNOMIAL_MUL_CONV vars (mk_comb(mk_comb(mul_tm,mk_int_const n),tm));;

(* ------------------------------------------------------------------------- *)
(* Linearize a formula, dealing with non-strict inequalities.                *)
(* ------------------------------------------------------------------------- *)

let LINEARIZE_CONV =
  let rew_conv = GEN_REWRITE_CONV I
    [CONJ (REFL `c divides e`)
          (INT_ARITH
              `(s < t <=> &0 < t - s) /\
               (~(s < t) <=> &0 < (s + &1) - t) /\
               (s > t <=> &0 < s - t) /\
               (~(s > t) <=> &0 < (t + &1) - s) /\
               (s <= t <=> &0 < (t + &1) - s) /\
               (~(s <= t) <=> &0 < s - t) /\
               (s >= t <=> &0 < (s + &1) - t) /\
               (~(s >= t) <=> &0 < t - s) /\
               ((s = t) <=> (&0 = s - t))`)]
  and true_tm = `T` and false_tm = `F` in
  let rec conv vars tm =
    try (rew_conv THENC RAND_CONV(POLYNOMIAL_CONV vars)) tm with Failure _ ->
    if is_exists tm || is_forall tm then
      let x = bndvar(rand tm) in BINDER_CONV (conv (x::vars)) tm
    else if is_neg tm then
      RAND_CONV (conv vars) tm
    else if is_conj tm || is_disj tm || is_imp tm || is_iff tm then
      BINOP_CONV (conv vars) tm
    else if tm = true_tm || tm = false_tm then REFL tm
    else failwith "LINEARIZE_CONV: Unexpected term type" in
  conv;;

(* ------------------------------------------------------------------------- *)
(* Get the coefficient of x, assumed to be first term, if there at all.      *)
(* ------------------------------------------------------------------------- *)

let coefficient x tm =
  try let l,r = dest_add tm in
      if l = x then num 1 else
      let c,y = dest_mul l in
      if y = x then dest_int_const c else num 0
  with Failure _ -> try
      let c,y = dest_mul tm in
      if y = x then dest_int_const c else num 0
  with Failure _ -> num 1;;

(* ------------------------------------------------------------------------- *)
(* Find (always positive) LCM of all the multiples of x in formula tm.       *)
(* ------------------------------------------------------------------------- *)

let lcm_num x y = abs_num((x */ y) // gcd_num x y);;

let rec formlcm x tm =
  if is_neg tm then formlcm x (rand tm)
  else if is_conj tm || is_disj tm || is_imp tm || is_iff tm then
     lcm_num (formlcm x (lhand tm)) (formlcm x (rand tm))
  else if is_forall tm || is_exists tm then
     formlcm x (body(rand tm))
  else if not(mem x (frees tm)) then num 1
  else let c = coefficient x (rand tm) in
       if c =/ num 0 then num 1 else c;;

(* ------------------------------------------------------------------------- *)
(* Switch from "x [+ ...]" to "&1 * x [+ ...]" to suit later proforma.       *)
(* ------------------------------------------------------------------------- *)

let MULTIPLY_1_CONV =
  let conv_0 = REWR_CONV(INT_ARITH `x = &1 * x`)
  and conv_1 = REWR_CONV(INT_ARITH `x + a = &1 * x + a`) in
  fun vars tm ->
    let x = hd vars in
    if tm = x then conv_0 tm
    else if is_add tm && lhand tm = x then conv_1 tm
    else REFL tm;;

(* ------------------------------------------------------------------------- *)
(* Adjust all coefficients of x (head variable) to match l in formula tm.    *)
(* ------------------------------------------------------------------------- *)

let ADJUSTCOEFF_CONV =
  let op_eq = `(=):int->int->bool`
  and op_lt = `(<):int->int->bool`
  and op_gt = `(>):int->int->bool`
  and op_divides = `(divides):int->int->bool`
  and c_tm = `c:int`
  and d_tm = `d:int`
  and e_tm = `e:int` in
  let pth_divides = Miz3_inline.prove
   (`~(d = &0) ==> (c divides e <=> (d * c) divides (d * e))`,
    ("@binding:Examples/cooper.ml:819:20:__miz3_local_33459:0", {miz|parameter c d e be int;
~((d:int) = (int_of_num:num->int)0)
==> (int_divides:int->int->bool) (c:int) (e:int) =
    (int_divides:int->int->bool)
    ((int_mul:int->int->int) (d:int) (c:int))
    ((int_mul:int->int->int) (d:int) (e:int)) [1] by SIMP_TAC [divides; GSYM INT_MUL_ASSOC; INT_EQ_MUL_LCANCEL];
|miz}))
  and pth_eq = Miz3_inline.prove
   (`~(d = &0) ==> ((&0 = e) <=> (&0 = d * e))`,
    ("@binding:Examples/cooper.ml:822:15:__miz3_local_33606:0", {miz|parameter d e be int;
~((d:int) = (int_of_num:num->int)0)
==> ((int_of_num:num->int)0 = (e:int)) =
    (int_of_num:num->int)0 =
    (int_mul:int->int->int) (d:int) (e:int) [1]
proof
  assume ~((d:int) = (int_of_num:num->int)0) [2];
  ((e:int) = (int_of_num:num->int)0) =
  (int_mul:int->int->int) (d:int) (e:int) =
  (int_of_num:num->int)0 [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_ENTIRE]),2;
qed by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (BINOP_CONV SYM_CONV)),2,3;
|miz}))
  and pth_lt_pos = Miz3_inline.prove
   (`&0 < d ==> (&0 < e <=> &0 < d * e)`,
    ("@binding:Examples/cooper.ml:826:19:__miz3_local_33767:0", {miz|parameter d e be int;
(int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
==> (int_lt:int->int->bool) ((int_of_num:num->int)0) (e:int) =
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_mul:int->int->int) (d:int) (e:int)) [1]
proof
  assume (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int) [2];
  (int_lt:int->int->bool) ((int_of_num:num->int)0) (e:int) =
  (int_lt:int->int->bool)
  ((int_mul:int->int->int) (d:int) ((int_of_num:num->int)0))
  ((int_mul:int->int->int) (d:int) (e:int)) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [INT_LT_LMUL_EQ]),2;
  (int_lt:int->int->bool)
  ((int_mul:int->int->int) (d:int) ((int_of_num:num->int)0))
  ((int_mul:int->int->int) (d:int) (e:int)) =
  (int_lt:int->int->bool) ((int_of_num:num->int)0)
  ((int_mul:int->int->int) (d:int) (e:int)) [4]
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [INT_MUL_RZERO]),2;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "&0 < e <=> d * &0 < d * e") SUBST1_TAC),2,3,4;
|miz}))
  and pth_gt_pos = Miz3_inline.prove
   (`&0 < d ==> (&0 > e <=> &0 > d * e)`,
    ("@binding:Examples/cooper.ml:830:19:__miz3_local_33976:0", {miz|parameter d e be int;
(int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int)
==> (int_gt:int->int->bool) ((int_of_num:num->int)0) (e:int) =
    (int_gt:int->int->bool) ((int_of_num:num->int)0)
    ((int_mul:int->int->int) (d:int) (e:int)) [1]
proof
  assume (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int) [2];
  (int_lt:int->int->bool) (e:int) ((int_of_num:num->int)0) =
  (int_lt:int->int->bool) ((int_mul:int->int->int) (d:int) (e:int))
  ((int_mul:int->int->int) (d:int) ((int_of_num:num->int)0)) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [INT_LT_LMUL_EQ]),2;
  (int_lt:int->int->bool) ((int_mul:int->int->int) (d:int) (e:int))
  ((int_mul:int->int->int) (d:int) ((int_of_num:num->int)0)) =
  (int_lt:int->int->bool) ((int_mul:int->int->int) (d:int) (e:int))
  ((int_of_num:num->int)0) [4]
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [INT_MUL_RZERO]),2;
  (int_lt:int->int->bool) (e:int) ((int_of_num:num->int)0) =
  (int_lt:int->int->bool) ((int_mul:int->int->int) (d:int) (e:int))
  ((int_of_num:num->int)0) [5]
    by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "e < &0 <=> d * e < d * &0") SUBST1_TAC),2,3,4;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_GT]),2,5;
|miz}))
  and true_tm = `T` and false_tm = `F` in
  let pth_lt_neg = Miz3_inline.prove
   (`d < &0 ==> (&0 < e <=> &0 > d * e)`,
    ("@binding:Examples/cooper.ml:836:19:__miz3_local_34256:0", {miz|parameter d e be int;
(int_lt:int->int->bool) (d:int) ((int_of_num:num->int)0)
==> (int_lt:int->int->bool) ((int_of_num:num->int)0) (e:int) =
    (int_gt:int->int->bool) ((int_of_num:num->int)0)
    ((int_mul:int->int->int) (d:int) (e:int)) [1] by exec_tactic "let pth_lt_pos =\n  Miz3_import_facts.get\n    \"@binding:Examples/cooper.ml:826:19:__miz3_local_33767:0\" in\nREWRITE_TAC\n  [INT_ARITH (parse_term \"&0 > d * e <=> &0 < --d * e\");\n  INT_ARITH (parse_term \"d < &0 <=> &0 < --d\");\n  pth_lt_pos]";
|miz}))
  and pth_gt_neg = Miz3_inline.prove
   (`d < &0 ==> (&0 > e <=> &0 < d * e)`,
    ("@binding:Examples/cooper.ml:840:19:__miz3_local_34442:0", {miz|parameter d e be int;
(int_lt:int->int->bool) (d:int) ((int_of_num:num->int)0)
==> (int_gt:int->int->bool) ((int_of_num:num->int)0) (e:int) =
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_mul:int->int->int) (d:int) (e:int)) [1] by exec_tactic "let pth_gt_pos =\n  Miz3_import_facts.get\n    \"@binding:Examples/cooper.ml:830:19:__miz3_local_33976:0\" in\nREWRITE_TAC\n  [INT_ARITH (parse_term \"&0 < d * e <=> &0 > --d * e\");\n  INT_ARITH (parse_term \"d < &0 <=> &0 < --d\");\n  pth_gt_pos]";
|miz})) in
  let rec ADJUSTCOEFF_CONV vars l tm =
    if tm = true_tm || tm = false_tm then REFL tm
    else if is_exists tm || is_forall tm then
      BINDER_CONV (ADJUSTCOEFF_CONV vars l) tm
    else if is_neg tm then
      RAND_CONV (ADJUSTCOEFF_CONV vars l) tm
    else if is_conj tm || is_disj tm || is_imp tm || is_iff tm then
      BINOP_CONV (ADJUSTCOEFF_CONV vars l) tm
    else
      let lop,t = dest_comb tm in
      let op,z = dest_comb lop in
      let c = coefficient (hd vars) t in
      if c =/ num 0 then REFL tm else
      let th1 =
        if c =/ l then REFL tm else
        let m = l // c in
        let th0 = if op = op_eq then pth_eq
                  else if op = op_divides then pth_divides
                  else if op = op_lt then
                    if m >/ num 0 then pth_lt_pos else pth_lt_neg
                  else if op = op_gt then
                    if m >/ num 0 then pth_gt_pos else pth_gt_neg
                  else failwith "ADJUSTCOEFF_CONV: unknown predicate" in
        let th1 = INST [mk_int_const m,d_tm; z,c_tm; t,e_tm] th0 in
        let tm1 = lhand(concl th1) in
        let th2 = if is_neg tm1 then EQF_ELIM(INT_EQ_CONV(rand tm1))
                  else EQT_ELIM(INT_LT_CONV tm1) in
        let th3 = MP th1 th2 in
        if op = op_divides then
          let th3 = MP th1 th2 in
          let tm2 = rand(concl th3) in
          let l,r = dest_comb tm2 in
          let th4 = AP_TERM (rator l) (INT_MUL_CONV (rand l)) in
          let th5 = AP_THM th4 r in
          let tm3 = rator(rand(concl th5)) in
          let th6 = TRANS th5 (AP_TERM tm3 (LINEAR_CMUL vars m t)) in
          TRANS th3 th6
        else
          let tm2 = rator(rand(concl th3)) in
          TRANS th3 (AP_TERM tm2 (LINEAR_CMUL vars m t)) in
      if l =/ num 1 then
        CONV_RULE(funpow 2 RAND_CONV (MULTIPLY_1_CONV vars)) th1
      else th1 in
  ADJUSTCOEFF_CONV;;

(* ------------------------------------------------------------------------- *)
(* Now normalize all the x terms to have same coefficient and eliminate it.  *)
(* ------------------------------------------------------------------------- *)

let NORMALIZE_COEFF_CONV =
  let c_tm = `c:int`
  and pth = Miz3_inline.prove
   (`(?x. P(c * x)) <=> (?x. c divides x /\ P x)`,
    ("@binding:Examples/cooper.ml:895:12:__miz3_local_36798:0", {miz|parameter c be int;
parameter P be int->bool;
(?(x:int). (P:int->bool) ((int_mul:int->int->int) (c:int) (x:int))) =
(?(x:int).
     (int_divides:int->int->bool) (c:int) (x:int) /\
     (P:int->bool) (x:int)) [1] by REWRITE_TAC [GSYM EXISTS_MULTIPLE_THM];
|miz})) in
  let NORMALIZE_COEFF_CONV vars tm =
    let x,bod = dest_exists tm in
    let l = formlcm x tm in
    let th1 = ADJUSTCOEFF_CONV (x::vars) l tm in
    let th2 = if l =/ num 1 then EXISTS_MULTIPLE_THM_1
              else INST [mk_int_const l,c_tm] pth in
    TRANS th1 (REWR_CONV th2 (rand(concl th1))) in
  NORMALIZE_COEFF_CONV;;

(* ------------------------------------------------------------------------- *)
(* Convert to shadow syntax.                                                 *)
(* ------------------------------------------------------------------------- *)

let SHADOW_CONV =
  let pth_trivial = Miz3_inline.prove
   (`P = interp x (Nox P)`,
    ("@binding:Examples/cooper.ml:912:20:__miz3_local_37513:0", {miz|parameter x be int;
parameter P be bool;
(P:bool) =
(interp:int->cform->bool) (x:int) ((Nox:bool->cform) (P:bool)) [1] by REWRITE_TAC [interp];
|miz}))
  and pth_composite = Miz3_inline.prove
   (`(interp x p /\ interp x q <=> interp x (And p q)) /\
     (interp x p \/ interp x q <=> interp x (Or p q))`,
    ("@binding:Examples/cooper.ml:915:22:__miz3_local_37594:0", {miz|parameter x be int;
parameter p q be cform;
((interp:int->cform->bool) (x:int) (p:cform) /\
 (interp:int->cform->bool) (x:int) (q:cform)) =
(interp:int->cform->bool) (x:int)
((And:cform->cform->cform) (p:cform) (q:cform)) /\
((interp:int->cform->bool) (x:int) (p:cform) \/
 (interp:int->cform->bool) (x:int) (q:cform)) =
(interp:int->cform->bool) (x:int)
((Or:cform->cform->cform) (p:cform) (q:cform)) [1] by REWRITE_TAC [interp];
|miz}))
  and pth_literal_nontrivial = Miz3_inline.prove
   (`(&0 > x + e <=> interp x (Lt e)) /\
     (&0 < x + e <=> interp x (Gt e)) /\
     ((&0 = x + e) <=> interp x (Eq e)) /\
     (~(&0 = x + e) <=> interp x (Ne e)) /\
     (c divides (x + e) <=> interp x (Divides c e)) /\
     (~(c divides (x + e)) <=> interp x (Ndivides c e))`,
    ("@binding:Examples/cooper.ml:919:31:__miz3_local_37770:0", {miz|parameter x c e be int;
(int_gt:int->int->bool) ((int_of_num:num->int)0)
((int_add:int->int->int) (x:int) (e:int)) =
(interp:int->cform->bool) (x:int) ((Lt:int->cform) (e:int)) /\
(int_lt:int->int->bool) ((int_of_num:num->int)0)
((int_add:int->int->int) (x:int) (e:int)) =
(interp:int->cform->bool) (x:int) ((Gt:int->cform) (e:int)) /\
((int_of_num:num->int)0 = (int_add:int->int->int) (x:int) (e:int)) =
(interp:int->cform->bool) (x:int) ((Eq:int->cform) (e:int)) /\
~((int_of_num:num->int)0 = (int_add:int->int->int) (x:int) (e:int)) =
(interp:int->cform->bool) (x:int) ((Ne:int->cform) (e:int)) /\
(int_divides:int->int->bool) (c:int)
((int_add:int->int->int) (x:int) (e:int)) =
(interp:int->cform->bool) (x:int)
((Divides:int->int->cform) (c:int) (e:int)) /\
~(int_divides:int->int->bool) (c:int)
 ((int_add:int->int->int) (x:int) (e:int)) =
(interp:int->cform->bool) (x:int)
((Ndivides:int->int->cform) (c:int) (e:int)) [1]
proof
  (int_gt:int->int->bool) ((int_of_num:num->int)0)
  ((int_add:int->int->int) (x:int) (e:int)) =
  (int_lt:int->int->bool) ((int_add:int->int->int) (x:int) (e:int))
  ((int_of_num:num->int)0) /\
  (int_lt:int->int->bool) ((int_of_num:num->int)0)
  ((int_add:int->int->int) (x:int) (e:int)) =
  (int_gt:int->int->bool) ((int_add:int->int->int) (x:int) (e:int))
  ((int_of_num:num->int)0) /\
  ((int_of_num:num->int)0 = (int_add:int->int->int) (x:int) (e:int)) =
  (int_add:int->int->int) (x:int) (e:int) =
  (int_of_num:num->int)0 /\
  ~((int_of_num:num->int)0 = (int_add:int->int->int) (x:int) (e:int)) =
  ~((int_add:int->int->int) (x:int) (e:int) = (int_of_num:num->int)0) [2]
    by INT_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interp; INT_ADD_RID]),2;
|miz}))
  and  pth_literal_trivial = Miz3_inline.prove
   (`(&0 > x <=> interp x (Lt(&0))) /\
     (&0 < x <=> interp x (Gt(&0))) /\
     ((&0 = x) <=> interp x (Eq(&0))) /\
     (~(&0 = x) <=> interp x (Ne(&0))) /\
     (c divides x <=> interp x (Divides c (&0))) /\
     (~(c divides x) <=> interp x (Ndivides c (&0)))`,
    ("@binding:Examples/cooper.ml:927:29:__miz3_local_38144:0", {miz|parameter x c be int;
(int_gt:int->int->bool) ((int_of_num:num->int)0) (x:int) =
(interp:int->cform->bool) (x:int)
((Lt:int->cform) ((int_of_num:num->int)0)) /\
(int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) =
(interp:int->cform->bool) (x:int)
((Gt:int->cform) ((int_of_num:num->int)0)) /\
((int_of_num:num->int)0 = (x:int)) =
(interp:int->cform->bool) (x:int)
((Eq:int->cform) ((int_of_num:num->int)0)) /\
~((int_of_num:num->int)0 = (x:int)) =
(interp:int->cform->bool) (x:int)
((Ne:int->cform) ((int_of_num:num->int)0)) /\
(int_divides:int->int->bool) (c:int) (x:int) =
(interp:int->cform->bool) (x:int)
((Divides:int->int->cform) (c:int) ((int_of_num:num->int)0)) /\
~(int_divides:int->int->bool) (c:int) (x:int) =
(interp:int->cform->bool) (x:int)
((Ndivides:int->int->cform) (c:int) ((int_of_num:num->int)0)) [1]
proof
  (int_gt:int->int->bool) ((int_of_num:num->int)0) (x:int) =
  (int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0) /\
  (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) =
  (int_gt:int->int->bool) (x:int) ((int_of_num:num->int)0) /\
  ((int_of_num:num->int)0 = (x:int)) = (x:int) = (int_of_num:num->int)0 /\
  ~((int_of_num:num->int)0 = (x:int)) =
  ~((x:int) = (int_of_num:num->int)0) [2] by INT_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interp; INT_ADD_RID]),2;
|miz})) in
  let rewr_composite = GEN_REWRITE_CONV I [pth_composite]
  and rewr_literal = GEN_REWRITE_CONV I [pth_literal_nontrivial] ORELSEC
                     GEN_REWRITE_CONV I [pth_literal_trivial]
  and x_tm = `x:int` and p_tm = `P:bool` in
  let rec SHADOW_CONV x tm =
    if not (mem x (frees tm)) then
       INST [tm,p_tm; x,x_tm] pth_trivial
    else if is_conj tm || is_disj tm then
      let l,r = try dest_conj tm with Failure _ -> dest_disj tm in
      let thl = SHADOW_CONV x l and thr = SHADOW_CONV x r in
      let th1 = MK_COMB(AP_TERM (rator(rator tm)) thl,thr) in
      TRANS th1 (rewr_composite(rand(concl th1)))
    else rewr_literal tm in
  fun tm ->
    let x,bod = dest_exists tm in
    MK_EXISTS x (SHADOW_CONV x bod);;

(* ------------------------------------------------------------------------- *)
(* Get the LCM of the dividing things.                                       *)
(* ------------------------------------------------------------------------- *)

let dplcm =
  let divides_tm = `Divides`
  and ndivides_tm = `Ndivides`
  and and_tm = `And`
  and or_tm = `Or` in
  let rec dplcm tm =
    let hop,args = strip_comb tm in
    if hop = divides_tm || hop = ndivides_tm then dest_int_const (hd args)
    else if hop = and_tm || hop = or_tm
    then end_itlist lcm_num (map dplcm args)
    else num 1 in
  dplcm;;

(* ------------------------------------------------------------------------- *)
(* Conversion for true formulas "(--) &m divides (--) &n".                   *)
(* ------------------------------------------------------------------------- *)

let PROVE_DIVIDES_CONV_POS =
  let pth = Miz3_inline.prove
   (`(p * m = n) ==> &p divides &n`,
    ("@binding:Examples/cooper.ml:974:12:__miz3_local_40100:0", {miz|parameter m p n be num;
(p:num) * (m:num) = (n:num)
==> (int_divides:int->int->bool) ((int_of_num:num->int)(p:num))
    ((int_of_num:num->int)(n:num)) [1]
proof
  (int_of_num:num->int)((p:num) * (m:num)) =
  (int_mul:int->int->int) ((int_of_num:num->int)(p:num))
  ((int_of_num:num->int)(m:num)) [2] by REWRITE_TAC [INT_OF_NUM_MUL];
  ?(x:int).
      (int_of_num:num->int)((p:num) * (m:num)) =
      (int_mul:int->int->int) ((int_of_num:num->int)(p:num)) (x:int) [3]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "&m")),2;
  (int_divides:int->int->bool) ((int_of_num:num->int)(p:num))
  ((int_of_num:num->int)((p:num) * (m:num))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),4;
|miz}))
  and m_tm = `m:num` and n_tm = `n:num` and p_tm = `p:num` in
  fun tm ->
    let n = rand(rand tm)
    and p = rand(lhand tm) in
    let m = mk_numeral(dest_numeral n // dest_numeral p) in
    let th1 = INST [m,m_tm; n,n_tm; p,p_tm] pth in
    EQT_INTRO(MP th1 (NUM_MULT_CONV (lhand(lhand(concl th1)))));;

let PROVE_DIVIDES_CONV =
  GEN_REWRITE_CONV REPEATC [DIVIDES_LNEG; DIVIDES_RNEG] THENC
  PROVE_DIVIDES_CONV_POS;;

(* ------------------------------------------------------------------------- *)
(* General version that works for positive and negative.                     *)
(* ------------------------------------------------------------------------- *)

let INT_DIVIDES_NUM = Miz3_inline.prove
 (`&p divides &n <=> ?m. (n = p * m)`,
  ("@binding:Examples/cooper.ml:995:4:INT_DIVIDES_NUM:0", {miz|parameter n p be num;
(int_divides:int->int->bool) ((int_of_num:num->int)(p:num))
((int_of_num:num->int)(n:num)) =
(?(m:num). (n:num) = (p:num) * (m:num)) [1]
proof
  !(x:int).
      (int_of_num:num->int)(n:num) =
      (int_mul:int->int->int) ((int_of_num:num->int)(p:num)) (x:int)
      ==> (?(m:num). (n:num) = (p:num) * (m:num)) [2]
  proof
    let x be int;
    !(q:num).
        (int_of_num:num->int)(n:num) =
        (int_mul:int->int->int) ((int_of_num:num->int)(p:num))
        ((int_of_num:num->int)(q:num))
        ==> (?(m:num). (n:num) = (p:num) * (m:num)) [3]
    proof
      let q be num;
      (n:num) = (p:num) * (q:num)
      ==> (?(m:num). (n:num) = (p:num) * (m:num)) [4] by MESON_TAC [];
      (int_of_num:num->int)(n:num) =
      (int_mul:int->int->int) ((int_of_num:num->int)(p:num))
      ((int_of_num:num->int)(q:num))
      ==> (?(m:num). (n:num) = (p:num) * (m:num)) [5]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_OF_NUM_MUL; INT_OF_NUM_EQ]),4;
      (int_abs:int->int) ((int_of_num:num->int)(n:num)) =
      (int_abs:int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)(p:num))
      ((int_of_num:num->int)(q:num)))
      ==> (?(m:num). (n:num) = (p:num) * (m:num)) [6]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ABS_MUL; INT_ABS_NUM; INT_ABS_NEG]),5;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "abs:int->int")))),6;
    !(q:num).
        (int_of_num:num->int)(n:num) =
        (int_mul:int->int->int) ((int_of_num:num->int)(p:num))
        ((int_neg:int->int) ((int_of_num:num->int)(q:num)))
        ==> (?(m:num). (n:num) = (p:num) * (m:num)) [7]
    proof
      let q be num;
      (n:num) = (p:num) * (q:num)
      ==> (?(m:num). (n:num) = (p:num) * (m:num)) [8] by MESON_TAC [];
      (int_of_num:num->int)(n:num) =
      (int_mul:int->int->int) ((int_of_num:num->int)(p:num))
      ((int_of_num:num->int)(q:num))
      ==> (?(m:num). (n:num) = (p:num) * (m:num)) [9]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_OF_NUM_MUL; INT_OF_NUM_EQ]),8;
      (int_abs:int->int) ((int_of_num:num->int)(n:num)) =
      (int_abs:int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)(p:num))
      ((int_neg:int->int) ((int_of_num:num->int)(q:num))))
      ==> (?(m:num). (n:num) = (p:num) * (m:num)) [10]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ABS_MUL; INT_ABS_NUM; INT_ABS_NEG]),9;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "abs:int->int")))),10;
  qed by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_THEN (X_CHOOSE_THEN (parse_term "q:num") SUBST1_TAC)
  (SPEC (parse_term "x:int") INT_IMAGE)),3,7;
  (?(x:int).
       (int_of_num:num->int)(n:num) =
       (int_mul:int->int->int) ((int_of_num:num->int)(p:num)) (x:int))
  ==> (?(m:num). (n:num) = (p:num) * (m:num)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "x:int") MP_TAC)),2;
  (?(m:num). (n:num) = (p:num) * (m:num))
  ==> (?(x:int).
           (int_of_num:num->int)(n:num) =
           (int_mul:int->int->int) ((int_of_num:num->int)(p:num))
           (x:int)) [12] by MESON_TAC [INT_OF_NUM_MUL];
  (?(x:int).
       (int_of_num:num->int)(n:num) =
       (int_mul:int->int->int) ((int_of_num:num->int)(p:num)) (x:int)) =
  (?(m:num). (n:num) = (p:num) * (m:num)) [13]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),11,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides]),13;
|miz}));;

let INT_DIVIDES_POS_CONV =
  let pth = Miz3_inline.prove
   (`(&p divides &n) <=> (p = 0) /\ (n = 0) \/ ~(p = 0) /\ (n MOD p = 0)`,
    ("@binding:Examples/cooper.ml:1007:12:__miz3_local_41428:0", {miz|parameter n p be num;
(int_divides:int->int->bool) ((int_of_num:num->int)(p:num))
((int_of_num:num->int)(n:num)) =
((p:num) = 0 /\ (n:num) = 0 \/
 ~((p:num) = 0) /\ (n:num) MOD (p:num) = 0) [1]
proof
  (p:num) = 0
  ==> (?(m:num). (n:num) = (p:num) * (m:num)) =
      ((p:num) = 0 /\ (n:num) = 0 \/
       ~((p:num) = 0) /\ (n:num) MOD (p:num) = 0) [2]
  proof
    assume (p:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES]),3;
  ~((p:num) = 0)
  ==> (?(m:num). (n:num) = (p:num) * (m:num)) =
      ((p:num) = 0 /\ (n:num) = 0 \/
       ~((p:num) = 0) /\ (n:num) MOD (p:num) = 0) [4]
  proof
    assume ~((p:num) = 0) [5];
    (?(m:num). (n:num) = (p:num) * (m:num)) ==> (n:num) MOD (p:num) = 0 [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [MOD_MULT]),5;
    (n:num) MOD (p:num) = 0 ==> (?(m:num). (n:num) = (p:num) * (m:num)) [7]
    proof
      assume (n:num) MOD (p:num) = 0 [8];
      (n:num) = (n:num) DIV (p:num) * (p:num) /\ 0 < (p:num)
      ==> (?(m:num). (n:num) = (p:num) * (m:num)) [9]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [MULT_SYM]),5,8;
      (n:num) = (n:num) DIV (p:num) * (p:num) + (n:num) MOD (p:num) /\
      (n:num) MOD (p:num) < (p:num)
      ==> (?(m:num). (n:num) = (p:num) * (m:num)) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ADD_CLAUSES]),5,8,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "n:num"))) (MATCH_MP DIVISION))),5,8,10;
    (?(m:num). (n:num) = (p:num) * (m:num)) = (n:num) MOD (p:num) = 0 [11]
      by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),5,6,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES]),5,11;
  (?(m:num). (n:num) = (p:num) * (m:num)) =
  ((p:num) = 0 /\ (n:num) = 0 \/
   ~((p:num) = 0) /\ (n:num) MOD (p:num) = 0) [12]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_DIVIDES_NUM]),12;
|miz})) in
  GEN_REWRITE_CONV I [pth] THENC NUM_REDUCE_CONV;;

let INT_DIVIDES_CONV =
  GEN_REWRITE_CONV REPEATC [DIVIDES_LNEG; DIVIDES_RNEG] THENC
  INT_DIVIDES_POS_CONV;;

(* ------------------------------------------------------------------------- *)
(* Conversion for "alldivide d p" (which should be true!)                    *)
(* ------------------------------------------------------------------------- *)

let ALLDIVIDE_CONV =
  let pth_atom = Miz3_inline.prove
   (`(alldivide d (Lt e) <=> T) /\
     (alldivide d (Gt e) <=> T) /\
     (alldivide d (Eq e) <=> T) /\
     (alldivide d (Ne e) <=> T) /\
     (alldivide d (Nox P) <=> T)`,
    ("@binding:Examples/cooper.ml:1026:17:__miz3_local_42251:0", {miz|parameter e d be int;
parameter P be bool;
(alldivide:int->cform->bool) (d:int) ((Lt:int->cform) (e:int)) =
(T:bool) /\
(alldivide:int->cform->bool) (d:int) ((Gt:int->cform) (e:int)) =
(T:bool) /\
(alldivide:int->cform->bool) (d:int) ((Eq:int->cform) (e:int)) =
(T:bool) /\
(alldivide:int->cform->bool) (d:int) ((Ne:int->cform) (e:int)) =
(T:bool) /\
(alldivide:int->cform->bool) (d:int) ((Nox:bool->cform) (P:bool)) =
(T:bool) [1] by REWRITE_TAC [alldivide];
|miz}))
  and pth_div = Miz3_inline.prove
    (`(alldivide d (Divides c e) <=> c divides d) /\
      (alldivide d (Ndivides c e) <=> c divides d)`,
     ("@binding:Examples/cooper.ml:1033:16:__miz3_local_42476:0", {miz|parameter e c d be int;
(alldivide:int->cform->bool) (d:int)
((Divides:int->int->cform) (c:int) (e:int)) =
(int_divides:int->int->bool) (c:int) (d:int) /\
(alldivide:int->cform->bool) (d:int)
((Ndivides:int->int->cform) (c:int) (e:int)) =
(int_divides:int->int->bool) (c:int) (d:int) [1] by REWRITE_TAC [alldivide];
|miz}))
  and pth_comp = Miz3_inline.prove
   (`(alldivide d (And p q) <=> alldivide d p /\ alldivide d q) /\
     (alldivide d (Or p q) <=> alldivide d p /\ alldivide d q)`,
    ("@binding:Examples/cooper.ml:1037:17:__miz3_local_42634:0", {miz|parameter p q be cform;
parameter d be int;
(alldivide:int->cform->bool) (d:int)
((And:cform->cform->cform) (p:cform) (q:cform)) =
((alldivide:int->cform->bool) (d:int) (p:cform) /\
 (alldivide:int->cform->bool) (d:int) (q:cform)) /\
(alldivide:int->cform->bool) (d:int)
((Or:cform->cform->cform) (p:cform) (q:cform)) =
((alldivide:int->cform->bool) (d:int) (p:cform) /\
 (alldivide:int->cform->bool) (d:int) (q:cform)) [1] by REWRITE_TAC [alldivide];
|miz}))
  and pth_taut = TAUT `(T /\ T <=> T)` in
  let basnet =
    itlist (fun th -> enter [] (lhand(concl th),REWR_CONV th))
           (CONJUNCTS pth_atom)
           (itlist (fun th -> enter [] (lhand(concl th),
                                        REWR_CONV th THENC PROVE_DIVIDES_CONV))
                   (CONJUNCTS pth_div) empty_net)
  and comp_rewr = GEN_REWRITE_CONV I [pth_comp] in
  let rec alldivide_conv tm =
    try tryfind (fun f -> f tm) (lookup tm basnet) with Failure _ ->
    let th = (comp_rewr THENC BINOP_CONV alldivide_conv) tm in
    TRANS th pth_taut in
  alldivide_conv;;

(* ------------------------------------------------------------------------- *)
(* Conversion for "?b. b IN bset p /\ P b";;                                 *)
(* ------------------------------------------------------------------------- *)

let EXISTS_IN_BSET_CONV =
  let pth_false = Miz3_inline.prove
   (`((?b. b IN bset (Lt e) /\ P b) <=> F) /\
     ((?b. b IN bset (Divides c e) /\ P b) <=> F) /\
     ((?b. b IN bset (Ndivides c e) /\ P b) <=> F) /\
     ((?b. b IN bset(Nox Q) /\ P b) <=> F)`,
    ("@binding:Examples/cooper.ml:1060:18:__miz3_local_43682:0", {miz|parameter c e be int;
parameter Q be bool;
parameter P be int->bool;
(?(b:int).
     (b:int) IN (bset:cform->int->bool) ((Lt:int->cform) (e:int)) /\
     (P:int->bool) (b:int)) =
(F:bool) /\
(?(b:int).
     (b:int) IN
     (bset:cform->int->bool)
     ((Divides:int->int->cform) (c:int) (e:int)) /\
     (P:int->bool) (b:int)) =
(F:bool) /\
(?(b:int).
     (b:int) IN
     (bset:cform->int->bool)
     ((Ndivides:int->int->cform) (c:int) (e:int)) /\
     (P:int->bool) (b:int)) =
(F:bool) /\
(?(b:int).
     (b:int) IN (bset:cform->int->bool) ((Nox:bool->cform) (Q:bool)) /\
     (P:int->bool) (b:int)) =
(F:bool) [1] by REWRITE_TAC [bset; NOT_IN_EMPTY];
|miz}))
  and pth_neg = Miz3_inline.prove
   (`((?b. b IN bset (Gt e) /\ P b) <=> P(--e)) /\
     ((?b. b IN bset (Ne e) /\ P b) <=> P(--e))`,
    ("@binding:Examples/cooper.ml:1066:16:__miz3_local_43939:0", {miz|parameter P be int->bool;
parameter e be int;
(?(b:int).
     (b:int) IN (bset:cform->int->bool) ((Gt:int->cform) (e:int)) /\
     (P:int->bool) (b:int)) =
(P:int->bool) ((int_neg:int->int) (e:int)) /\
(?(b:int).
     (b:int) IN (bset:cform->int->bool) ((Ne:int->cform) (e:int)) /\
     (P:int->bool) (b:int)) =
(P:int->bool) ((int_neg:int->int) (e:int)) [1] by REWRITE_TAC [bset; IN_SING; INT_MUL_LID; UNWIND_THM2];
|miz}))
  and pth_add = Miz3_inline.prove
   (`(?b. b IN bset (Eq e) /\ P b) <=> P(--(e + &1))`,
    ("@binding:Examples/cooper.ml:1070:16:__miz3_local_44120:0", {miz|parameter P be int->bool;
parameter e be int;
(?(b:int).
     (b:int) IN (bset:cform->int->bool) ((Eq:int->cform) (e:int)) /\
     (P:int->bool) (b:int)) =
(P:int->bool)
((int_neg:int->int)
((int_add:int->int->int) (e:int) ((int_of_num:num->int)1))) [1] by REWRITE_TAC [bset; IN_SING; INT_MUL_LID; UNWIND_THM2];
|miz}))
  and pth_comp = Miz3_inline.prove
   (`((?b. b IN bset (And p q) /\ P b) <=>
              (?b. b IN bset p /\ P b) \/
              (?b. b IN bset q /\ P b)) /\
     ((?b. b IN bset (Or p q) /\ P b) <=>
              (?b. b IN bset p /\ P b) \/
                   (?b. b IN bset q /\ P b))`,
    ("@binding:Examples/cooper.ml:1073:17:__miz3_local_44256:0", {miz|parameter p q be cform;
parameter P be int->bool;
(?(b:int).
     (b:int) IN
     (bset:cform->int->bool)
     ((And:cform->cform->cform) (p:cform) (q:cform)) /\
     (P:int->bool) (b:int)) =
((?(b:int).
      (b:int) IN (bset:cform->int->bool) (p:cform) /\
      (P:int->bool) (b:int)) \/
 (?(b:int).
      (b:int) IN (bset:cform->int->bool) (q:cform) /\
      (P:int->bool) (b:int))) /\
(?(b:int).
     (b:int) IN
     (bset:cform->int->bool)
     ((Or:cform->cform->cform) (p:cform) (q:cform)) /\
     (P:int->bool) (b:int)) =
((?(b:int).
      (b:int) IN (bset:cform->int->bool) (p:cform) /\
      (P:int->bool) (b:int)) \/
 (?(b:int).
      (b:int) IN (bset:cform->int->bool) (q:cform) /\
      (P:int->bool) (b:int))) [1]
proof
  (?(b:int).
       ((b:int) IN (bset:cform->int->bool) (p:cform) \/
        (b:int) IN (bset:cform->int->bool) (q:cform)) /\
       (P:int->bool) (b:int)) =
  ((?(b:int).
        (b:int) IN (bset:cform->int->bool) (p:cform) /\
        (P:int->bool) (b:int)) \/
   (?(b:int).
        (b:int) IN (bset:cform->int->bool) (q:cform) /\
        (P:int->bool) (b:int))) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [bset; IN_UNION]),2;
|miz}))
  and taut = TAUT `(F \/ P <=> P) /\ (P \/ F <=> P)` in
  let conv_neg vars =
    LAND_CONV(LAND_CONV(POLYNOMIAL_NEG_CONV vars))
  and conv_add vars =
    LAND_CONV(LAND_CONV(RAND_CONV(POLYNOMIAL_ADD_CONV vars) THENC
                        POLYNOMIAL_NEG_CONV vars))
  and conv_comp = GEN_REWRITE_CONV I [pth_comp] in
  let net1 =
    itlist (fun th -> enter [] (lhand(concl th),K (REWR_CONV th)))
           (CONJUNCTS pth_false) empty_net in
  let net2 =
    itlist (fun th -> enter [] (lhand(concl th),
        let cnv = K (REWR_CONV th) in fun v -> cnv v THENC conv_neg v))
           (CONJUNCTS pth_neg) net1 in
  let basnet =
    enter [] (lhand(concl pth_add),
        let cnv = K (REWR_CONV pth_add) in fun v -> cnv v THENC conv_add v)
            net2 in
  let rec baseconv vars tm =
    try tryfind (fun f -> f vars tm) (lookup tm basnet) with Failure _ ->
    (conv_comp THENC BINOP_CONV (baseconv vars)) tm in
  let finconv =
    GEN_REWRITE_CONV DEPTH_CONV [taut] THENC
    PURE_REWRITE_CONV [DISJ_ACI] in
  fun vars tm -> (baseconv vars THENC finconv) tm;;

(* ------------------------------------------------------------------------- *)
(* Naive conversion for "minusinf p".                                        *)
(* ------------------------------------------------------------------------- *)

let MINUSINF_CONV = GEN_REWRITE_CONV TOP_SWEEP_CONV [minusinf];;

(* ------------------------------------------------------------------------- *)
(* Conversion for "interp s p" where s is a canonical linear form.           *)
(* ------------------------------------------------------------------------- *)

let INTERP_CONV =
  let pth_trivial = Miz3_inline.prove
   (`interp x (Nox P) <=> P`,
    ("@binding:Examples/cooper.ml:1118:20:__miz3_local_46230:0", {miz|parameter x be int;
parameter P be bool;
(interp:int->cform->bool) (x:int) ((Nox:bool->cform) (P:bool)) =
(P:bool) [1] by REWRITE_TAC [interp];
|miz}))
  and pth_comp = Miz3_inline.prove
   (`(interp x (And p q) <=> interp x p /\ interp x q) /\
     (interp x (Or p q) <=> interp x p \/ interp x q)`,
    ("@binding:Examples/cooper.ml:1121:17:__miz3_local_46308:0", {miz|parameter p q be cform;
parameter x be int;
(interp:int->cform->bool) (x:int)
((And:cform->cform->cform) (p:cform) (q:cform)) =
((interp:int->cform->bool) (x:int) (p:cform) /\
 (interp:int->cform->bool) (x:int) (q:cform)) /\
(interp:int->cform->bool) (x:int)
((Or:cform->cform->cform) (p:cform) (q:cform)) =
((interp:int->cform->bool) (x:int) (p:cform) \/
 (interp:int->cform->bool) (x:int) (q:cform)) [1] by REWRITE_TAC [interp];
|miz}))
  and pth_pos,pth_neg = (CONJ_PAIR o prove)
   (`((interp x (Lt e)         <=> &0 > x + e) /\
      (interp x (Gt e)         <=> &0 < x + e) /\
      (interp x (Eq e)         <=> (&0 = x + e)) /\
      (interp x (Divides c e)  <=> c divides (x + e))) /\
     ((interp x (Ne e)         <=> ~(&0 = x + e)) /\
      (interp x (Ndivides c e) <=> ~(c divides (x + e))))`,
    REWRITE_TAC[interp] THEN INT_ARITH_TAC) in
  let conv_pos vars = RAND_CONV(POLYNOMIAL_ADD_CONV vars)
  and conv_neg vars = RAND_CONV(RAND_CONV(POLYNOMIAL_ADD_CONV vars))
  and conv_comp = GEN_REWRITE_CONV I [pth_comp] in
  let net1 =
    itlist (fun th -> enter [] (lhand(concl th),K (REWR_CONV th)))
           (CONJUNCTS pth_trivial) empty_net in
  let net2 =
    itlist (fun th -> enter [] (lhand(concl th),
        let cnv = K (REWR_CONV th) in fun v -> cnv v THENC conv_pos v))
           (CONJUNCTS pth_pos) net1 in
  let basnet =
    itlist (fun th -> enter [] (lhand(concl th),
        let cnv = K (REWR_CONV th) in fun v -> cnv v THENC conv_neg v))
           (CONJUNCTS pth_neg) net2 in
  let rec baseconv vars tm =
    try tryfind (fun f -> f vars tm) (lookup tm basnet) with Failure _ ->
    (conv_comp THENC BINOP_CONV (baseconv vars)) tm in
  baseconv;;

(* ------------------------------------------------------------------------- *)
(* Expand `?j. &1 <= j /\ j <= &[n] /\ P[j]` cases.                          *)
(* ------------------------------------------------------------------------- *)

let EXPAND_INT_CASES_CONV =
  let pth_base = Miz3_inline.prove
   (`(?j. n <= j /\ j <= n /\ P(j)) <=> P(n)`,
    ("@binding:Examples/cooper.ml:1157:17:__miz3_local_47979:0", {miz|parameter P be int->bool;
parameter n be int;
(?(j:int).
     (int_le:int->int->bool) (n:int) (j:int) /\
     (int_le:int->int->bool) (j:int) (n:int) /\
     (P:int->bool) (j:int)) =
(P:int->bool) (n:int) [1] by MESON_TAC [INT_LE_ANTISYM];
|miz}))
  and pth_step = Miz3_inline.prove
   (`(?j. &1 <= j /\ j <= &(SUC n) /\ P(j)) <=>
     (?j. &1 <= j /\ j <= &n /\ P(j)) \/ P(&(SUC n))`,
    ("@binding:Examples/cooper.ml:1160:17:__miz3_local_48080:0", {miz|parameter P be int->bool;
parameter n be num;
(?(j:int).
     (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
     (int_le:int->int->bool) (j:int)
     ((int_of_num:num->int)((SUC:num->num) (n:num))) /\
     (P:int->bool) (j:int)) =
((?(j:int).
      (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
      (int_le:int->int->bool) (j:int) ((int_of_num:num->int)(n:num)) /\
      (P:int->bool) (j:int)) \/
 (P:int->bool) ((int_of_num:num->int)((SUC:num->num) (n:num)))) [1]
proof
  (?(j:int).
       (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
       ((j:int) =
        (int_add:int->int->int) ((int_of_num:num->int)(n:num))
        ((int_of_num:num->int)1) \/
        (int_le:int->int->bool) (j:int) ((int_of_num:num->int)(n:num))) /\
       (P:int->bool) (j:int)) =
  ((?(j:int).
        (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
        (int_le:int->int->bool) (j:int) ((int_of_num:num->int)(n:num)) /\
        (P:int->bool) (j:int)) \/
   (P:int->bool)
   ((int_add:int->int->int) ((int_of_num:num->int)(n:num))
   ((int_of_num:num->int)1))) [2]
    by MESON_TAC
  [INT_ARITH (parse_term "&0 <= x ==> &1 <= x + &1"); INT_POS; INT_LE_REFL];
  (?(j:int).
       (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
       ((j:int) =
        (int_add:int->int->int) ((int_of_num:num->int)(n:num))
        ((int_of_num:num->int)1) \/
        (int_lt:int->int->bool) (j:int)
        ((int_add:int->int->int) ((int_of_num:num->int)(n:num))
        ((int_of_num:num->int)1))) /\
       (P:int->bool) (j:int)) =
  ((?(j:int).
        (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
        (int_le:int->int->bool) (j:int) ((int_of_num:num->int)(n:num)) /\
        (P:int->bool) (j:int)) \/
   (P:int->bool)
   ((int_add:int->int->int) ((int_of_num:num->int)(n:num))
   ((int_of_num:num->int)1))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_LT_DISCRETE; INT_LE_RADD]),2;
  (?(j:int).
       (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
       (int_le:int->int->bool) (j:int)
       ((int_add:int->int->int) ((int_of_num:num->int)(n:num))
       ((int_of_num:num->int)1)) /\
       (P:int->bool) (j:int)) =
  ((?(j:int).
        (int_le:int->int->bool) ((int_of_num:num->int)1) (j:int) /\
        (int_le:int->int->bool) (j:int) ((int_of_num:num->int)(n:num)) /\
        (P:int->bool) (j:int)) \/
   (P:int->bool)
   ((int_add:int->int->int) ((int_of_num:num->int)(n:num))
   ((int_of_num:num->int)1))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [INT_ARITH (parse_term "x <= y + &1 <=> (x = y + &1) \\/ x < y + &1")]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_OF_NUM_SUC]),4;
|miz})) in
  let base_conv = REWR_CONV pth_base
  and step_conv =
   BINDER_CONV(RAND_CONV(LAND_CONV(funpow 2 RAND_CONV num_CONV))) THENC
   REWR_CONV pth_step THENC
   RAND_CONV(ONCE_DEPTH_CONV NUM_SUC_CONV) in
  let rec conv tm =
    try base_conv tm with Failure _ ->
    (step_conv THENC LAND_CONV conv) tm in
  conv;;

(* ------------------------------------------------------------------------- *)
(* Canonicalize "t + c" in all "interp (t + c) P"s assuming t is canonical.  *)
(* ------------------------------------------------------------------------- *)

let CANON_INTERP_ADD =
  let pat = `interp (t + c) P` in
  fun vars ->
    let net = net_of_conv pat (LAND_CONV(POLYNOMIAL_ADD_CONV vars))
              empty_net in
    ONCE_DEPTH_CONV(REWRITES_CONV net);;

(* ------------------------------------------------------------------------- *)
(* Conversion to evaluate constant expressions.                              *)
(* ------------------------------------------------------------------------- *)

let EVAL_CONSTANT_CONV =
  let net =
      itlist (uncurry net_of_conv)
       ([`x < y`,INT_LT_CONV;
         `x > y`,INT_GT_CONV;
         `x:int = y`,INT_EQ_CONV;
         `x divides y`,INT_DIVIDES_CONV] @
        map (fun t -> t,REWR_CONV(REWRITE_CONV[] t))
            [`~F`; `~T`; `a /\ T`; `T /\ a`; `a /\ F`; `F /\ a`;
             `a \/ T`; `T \/ a`; `a \/ F`; `F \/ a`])
      empty_net in
    DEPTH_CONV(REWRITES_CONV net);;

(* ------------------------------------------------------------------------- *)
(* Basic quantifier elimination conversion.                                  *)
(* ------------------------------------------------------------------------- *)

let BASIC_COOPER_CONV =
  let p_tm = `p:cform`
  and d_tm = `d:int` in
  let pth_B = SPECL [p_tm; d_tm] MAINTHM_B in
  fun vars tm ->
    let x,bod = dest_exists tm in
    let th1 = (NORMALIZE_COEFF_CONV vars THENC SHADOW_CONV) tm in
    let p = rand(snd(dest_exists(rand(concl th1)))) in
    let th2 = INST [p,p_tm; mk_int_const(dplcm p),d_tm] pth_B in
    let tm2a,tm2b = dest_conj(lhand(concl th2)) in
    let th3 =
      CONJ (EQT_ELIM(ALLDIVIDE_CONV tm2a)) (EQT_ELIM(INT_LT_CONV tm2b)) in
    let th4 = TRANS th1 (MP th2 th3) in
    let th5 = CONV_RULE(RAND_CONV(BINDER_CONV(funpow 2 RAND_CONV(LAND_CONV
                        MINUSINF_CONV)))) th4 in
    let th6 = CONV_RULE(RAND_CONV(BINDER_CONV(funpow 3 RAND_CONV
                        (EXISTS_IN_BSET_CONV vars)))) th5 in
    let th7 = CONV_RULE(RAND_CONV EXPAND_INT_CASES_CONV) th6 in
    let th8 = CONV_RULE(RAND_CONV(CANON_INTERP_ADD vars)) th7 in
    let th9 = CONV_RULE(RAND_CONV(ONCE_DEPTH_CONV(INTERP_CONV vars))) th8 in
    CONV_RULE(RAND_CONV EVAL_CONSTANT_CONV) th9;;

(* ------------------------------------------------------------------------- *)
(* NNF transformation that also eliminates negated inequalities.             *)
(* ------------------------------------------------------------------------- *)

let NNF_POSINEQ_CONV =
  let pth = Miz3_inline.prove
   (`(~(&0 < x) <=> &0 < &1 - x) /\
     (~(&0 > x) <=> &0 < &1 + x)`,
    ("@binding:Examples/cooper.ml:1236:12:__miz3_local_51435:0", {miz|parameter x be int;
~(int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) =
(int_lt:int->int->bool) ((int_of_num:num->int)0)
((int_sub:int->int->int) ((int_of_num:num->int)1) (x:int)) /\
~(int_gt:int->int->bool) ((int_of_num:num->int)0) (x:int) =
(int_lt:int->int->bool) ((int_of_num:num->int)0)
((int_add:int->int->int) ((int_of_num:num->int)1) (x:int)) [1]
proof
  (int_le:int->int->bool) (x:int) ((int_of_num:num->int)0) =
  (int_le:int->int->bool)
  ((int_add:int->int->int) ((int_of_num:num->int)0)
  ((int_of_num:num->int)1))
  ((int_sub:int->int->int) ((int_of_num:num->int)1) (x:int)) /\
  (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) =
  (int_le:int->int->bool)
  ((int_add:int->int->int) ((int_of_num:num->int)0)
  ((int_of_num:num->int)1))
  ((int_add:int->int->int) ((int_of_num:num->int)1) (x:int)) [2]
    by INT_ARITH_TAC;
  (int_le:int->int->bool) (x:int) ((int_of_num:num->int)0) =
  (int_lt:int->int->bool) ((int_of_num:num->int)0)
  ((int_sub:int->int->int) ((int_of_num:num->int)1) (x:int)) /\
  (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) =
  (int_lt:int->int->bool) ((int_of_num:num->int)0)
  ((int_add:int->int->int) ((int_of_num:num->int)1) (x:int)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_LT_DISCRETE; INT_GT_DISCRETE]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_NOT_LT; INT_GT]),3;
|miz})) in
  let conv1 vars = REWR_CONV(CONJUNCT1 pth) THENC
                   RAND_CONV (POLYNOMIAL_SUB_CONV vars)
  and conv2 vars = REWR_CONV(CONJUNCT2 pth) THENC
                   RAND_CONV (POLYNOMIAL_ADD_CONV vars)
  and pat1 = `~(&0 < x)` and pat2 = `~(&0 > x)`
  and net = itlist (fun t -> net_of_conv (lhand t) (REWR_CONV(TAUT t)))
                   [`~(~ p) <=> p`; `~(p /\ q) <=> ~p \/ ~q`;
                    `~(p \/ q) <=> ~p /\ ~q`] empty_net in
  fun vars ->
   let net' = net_of_conv pat1 (conv1 vars)
               (net_of_conv pat2 (conv2 vars) net) in
   TOP_SWEEP_CONV(REWRITES_CONV net');;

(* ------------------------------------------------------------------------- *)
(* Overall function.                                                         *)
(* ------------------------------------------------------------------------- *)

let COOPER_CONV =
  let FORALL_ELIM_CONV = GEN_REWRITE_CONV I
   [Miz3_inline.prove(`(!x. P x) <=> ~(?x. ~(P x))`,("@binding:Examples/cooper.ml:1261:4:__miz3_local_52543:0", {miz|parameter P be ?147823->bool;
(forall x. P x) <=> ~(exists x. ~P x) by MESON_TAC [];
|miz}))]
  and not_tm = `(~)` in
  let rec conv vars tm =
    if is_conj tm || is_disj tm then
      let lop,r = dest_comb tm in
      let op,l = dest_comb lop in
      MK_COMB(AP_TERM op (conv vars l),conv vars r)
    else if is_neg tm then
      let l,r = dest_comb tm in
      AP_TERM l (conv vars r)
    else if is_exists tm then
      let x,bod = dest_exists tm in
      let th1 = MK_EXISTS x (conv (x::vars) bod) in
      TRANS th1 (BASIC_COOPER_CONV vars (rand(concl th1)))
    else if is_forall tm then
      let x,bod = dest_forall tm in
      let th1 = AP_TERM not_tm (conv (x::vars) bod) in
      let th2 = CONV_RULE(RAND_CONV (NNF_POSINEQ_CONV (x::vars))) th1 in
      let th3 = MK_EXISTS x th2 in
      let th4 = CONV_RULE(RAND_CONV (BASIC_COOPER_CONV vars)) th3 in
      let th5 = CONV_RULE(RAND_CONV (NNF_POSINEQ_CONV (x::vars)))
          (AP_TERM not_tm th4) in
      TRANS (FORALL_ELIM_CONV tm) th5
    else REFL tm in
  let init_CONV =
    PRESIMP_CONV THENC
    GEN_REWRITE_CONV ONCE_DEPTH_CONV
     [INT_ABS;
      INT_ARITH `max m n = if m <= n then n else m`;
      INT_ARITH `min m n = if m <= n then m else n`] THENC
    CONDS_ELIM_CONV THENC NNF_CONV in
  fun tm ->
    let vars = frees tm in
    let th1 = (init_CONV THENC LINEARIZE_CONV vars) tm in
    let th2 = TRANS th1 (conv vars (rand(concl th1))) in
    TRANS th2 (EVAL_CONSTANT_CONV(rand(concl th2)));;

(* ------------------------------------------------------------------------- *)
(* Examples from the book.                                                   *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1302:0:__miz3_expression_1302_0:0" {miz|(!(x:int) (y:int).
     (int_lt:int->int->bool) (x:int) (y:int)
     ==> (int_lt:int->int->bool)
         ((int_add:int->int->int)
          ((int_mul:int->int->int) ((int_of_num:num->int)2) (x:int))
         ((int_of_num:num->int)1))
         ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int))) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x y. x < y ==> &2 * x + &1 < &2 * y"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1304:0:__miz3_expression_1304_0:0" {miz|(!(x:int) (y:int).
     ~((int_add:int->int->int)
       ((int_mul:int->int->int) ((int_of_num:num->int)2) (x:int))
       ((int_of_num:num->int)1) =
       (int_mul:int->int->int) ((int_of_num:num->int)2) (y:int))) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x y. ~(&2 * x + &1 = &2 * y)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1306:0:__miz3_expression_1306_0:0" {miz|(?(x:int) (y:int).
     (int_gt:int->int->bool) (x:int) ((int_of_num:num->int)0) /\
     (int_ge:int->int->bool) (y:int) ((int_of_num:num->int)0) /\
     (int_sub:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)3) (x:int))
     ((int_mul:int->int->int) ((int_of_num:num->int)5) (y:int)) =
     (int_of_num:num->int)1) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term "?x y. x > &0 /\\ y >= &0 /\\ (&3 * x - &5 * y = &1)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1309:0:__miz3_expression_1309_0:0" {miz|(?(x:int) (y:int) (z:?147966).
     (int_sub:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)4) (x:int))
     ((int_mul:int->int->int) ((int_of_num:num->int)6) (y:int)) =
     (int_of_num:num->int)1) =
(F:bool) [1] by MIZ3_HOL_RULE (time COOPER_CONV (parse_term "?x y z. &4 * x - &6 * y = &1"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1311:0:__miz3_expression_1311_0:0" {miz|parameter b a be int;
(!(x:int).
     (int_lt:int->int->bool) (b:int) (x:int)
     ==> (int_le:int->int->bool) (a:int) (x:int)) =
(int_lt:int->int->bool) ((int_of_num:num->int)0)
((int_add:int->int->int) (b:int)
((int_add:int->int->int)
 ((int_mul:int->int->int) ((int_neg:int->int) ((int_of_num:num->int)1))
 (a:int))
((int_of_num:num->int)2))) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x. b < x ==> a <= x"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1313:0:__miz3_expression_1313_0:0" {miz|parameter a b be int;
(!(x:int).
     (int_lt:int->int->bool) (a:int)
     ((int_mul:int->int->int) ((int_of_num:num->int)3) (x:int))
     ==> (int_lt:int->int->bool) (b:int)
         ((int_mul:int->int->int) ((int_of_num:num->int)3) (x:int))) =
(((~(int_divides:int->int->bool) ((int_of_num:num->int)3)
    ((int_add:int->int->int) (a:int) ((int_of_num:num->int)1)) \/
   (int_lt:int->int->bool) ((int_of_num:num->int)0)
   ((int_add:int->int->int) (a:int)
   ((int_add:int->int->int)
    ((int_mul:int->int->int)
     ((int_neg:int->int) ((int_of_num:num->int)1))
    (b:int))
   ((int_of_num:num->int)1)))) /\
  (~(int_divides:int->int->bool) ((int_of_num:num->int)3)
    ((int_add:int->int->int) (a:int) ((int_of_num:num->int)2)) \/
   (int_lt:int->int->bool) ((int_of_num:num->int)0)
   ((int_add:int->int->int) (a:int)
   ((int_add:int->int->int)
    ((int_mul:int->int->int)
     ((int_neg:int->int) ((int_of_num:num->int)1))
    (b:int))
   ((int_of_num:num->int)2))))) /\
 (~(int_divides:int->int->bool) ((int_of_num:num->int)3)
   ((int_add:int->int->int) (a:int) ((int_of_num:num->int)3)) \/
  (int_lt:int->int->bool) ((int_of_num:num->int)0)
  ((int_add:int->int->int) (a:int)
  ((int_add:int->int->int)
   ((int_mul:int->int->int)
    ((int_neg:int->int) ((int_of_num:num->int)1))
   (b:int))
  ((int_of_num:num->int)3))))) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x. a < &3 * x ==> b < &3 * x"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1315:0:__miz3_expression_1315_0:0" {miz|(!(x:int) (y:int).
     (int_le:int->int->bool) (x:int) (y:int)
     ==> (int_lt:int->int->bool)
         ((int_add:int->int->int)
          ((int_mul:int->int->int) ((int_of_num:num->int)2) (x:int))
         ((int_of_num:num->int)1))
         ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int))) =
(F:bool) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x y. x <= y ==> &2 * x + &1 < &2 * y"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1317:0:__miz3_expression_1317_0:0" {miz|parameter y be int;
((?(d:int).
      (y:int) =
      (int_mul:int->int->int) ((int_of_num:num->int)65) (d:int))
 ==> (?(d:int).
          (y:int) =
          (int_mul:int->int->int) ((int_of_num:num->int)5) (d:int))) =
(~(int_divides:int->int->bool)
  ((int_neg:int->int) ((int_of_num:num->int)65))
  ((int_mul:int->int->int)
   ((int_neg:int->int) ((int_of_num:num->int)1))
  (y:int)) \/
 (int_divides:int->int->bool)
 ((int_neg:int->int) ((int_of_num:num->int)5))
 ((int_mul:int->int->int) ((int_neg:int->int) ((int_of_num:num->int)1))
 (y:int))) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "(?d. y = &65 * d) ==> (?d. y = &5 * d)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1319:0:__miz3_expression_1319_0:0" {miz|(!(y:int).
     (?(d:int).
          (y:int) =
          (int_mul:int->int->int) ((int_of_num:num->int)65) (d:int))
     ==> (?(d:int).
              (y:int) =
              (int_mul:int->int->int) ((int_of_num:num->int)5) (d:int))) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!y. (?d. y = &65 * d) ==> (?d. y = &5 * d)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1321:0:__miz3_expression_1321_0:0" {miz|(!(x:int) (y:int).
     ~((int_add:int->int->int)
       ((int_mul:int->int->int) ((int_of_num:num->int)2) (x:int))
       ((int_of_num:num->int)1) =
       (int_mul:int->int->int) ((int_of_num:num->int)2) (y:int))) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x y. ~(&2 * x + &1 = &2 * y)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1323:0:__miz3_expression_1323_0:0" {miz|(!(x:int) (y:int) (z:int).
     (int_add:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)2) (x:int))
     ((int_of_num:num->int)1) =
     (int_mul:int->int->int) ((int_of_num:num->int)2) (y:int)
     ==> (int_gt:int->int->bool)
         ((int_add:int->int->int) (x:int)
         ((int_add:int->int->int) (y:int) (z:int)))
         ((int_of_num:num->int)129)) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term "!x y z. (&2 * x + &1 = &2 * y) ==> x + y + z > &129"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1325:0:__miz3_expression_1325_0:0" {miz|parameter a b be int;
(!(x:int).
     (int_lt:int->int->bool) (a:int) (x:int)
     ==> (int_lt:int->int->bool) (b:int) (x:int)) =
(int_lt:int->int->bool) ((int_of_num:num->int)0)
((int_add:int->int->int) (a:int)
((int_add:int->int->int)
 ((int_mul:int->int->int) ((int_neg:int->int) ((int_of_num:num->int)1))
 (b:int))
((int_of_num:num->int)1))) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x. a < x ==> b < x"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1327:0:__miz3_expression_1327_0:0" {miz|parameter a b be int;
(!(x:int).
     (int_le:int->int->bool) (a:int) (x:int)
     ==> (int_lt:int->int->bool) (b:int) (x:int)) =
(int_lt:int->int->bool) ((int_of_num:num->int)0)
((int_add:int->int->int) (a:int)
((int_mul:int->int->int) ((int_neg:int->int) ((int_of_num:num->int)1))
(b:int))) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x. a <= x ==> b < x"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Formula examples from Cooper's paper.                                     *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1333:0:__miz3_expression_1333_0:0" {miz|(!(a:int) (b:int).
     ?(x:int).
         (int_lt:int->int->bool) (a:int)
         ((int_mul:int->int->int) ((int_of_num:num->int)20) (x:int)) /\
         (int_lt:int->int->bool)
         ((int_mul:int->int->int) ((int_of_num:num->int)20) (x:int))
         (b:int)) =
(F:bool) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!a b. ?x. a < &20 * x /\\ &20 * x < b"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1335:0:__miz3_expression_1335_0:0" {miz|parameter a b be int;
(?(x:int).
     (int_lt:int->int->bool) (a:int)
     ((int_mul:int->int->int) ((int_of_num:num->int)20) (x:int)) /\
     (int_lt:int->int->bool)
     ((int_mul:int->int->int) ((int_of_num:num->int)20) (x:int))
     (b:int)) =
((((((((((((((((((((int_divides:int->int->bool)
                   ((int_of_num:num->int)20)
                   ((int_add:int->int->int) (a:int)
                   ((int_of_num:num->int)1)) /\
                   (int_gt:int->int->bool) ((int_of_num:num->int)0)
                   ((int_add:int->int->int) (a:int)
                   ((int_add:int->int->int)
                    ((int_mul:int->int->int)
                     ((int_neg:int->int) ((int_of_num:num->int)1))
                    (b:int))
                   ((int_of_num:num->int)1))) \/
                   (int_divides:int->int->bool)
                   ((int_of_num:num->int)20)
                   ((int_add:int->int->int) (a:int)
                   ((int_of_num:num->int)2)) /\
                   (int_gt:int->int->bool) ((int_of_num:num->int)0)
                   ((int_add:int->int->int) (a:int)
                   ((int_add:int->int->int)
                    ((int_mul:int->int->int)
                     ((int_neg:int->int) ((int_of_num:num->int)1))
                    (b:int))
                   ((int_of_num:num->int)2)))) \/
                  (int_divides:int->int->bool)
                  ((int_of_num:num->int)20)
                  ((int_add:int->int->int) (a:int)
                  ((int_of_num:num->int)3)) /\
                  (int_gt:int->int->bool) ((int_of_num:num->int)0)
                  ((int_add:int->int->int) (a:int)
                  ((int_add:int->int->int)
                   ((int_mul:int->int->int)
                    ((int_neg:int->int) ((int_of_num:num->int)1))
                   (b:int))
                  ((int_of_num:num->int)3)))) \/
                 (int_divides:int->int->bool) ((int_of_num:num->int)20)
                 ((int_add:int->int->int) (a:int)
                 ((int_of_num:num->int)4)) /\
                 (int_gt:int->int->bool) ((int_of_num:num->int)0)
                 ((int_add:int->int->int) (a:int)
                 ((int_add:int->int->int)
                  ((int_mul:int->int->int)
                   ((int_neg:int->int) ((int_of_num:num->int)1))
                  (b:int))
                 ((int_of_num:num->int)4)))) \/
                (int_divides:int->int->bool) ((int_of_num:num->int)20)
                ((int_add:int->int->int) (a:int)
                ((int_of_num:num->int)5)) /\
                (int_gt:int->int->bool) ((int_of_num:num->int)0)
                ((int_add:int->int->int) (a:int)
                ((int_add:int->int->int)
                 ((int_mul:int->int->int)
                  ((int_neg:int->int) ((int_of_num:num->int)1))
                 (b:int))
                ((int_of_num:num->int)5)))) \/
               (int_divides:int->int->bool) ((int_of_num:num->int)20)
               ((int_add:int->int->int) (a:int)
               ((int_of_num:num->int)6)) /\
               (int_gt:int->int->bool) ((int_of_num:num->int)0)
               ((int_add:int->int->int) (a:int)
               ((int_add:int->int->int)
                ((int_mul:int->int->int)
                 ((int_neg:int->int) ((int_of_num:num->int)1))
                (b:int))
               ((int_of_num:num->int)6)))) \/
              (int_divides:int->int->bool) ((int_of_num:num->int)20)
              ((int_add:int->int->int) (a:int)
              ((int_of_num:num->int)7)) /\
              (int_gt:int->int->bool) ((int_of_num:num->int)0)
              ((int_add:int->int->int) (a:int)
              ((int_add:int->int->int)
               ((int_mul:int->int->int)
                ((int_neg:int->int) ((int_of_num:num->int)1))
               (b:int))
              ((int_of_num:num->int)7)))) \/
             (int_divides:int->int->bool) ((int_of_num:num->int)20)
             ((int_add:int->int->int) (a:int) ((int_of_num:num->int)8)) /\
             (int_gt:int->int->bool) ((int_of_num:num->int)0)
             ((int_add:int->int->int) (a:int)
             ((int_add:int->int->int)
              ((int_mul:int->int->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
              (b:int))
             ((int_of_num:num->int)8)))) \/
            (int_divides:int->int->bool) ((int_of_num:num->int)20)
            ((int_add:int->int->int) (a:int) ((int_of_num:num->int)9)) /\
            (int_gt:int->int->bool) ((int_of_num:num->int)0)
            ((int_add:int->int->int) (a:int)
            ((int_add:int->int->int)
             ((int_mul:int->int->int)
              ((int_neg:int->int) ((int_of_num:num->int)1))
             (b:int))
            ((int_of_num:num->int)9)))) \/
           (int_divides:int->int->bool) ((int_of_num:num->int)20)
           ((int_add:int->int->int) (a:int) ((int_of_num:num->int)10)) /\
           (int_gt:int->int->bool) ((int_of_num:num->int)0)
           ((int_add:int->int->int) (a:int)
           ((int_add:int->int->int)
            ((int_mul:int->int->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            (b:int))
           ((int_of_num:num->int)10)))) \/
          (int_divides:int->int->bool) ((int_of_num:num->int)20)
          ((int_add:int->int->int) (a:int) ((int_of_num:num->int)11)) /\
          (int_gt:int->int->bool) ((int_of_num:num->int)0)
          ((int_add:int->int->int) (a:int)
          ((int_add:int->int->int)
           ((int_mul:int->int->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
           (b:int))
          ((int_of_num:num->int)11)))) \/
         (int_divides:int->int->bool) ((int_of_num:num->int)20)
         ((int_add:int->int->int) (a:int) ((int_of_num:num->int)12)) /\
         (int_gt:int->int->bool) ((int_of_num:num->int)0)
         ((int_add:int->int->int) (a:int)
         ((int_add:int->int->int)
          ((int_mul:int->int->int)
           ((int_neg:int->int) ((int_of_num:num->int)1))
          (b:int))
         ((int_of_num:num->int)12)))) \/
        (int_divides:int->int->bool) ((int_of_num:num->int)20)
        ((int_add:int->int->int) (a:int) ((int_of_num:num->int)13)) /\
        (int_gt:int->int->bool) ((int_of_num:num->int)0)
        ((int_add:int->int->int) (a:int)
        ((int_add:int->int->int)
         ((int_mul:int->int->int)
          ((int_neg:int->int) ((int_of_num:num->int)1))
         (b:int))
        ((int_of_num:num->int)13)))) \/
       (int_divides:int->int->bool) ((int_of_num:num->int)20)
       ((int_add:int->int->int) (a:int) ((int_of_num:num->int)14)) /\
       (int_gt:int->int->bool) ((int_of_num:num->int)0)
       ((int_add:int->int->int) (a:int)
       ((int_add:int->int->int)
        ((int_mul:int->int->int)
         ((int_neg:int->int) ((int_of_num:num->int)1))
        (b:int))
       ((int_of_num:num->int)14)))) \/
      (int_divides:int->int->bool) ((int_of_num:num->int)20)
      ((int_add:int->int->int) (a:int) ((int_of_num:num->int)15)) /\
      (int_gt:int->int->bool) ((int_of_num:num->int)0)
      ((int_add:int->int->int) (a:int)
      ((int_add:int->int->int)
       ((int_mul:int->int->int)
        ((int_neg:int->int) ((int_of_num:num->int)1))
       (b:int))
      ((int_of_num:num->int)15)))) \/
     (int_divides:int->int->bool) ((int_of_num:num->int)20)
     ((int_add:int->int->int) (a:int) ((int_of_num:num->int)16)) /\
     (int_gt:int->int->bool) ((int_of_num:num->int)0)
     ((int_add:int->int->int) (a:int)
     ((int_add:int->int->int)
      ((int_mul:int->int->int)
       ((int_neg:int->int) ((int_of_num:num->int)1))
      (b:int))
     ((int_of_num:num->int)16)))) \/
    (int_divides:int->int->bool) ((int_of_num:num->int)20)
    ((int_add:int->int->int) (a:int) ((int_of_num:num->int)17)) /\
    (int_gt:int->int->bool) ((int_of_num:num->int)0)
    ((int_add:int->int->int) (a:int)
    ((int_add:int->int->int)
     ((int_mul:int->int->int)
      ((int_neg:int->int) ((int_of_num:num->int)1))
     (b:int))
    ((int_of_num:num->int)17)))) \/
   (int_divides:int->int->bool) ((int_of_num:num->int)20)
   ((int_add:int->int->int) (a:int) ((int_of_num:num->int)18)) /\
   (int_gt:int->int->bool) ((int_of_num:num->int)0)
   ((int_add:int->int->int) (a:int)
   ((int_add:int->int->int)
    ((int_mul:int->int->int)
     ((int_neg:int->int) ((int_of_num:num->int)1))
    (b:int))
   ((int_of_num:num->int)18)))) \/
  (int_divides:int->int->bool) ((int_of_num:num->int)20)
  ((int_add:int->int->int) (a:int) ((int_of_num:num->int)19)) /\
  (int_gt:int->int->bool) ((int_of_num:num->int)0)
  ((int_add:int->int->int) (a:int)
  ((int_add:int->int->int)
   ((int_mul:int->int->int)
    ((int_neg:int->int) ((int_of_num:num->int)1))
   (b:int))
  ((int_of_num:num->int)19)))) \/
 (int_divides:int->int->bool) ((int_of_num:num->int)20)
 ((int_add:int->int->int) (a:int) ((int_of_num:num->int)20)) /\
 (int_gt:int->int->bool) ((int_of_num:num->int)0)
 ((int_add:int->int->int) (a:int)
 ((int_add:int->int->int)
  ((int_mul:int->int->int)
   ((int_neg:int->int) ((int_of_num:num->int)1))
  (b:int))
 ((int_of_num:num->int)20)))) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "?x. a < &20 * x /\\ &20 * x < b"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1337:0:__miz3_expression_1337_0:0" {miz|parameter a be int;
(!(b:int).
     ?(x:int).
         (int_lt:int->int->bool) (a:int)
         ((int_mul:int->int->int) ((int_of_num:num->int)20) (x:int)) /\
         (int_lt:int->int->bool)
         ((int_mul:int->int->int) ((int_of_num:num->int)20) (x:int))
         (b:int)) =
(F:bool) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!b. ?x. a < &20 * x /\\ &20 * x < b"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1339:0:__miz3_expression_1339_0:0" {miz|(!(a:int).
     ?(b:int).
         (int_lt:int->int->bool) (a:int)
         ((int_add:int->int->int)
          ((int_mul:int->int->int) ((int_of_num:num->int)4) (b:int))
         ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int))) \/
         ~(int_lt:int->int->bool) (a:int) (b:int) /\
         (int_gt:int->int->bool) (a:int)
         ((int_add:int->int->int) (b:int) ((int_of_num:num->int)1))) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term "!a. ?b. a < &4 * b + &3 * a \\/ (~(a < b) /\\ a > b + &1)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1341:0:__miz3_expression_1341_0:0" {miz|(?(y:int).
     !(x:int).
         (int_gt:int->int->bool)
         ((int_add:int->int->int) (x:int)
         ((int_mul:int->int->int) ((int_of_num:num->int)5) (y:int)))
         ((int_of_num:num->int)1) /\
         (int_gt:int->int->bool)
         ((int_sub:int->int->int)
          ((int_mul:int->int->int) ((int_of_num:num->int)13) (x:int))
         (y:int))
         ((int_of_num:num->int)1) /\
         (int_lt:int->int->bool)
         ((int_add:int->int->int) (x:int) ((int_of_num:num->int)2))
         ((int_of_num:num->int)0)) =
(F:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term "?y. !x. x + &5 * y > &1 /\\ &13 * x - y > &1 /\\ x + &2 < &0"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* More of my own.                                                           *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1347:0:__miz3_expression_1347_0:0" {miz|(!(x:int) (y:int).
     (int_ge:int->int->bool) (x:int) ((int_of_num:num->int)0) /\
     (int_ge:int->int->bool) (y:int) ((int_of_num:num->int)0)
     ==> (int_lt:int->int->bool)
         ((int_sub:int->int->int)
          ((int_mul:int->int->int) ((int_of_num:num->int)12) (x:int))
         ((int_mul:int->int->int) ((int_of_num:num->int)8) (y:int)))
         ((int_of_num:num->int)0) \/
         (int_gt:int->int->bool)
         ((int_sub:int->int->int)
          ((int_mul:int->int->int) ((int_of_num:num->int)12) (x:int))
         ((int_mul:int->int->int) ((int_of_num:num->int)8) (y:int)))
         ((int_of_num:num->int)2)) =
(F:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!x y. x >= &0 /\\ y >= &0\n                  ==> &12 * x - &8 * y < &0 \\/ &12 * x - &8 * y > &2"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1350:0:__miz3_expression_1350_0:0" {miz|(?(x:int) (y:int).
     (int_add:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)5) (x:int))
     ((int_mul:int->int->int) ((int_of_num:num->int)3) (y:int)) =
     (int_of_num:num->int)1) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "?x y. &5 * x + &3 * y = &1"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1352:0:__miz3_expression_1352_0:0" {miz|(?(x:int) (y:int).
     (int_add:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)5) (x:int))
     ((int_mul:int->int->int) ((int_of_num:num->int)10) (y:int)) =
     (int_of_num:num->int)1) =
(F:bool) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "?x y. &5 * x + &10 * y = &1"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1354:0:__miz3_expression_1354_0:0" {miz|(?(x:int) (y:int).
     (int_ge:int->int->bool) (x:int) ((int_of_num:num->int)0) /\
     (int_ge:int->int->bool) (y:int) ((int_of_num:num->int)0) /\
     (int_sub:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)5) (x:int))
     ((int_mul:int->int->int) ((int_of_num:num->int)6) (y:int)) =
     (int_of_num:num->int)1) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term "?x y. x >= &0 /\\ y >= &0 /\\ (&5 * x - &6 * y = &1)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1356:0:__miz3_expression_1356_0:0" {miz|(?(w:int) (x:int) (y:int) (z:int).
     (int_add:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)2) (w:int))
     ((int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)3) (x:int))
     ((int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)4) (y:int))
     ((int_mul:int->int->int) ((int_of_num:num->int)5) (z:int)))) =
     (int_of_num:num->int)1) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term "?w x y z. &2 * w + &3 * x + &4 * y + &5 * z = &1"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1358:0:__miz3_expression_1358_0:0" {miz|(?(x:int) (y:int).
     (int_ge:int->int->bool) (x:int) ((int_of_num:num->int)0) /\
     (int_ge:int->int->bool) (y:int) ((int_of_num:num->int)0) /\
     (int_sub:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)5) (x:int))
     ((int_mul:int->int->int) ((int_of_num:num->int)3) (y:int)) =
     (int_of_num:num->int)1) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term "?x y. x >= &0 /\\ y >= &0 /\\ (&5 * x - &3 * y = &1)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1360:0:__miz3_expression_1360_0:0" {miz|(?(x:int) (y:int).
     (int_ge:int->int->bool) (x:int) ((int_of_num:num->int)0) /\
     (int_ge:int->int->bool) (y:int) ((int_of_num:num->int)0) /\
     (int_sub:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)3) (x:int))
     ((int_mul:int->int->int) ((int_of_num:num->int)5) (y:int)) =
     (int_of_num:num->int)1) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term "?x y. x >= &0 /\\ y >= &0 /\\ (&3 * x - &5 * y = &1)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1362:0:__miz3_expression_1362_0:0" {miz|(?(x:int) (y:int).
     (int_ge:int->int->bool) (x:int) ((int_of_num:num->int)0) /\
     (int_ge:int->int->bool) (y:int) ((int_of_num:num->int)0) /\
     (int_sub:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)6) (x:int))
     ((int_mul:int->int->int) ((int_of_num:num->int)3) (y:int)) =
     (int_of_num:num->int)1) =
(F:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term "?x y. x >= &0 /\\ y >= &0 /\\ (&6 * x - &3 * y = &1)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1364:0:__miz3_expression_1364_0:0" {miz|(!(x:int) (y:int).
     ~((x:int) = (int_of_num:num->int)0)
     ==> (int_lt:int->int->bool)
         ((int_mul:int->int->int) ((int_of_num:num->int)5) (y:int))
         ((int_mul:int->int->int) ((int_of_num:num->int)6) (x:int)) \/
         (int_gt:int->int->bool)
         ((int_mul:int->int->int) ((int_of_num:num->int)5) (y:int))
         ((int_mul:int->int->int) ((int_of_num:num->int)6) (x:int))) =
(F:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term "!x y. ~(x = &0) ==> &5 * y < &6 * x \\/ &5 * y > &6 * x"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1366:0:__miz3_expression_1366_0:0" {miz|(!(x:int) (y:int).
     ~(int_divides:int->int->bool) ((int_of_num:num->int)5) (x:int) /\
     ~(int_divides:int->int->bool) ((int_of_num:num->int)6) (y:int)
     ==> ~((int_mul:int->int->int) ((int_of_num:num->int)6) (x:int) =
           (int_mul:int->int->int) ((int_of_num:num->int)5) (y:int))) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!x y. ~(&5 divides x) /\\ ~(&6 divides y) ==> ~(&6 * x = &5 * y)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1369:0:__miz3_expression_1369_0:0" {miz|(!(x:int) (y:int).
     ~(int_divides:int->int->bool) ((int_of_num:num->int)5) (x:int)
     ==> ~((int_mul:int->int->int) ((int_of_num:num->int)6) (x:int) =
           (int_mul:int->int->int) ((int_of_num:num->int)5) (y:int))) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x y. ~(&5 divides x) ==> ~(&6 * x = &5 * y)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1371:0:__miz3_expression_1371_0:0" {miz|(!(x:int) (y:int).
     ~((int_mul:int->int->int) ((int_of_num:num->int)6) (x:int) =
       (int_mul:int->int->int) ((int_of_num:num->int)5) (y:int))) =
(F:bool) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x y. ~(&6 * x = &5 * y)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1373:0:__miz3_expression_1373_0:0" {miz|(!(x:int) (y:int).
     (int_mul:int->int->int) ((int_of_num:num->int)6) (x:int) =
     (int_mul:int->int->int) ((int_of_num:num->int)5) (y:int)
     ==> (?(d:int).
              (y:int) =
              (int_mul:int->int->int) ((int_of_num:num->int)3) (d:int))) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x y. (&6 * x = &5 * y) ==> (?d. y = &3 * d)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1375:0:__miz3_expression_1375_0:0" {miz|parameter x y be int;
((int_mul:int->int->int) ((int_of_num:num->int)6) (x:int) =
 (int_mul:int->int->int) ((int_of_num:num->int)5) (y:int)
 ==> (?(d:int).
          (y:int) =
          (int_mul:int->int->int) ((int_of_num:num->int)3) (d:int))) =
(~((int_of_num:num->int)0 =
   (int_add:int->int->int)
   ((int_mul:int->int->int) ((int_of_num:num->int)6) (x:int))
   ((int_mul:int->int->int)
    ((int_neg:int->int) ((int_of_num:num->int)5))
   (y:int))) \/
 (int_divides:int->int->bool)
 ((int_neg:int->int) ((int_of_num:num->int)3))
 ((int_mul:int->int->int) ((int_neg:int->int) ((int_of_num:num->int)1))
 (y:int))) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "(&6 * x = &5 * y) ==> (?d. y = &3 * d)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Positive variant of the Bezout theorem (see the exercise).                *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1381:0:__miz3_expression_1381_0:0" {miz|(!(z:int).
     (int_gt:int->int->bool) (z:int) ((int_of_num:num->int)7)
     ==> (?(x:int) (y:int).
              (int_ge:int->int->bool) (x:int) ((int_of_num:num->int)0) /\
              (int_ge:int->int->bool) (y:int) ((int_of_num:num->int)0) /\
              (int_add:int->int->int)
              ((int_mul:int->int->int) ((int_of_num:num->int)3)
              (x:int))
              ((int_mul:int->int->int) ((int_of_num:num->int)5)
              (y:int)) =
              (z:int))) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!z. z > &7 ==> ?x y. x >= &0 /\\ y >= &0 /\\ (&3 * x + &5 * y = z)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1384:0:__miz3_expression_1384_0:0" {miz|(!(z:int).
     (int_gt:int->int->bool) (z:int) ((int_of_num:num->int)2)
     ==> (?(x:int) (y:int).
              (int_ge:int->int->bool) (x:int) ((int_of_num:num->int)0) /\
              (int_ge:int->int->bool) (y:int) ((int_of_num:num->int)0) /\
              (int_add:int->int->int)
              ((int_mul:int->int->int) ((int_of_num:num->int)3)
              (x:int))
              ((int_mul:int->int->int) ((int_of_num:num->int)5)
              (y:int)) =
              (z:int))) =
(F:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!z. z > &2 ==> ?x y. x >= &0 /\\ y >= &0 /\\ (&3 * x + &5 * y = z)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1387:0:__miz3_expression_1387_0:0" {miz|(!(z:int).
     (int_le:int->int->bool) (z:int) ((int_of_num:num->int)7)
     ==> (?(x:int) (y:int).
              (int_ge:int->int->bool) (x:int) ((int_of_num:num->int)0) /\
              (int_ge:int->int->bool) (y:int) ((int_of_num:num->int)0) /\
              (int_add:int->int->int)
              ((int_mul:int->int->int) ((int_of_num:num->int)3)
              (x:int))
              ((int_mul:int->int->int) ((int_of_num:num->int)5)
              (y:int)) =
              (z:int)) =
         ~(?(x:int) (y:int).
               (int_ge:int->int->bool) (x:int) ((int_of_num:num->int)0) /\
               (int_ge:int->int->bool) (y:int) ((int_of_num:num->int)0) /\
               (int_add:int->int->int)
               ((int_mul:int->int->int) ((int_of_num:num->int)3)
               (x:int))
               ((int_mul:int->int->int) ((int_of_num:num->int)5)
               (y:int)) =
               (int_sub:int->int->int) ((int_of_num:num->int)7) (z:int))) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!z. z <= &7 ==>\n         ((?x y. x >= &0 /\\ y >= &0 /\\ (&3 * x + &5 * y = z)) <=>\n          ~(?x y. x >= &0 /\\ y >= &0 /\\ (&3 * x + &5 * y = &7 - z)))"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Basic result about congruences.                                           *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1395:0:__miz3_expression_1395_0:0" {miz|(!(x:int).
     (~(int_divides:int->int->bool) ((int_of_num:num->int)2) (x:int) /\
      (int_divides:int->int->bool) ((int_of_num:num->int)3)
      ((int_sub:int->int->int) (x:int) ((int_of_num:num->int)1))) =
     ((int_divides:int->int->bool) ((int_of_num:num->int)12)
      ((int_sub:int->int->int) (x:int) ((int_of_num:num->int)1)) \/
      (int_divides:int->int->bool) ((int_of_num:num->int)12)
      ((int_sub:int->int->int) (x:int) ((int_of_num:num->int)7)))) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!x. ~(&2 divides x) /\\ &3 divides (x - &1) <=>\n                      &12 divides (x - &1) \\/ &12 divides (x - &7)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1398:0:__miz3_expression_1398_0:0" {miz|(!(x:int).
     (~(?(m:int).
            (x:int) =
            (int_mul:int->int->int) ((int_of_num:num->int)2) (m:int)) /\
      (?(m:int).
           (x:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) ((int_of_num:num->int)3) (m:int))
           ((int_of_num:num->int)1))) =
     ((?(m:int).
           (x:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) ((int_of_num:num->int)12) (m:int))
           ((int_of_num:num->int)1)) \/
      (?(m:int).
           (x:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) ((int_of_num:num->int)12) (m:int))
           ((int_of_num:num->int)7)))) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!x. ~(?m. x = &2 * m) /\\ (?m. x = &3 * m + &1) <=>\n                     (?m. x = &12 * m + &1) \\/ (?m. x = &12 * m + &7)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Something else.                                                           *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1405:0:__miz3_expression_1405_0:0" {miz|(!(x:int).
     ~(int_divides:int->int->bool) ((int_of_num:num->int)2) (x:int)
     ==> (int_divides:int->int->bool) ((int_of_num:num->int)4)
         ((int_sub:int->int->int) (x:int) ((int_of_num:num->int)1)) \/
         (int_divides:int->int->bool) ((int_of_num:num->int)8)
         ((int_sub:int->int->int) (x:int) ((int_of_num:num->int)1)) \/
         (int_divides:int->int->bool) ((int_of_num:num->int)8)
         ((int_sub:int->int->int) (x:int) ((int_of_num:num->int)3)) \/
         (int_divides:int->int->bool) ((int_of_num:num->int)6)
         ((int_sub:int->int->int) (x:int) ((int_of_num:num->int)1)) \/
         (int_divides:int->int->bool) ((int_of_num:num->int)14)
         ((int_sub:int->int->int) (x:int) ((int_of_num:num->int)1)) \/
         (int_divides:int->int->bool) ((int_of_num:num->int)14)
         ((int_sub:int->int->int) (x:int) ((int_of_num:num->int)9)) \/
         (int_divides:int->int->bool) ((int_of_num:num->int)14)
         ((int_sub:int->int->int) (x:int) ((int_of_num:num->int)11)) \/
         (int_divides:int->int->bool) ((int_of_num:num->int)24)
         ((int_sub:int->int->int) (x:int) ((int_of_num:num->int)5)) \/
         (int_divides:int->int->bool) ((int_of_num:num->int)24)
         ((int_sub:int->int->int) (x:int) ((int_of_num:num->int)11))) =
(F:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!x. ~(&2 divides x)\n      ==> &4 divides (x - &1) \\/\n          &8 divides (x - &1) \\/\n          &8 divides (x - &3) \\/\n          &6 divides (x - &1) \\/\n          &14 divides (x - &1) \\/\n          &14 divides (x - &9) \\/\n          &14 divides (x - &11) \\/\n          &24 divides (x - &5) \\/\n          &24 divides (x - &11)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Testing fix for an earlier version with negative result from formlcm.     *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1421:0:__miz3_expression_1421_0:0" {miz|(!(a:int) (b:int) (v_1:int) (v_2:int) (v_3:int).
     (int_add:int->int->int) (a:int) ((int_of_num:num->int)2) = (b:int) /\
     (v_3:int) =
     (int_add:int->int->int) ((int_sub:int->int->int) (b:int) (a:int))
     ((int_of_num:num->int)1) /\
     (v_2:int) =
     (int_sub:int->int->int) (b:int) ((int_of_num:num->int)2) /\
     (v_1:int) = (int_of_num:num->int)3
     ==> (F:bool)) =
(F:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!a b v_1 v_2 v_3.\n    (a + &2 = b) /\\ (v_3 = b - a + &1) /\\ (v_2 = b - &2) /\\ (v_1 = &3) ==> F"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Inspired by the Collatz conjecture.                                       *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1429:0:__miz3_expression_1429_0:0" {miz|(?(a:int) (b:int).
     ~((a:int) = (int_of_num:num->int)1) /\
     ((int_mul:int->int->int) ((int_of_num:num->int)2) (b:int) =
      (a:int) \/
      (int_mul:int->int->int) ((int_of_num:num->int)2) (b:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int))
      ((int_of_num:num->int)1)) /\
     (a:int) = (b:int)) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "?a b. ~(a = &1) /\\ ((&2 * b = a) \\/ (&2 * b = &3 * a + &1)) /\\\n              (a = b)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1433:0:__miz3_expression_1433_0:0" {miz|(?(a:int) (b:int).
     (int_gt:int->int->bool) (a:int) ((int_of_num:num->int)1) /\
     (int_gt:int->int->bool) (b:int) ((int_of_num:num->int)1) /\
     ((int_mul:int->int->int) ((int_of_num:num->int)2) (b:int) =
      (a:int) \/
      (int_mul:int->int->int) ((int_of_num:num->int)2) (b:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int))
      ((int_of_num:num->int)1)) /\
     (a:int) = (b:int)) =
(F:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "?a b. a > &1 /\\ b > &1 /\\\n             ((&2 * b = a) \\/ (&2 * b = &3 * a + &1)) /\\\n             (a = b)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1438:0:__miz3_expression_1438_0:0" {miz|parameter a be int;
(?(b:int).
     (int_gt:int->int->bool) (a:int) ((int_of_num:num->int)1) /\
     (int_gt:int->int->bool) (b:int) ((int_of_num:num->int)1) /\
     ((int_mul:int->int->int) ((int_of_num:num->int)2) (b:int) =
      (a:int) \/
      (int_mul:int->int->int) ((int_of_num:num->int)2) (b:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int))
      ((int_of_num:num->int)1)) /\
     ((int_mul:int->int->int) ((int_of_num:num->int)2) (a:int) =
      (b:int) \/
      (int_mul:int->int->int) ((int_of_num:num->int)2) (a:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)3) (b:int))
      ((int_of_num:num->int)1))) =
((int_lt:int->int->bool) ((int_of_num:num->int)0)
 ((int_add:int->int->int) (a:int)
 ((int_neg:int->int) ((int_of_num:num->int)1))) /\
 (((((((int_divides:int->int->bool) ((int_of_num:num->int)6)
       ((int_add:int->int->int)
        ((int_mul:int->int->int) ((int_of_num:num->int)4) (a:int))
       ((int_neg:int->int) ((int_of_num:num->int)2))) /\
       (int_lt:int->int->bool) ((int_of_num:num->int)0)
       ((int_add:int->int->int)
        ((int_mul:int->int->int) ((int_of_num:num->int)4) (a:int))
       ((int_neg:int->int) ((int_of_num:num->int)8))) /\
       ((int_of_num:num->int)0 =
        (int_add:int->int->int) (a:int)
        ((int_neg:int->int) ((int_of_num:num->int)2)) \/
        (int_of_num:num->int)0 =
        (int_add:int->int->int)
        ((int_mul:int->int->int)
         ((int_neg:int->int) ((int_of_num:num->int)5))
        (a:int))
        ((int_neg:int->int) ((int_of_num:num->int)5))) \/
       (int_divides:int->int->bool) ((int_of_num:num->int)6)
       ((int_mul:int->int->int) ((int_of_num:num->int)12) (a:int)) /\
       (int_lt:int->int->bool) ((int_of_num:num->int)0)
       ((int_add:int->int->int)
        ((int_mul:int->int->int) ((int_of_num:num->int)12) (a:int))
       ((int_neg:int->int) ((int_of_num:num->int)6))) /\
       ((int_of_num:num->int)0 =
        (int_mul:int->int->int) ((int_of_num:num->int)9) (a:int) \/
        (int_of_num:num->int)0 =
        (int_add:int->int->int)
        ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int))
        ((int_neg:int->int) ((int_of_num:num->int)3))) \/
       (int_divides:int->int->bool) ((int_of_num:num->int)6)
       ((int_add:int->int->int)
        ((int_mul:int->int->int) ((int_of_num:num->int)9) (a:int))
       ((int_of_num:num->int)3)) /\
       (int_lt:int->int->bool) ((int_of_num:num->int)0)
       ((int_add:int->int->int)
        ((int_mul:int->int->int) ((int_of_num:num->int)9) (a:int))
       ((int_neg:int->int) ((int_of_num:num->int)3))) /\
       ((int_of_num:num->int)0 =
        (int_add:int->int->int)
        ((int_mul:int->int->int)
         ((int_neg:int->int) ((int_of_num:num->int)3))
        (a:int))
        ((int_of_num:num->int)3) \/
        (int_of_num:num->int)0 =
        (int_add:int->int->int)
        ((int_mul:int->int->int) ((int_of_num:num->int)5) (a:int))
        ((int_of_num:num->int)5)) \/
       (int_divides:int->int->bool) ((int_of_num:num->int)6)
       ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int)) /\
       (int_lt:int->int->bool) ((int_of_num:num->int)0)
       ((int_add:int->int->int)
        ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int))
       ((int_neg:int->int) ((int_of_num:num->int)6))) /\
       ((int_of_num:num->int)0 =
        (int_mul:int->int->int)
        ((int_neg:int->int) ((int_of_num:num->int)9))
        (a:int) \/
        (int_of_num:num->int)0 =
        (int_add:int->int->int)
        ((int_mul:int->int->int)
         ((int_neg:int->int) ((int_of_num:num->int)1))
        (a:int))
        ((int_of_num:num->int)2))) \/
      (int_divides:int->int->bool) ((int_of_num:num->int)6)
      ((int_add:int->int->int)
       ((int_mul:int->int->int) ((int_of_num:num->int)4) (a:int))
      ((int_neg:int->int) ((int_of_num:num->int)1))) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_add:int->int->int)
       ((int_mul:int->int->int) ((int_of_num:num->int)4) (a:int))
      ((int_neg:int->int) ((int_of_num:num->int)7))) /\
      ((int_of_num:num->int)0 =
       (int_add:int->int->int) (a:int)
       ((int_neg:int->int) ((int_of_num:num->int)1)) \/
       (int_of_num:num->int)0 =
       (int_add:int->int->int)
       ((int_mul:int->int->int)
        ((int_neg:int->int) ((int_of_num:num->int)5))
       (a:int))
       ((int_neg:int->int) ((int_of_num:num->int)4))) /\
      (int_of_num:num->int)0 =
      (int_add:int->int->int)
      ((int_mul:int->int->int)
       ((int_neg:int->int) ((int_of_num:num->int)8))
      (a:int))
      ((int_neg:int->int) ((int_of_num:num->int)1)) \/
      (int_divides:int->int->bool) ((int_of_num:num->int)6)
      ((int_add:int->int->int)
       ((int_mul:int->int->int) ((int_of_num:num->int)12) (a:int))
      ((int_of_num:num->int)1)) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_add:int->int->int)
       ((int_mul:int->int->int) ((int_of_num:num->int)12) (a:int))
      ((int_neg:int->int) ((int_of_num:num->int)5))) /\
      ((int_of_num:num->int)0 =
       (int_add:int->int->int)
       ((int_mul:int->int->int) ((int_of_num:num->int)9) (a:int))
       ((int_of_num:num->int)1) \/
       (int_of_num:num->int)0 =
       (int_add:int->int->int)
       ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int))
       ((int_neg:int->int) ((int_of_num:num->int)2))) /\
      (int_of_num:num->int)0 =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)8) (a:int))
      ((int_of_num:num->int)3) \/
      (int_divides:int->int->bool) ((int_of_num:num->int)6)
      ((int_add:int->int->int)
       ((int_mul:int->int->int) ((int_of_num:num->int)9) (a:int))
      ((int_of_num:num->int)4)) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_add:int->int->int)
       ((int_mul:int->int->int) ((int_of_num:num->int)9) (a:int))
      ((int_neg:int->int) ((int_of_num:num->int)2))) /\
      (int_of_num:num->int)0 =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)6) (a:int))
      ((int_of_num:num->int)4) /\
      ((int_of_num:num->int)0 =
       (int_add:int->int->int)
       ((int_mul:int->int->int)
        ((int_neg:int->int) ((int_of_num:num->int)3))
       (a:int))
       ((int_of_num:num->int)4) \/
       (int_of_num:num->int)0 =
       (int_add:int->int->int)
       ((int_mul:int->int->int) ((int_of_num:num->int)5) (a:int))
       ((int_of_num:num->int)6)) \/
      (int_divides:int->int->bool) ((int_of_num:num->int)6)
      ((int_add:int->int->int)
       ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int))
      ((int_of_num:num->int)1)) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_add:int->int->int)
       ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int))
      ((int_neg:int->int) ((int_of_num:num->int)5))) /\
      (int_of_num:num->int)0 =
      (int_add:int->int->int)
      ((int_mul:int->int->int)
       ((int_neg:int->int) ((int_of_num:num->int)6))
      (a:int))
      ((int_neg:int->int) ((int_of_num:num->int)2)) /\
      ((int_of_num:num->int)0 =
       (int_add:int->int->int)
       ((int_mul:int->int->int)
        ((int_neg:int->int) ((int_of_num:num->int)9))
       (a:int))
       ((int_of_num:num->int)1) \/
       (int_of_num:num->int)0 =
       (int_add:int->int->int)
       ((int_mul:int->int->int)
        ((int_neg:int->int) ((int_of_num:num->int)1))
       (a:int))
       ((int_of_num:num->int)3))) \/
     (int_divides:int->int->bool) ((int_of_num:num->int)6)
     ((int_mul:int->int->int) ((int_of_num:num->int)4) (a:int)) /\
     (int_lt:int->int->bool) ((int_of_num:num->int)0)
     ((int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)4) (a:int))
     ((int_neg:int->int) ((int_of_num:num->int)6))) /\
     ((int_of_num:num->int)0 = (a:int) \/
      (int_of_num:num->int)0 =
      (int_add:int->int->int)
      ((int_mul:int->int->int)
       ((int_neg:int->int) ((int_of_num:num->int)5))
      (a:int))
      ((int_neg:int->int) ((int_of_num:num->int)3))) /\
     (int_of_num:num->int)0 =
     (int_mul:int->int->int)
     ((int_neg:int->int) ((int_of_num:num->int)8))
     (a:int) \/
     (int_divides:int->int->bool) ((int_of_num:num->int)6)
     ((int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)12) (a:int))
     ((int_of_num:num->int)2)) /\
     (int_lt:int->int->bool) ((int_of_num:num->int)0)
     ((int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)12) (a:int))
     ((int_neg:int->int) ((int_of_num:num->int)4))) /\
     ((int_of_num:num->int)0 =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)9) (a:int))
      ((int_of_num:num->int)2) \/
      (int_of_num:num->int)0 =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int))
      ((int_neg:int->int) ((int_of_num:num->int)1))) /\
     (int_of_num:num->int)0 =
     (int_add:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)8) (a:int))
     ((int_of_num:num->int)4) \/
     (int_divides:int->int->bool) ((int_of_num:num->int)6)
     ((int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)9) (a:int))
     ((int_of_num:num->int)5)) /\
     (int_lt:int->int->bool) ((int_of_num:num->int)0)
     ((int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)9) (a:int))
     ((int_neg:int->int) ((int_of_num:num->int)1))) /\
     (int_of_num:num->int)0 =
     (int_add:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)6) (a:int))
     ((int_of_num:num->int)5) /\
     ((int_of_num:num->int)0 =
      (int_add:int->int->int)
      ((int_mul:int->int->int)
       ((int_neg:int->int) ((int_of_num:num->int)3))
      (a:int))
      ((int_of_num:num->int)5) \/
      (int_of_num:num->int)0 =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)5) (a:int))
      ((int_of_num:num->int)7)) \/
     (int_divides:int->int->bool) ((int_of_num:num->int)6)
     ((int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int))
     ((int_of_num:num->int)2)) /\
     (int_lt:int->int->bool) ((int_of_num:num->int)0)
     ((int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int))
     ((int_neg:int->int) ((int_of_num:num->int)4))) /\
     (int_of_num:num->int)0 =
     (int_add:int->int->int)
     ((int_mul:int->int->int)
      ((int_neg:int->int) ((int_of_num:num->int)6))
     (a:int))
     ((int_neg:int->int) ((int_of_num:num->int)1)) /\
     ((int_of_num:num->int)0 =
      (int_add:int->int->int)
      ((int_mul:int->int->int)
       ((int_neg:int->int) ((int_of_num:num->int)9))
      (a:int))
      ((int_of_num:num->int)2) \/
      (int_of_num:num->int)0 =
      (int_add:int->int->int)
      ((int_mul:int->int->int)
       ((int_neg:int->int) ((int_of_num:num->int)1))
      (a:int))
      ((int_of_num:num->int)4))) \/
    (int_divides:int->int->bool) ((int_of_num:num->int)6)
    ((int_add:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)4) (a:int))
    ((int_of_num:num->int)1)) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_add:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)4) (a:int))
    ((int_neg:int->int) ((int_of_num:num->int)5))) /\
    ((int_of_num:num->int)0 =
     (int_add:int->int->int) (a:int) ((int_of_num:num->int)1) \/
     (int_of_num:num->int)0 =
     (int_add:int->int->int)
     ((int_mul:int->int->int)
      ((int_neg:int->int) ((int_of_num:num->int)5))
     (a:int))
     ((int_neg:int->int) ((int_of_num:num->int)2))) /\
    (int_of_num:num->int)0 =
    (int_add:int->int->int)
    ((int_mul:int->int->int)
     ((int_neg:int->int) ((int_of_num:num->int)8))
    (a:int))
    ((int_of_num:num->int)1) \/
    (int_divides:int->int->bool) ((int_of_num:num->int)6)
    ((int_add:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)12) (a:int))
    ((int_of_num:num->int)3)) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_add:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)12) (a:int))
    ((int_neg:int->int) ((int_of_num:num->int)3))) /\
    ((int_of_num:num->int)0 =
     (int_add:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)9) (a:int))
     ((int_of_num:num->int)3) \/
     (int_of_num:num->int)0 =
     (int_mul:int->int->int) ((int_of_num:num->int)3) (a:int)) /\
    (int_of_num:num->int)0 =
    (int_add:int->int->int)
    ((int_mul:int->int->int) ((int_of_num:num->int)8) (a:int))
    ((int_of_num:num->int)5) \/
    (int_divides:int->int->bool) ((int_of_num:num->int)6)
    ((int_add:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)9) (a:int))
    ((int_of_num:num->int)6)) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_mul:int->int->int) ((int_of_num:num->int)9) (a:int)) /\
    (int_of_num:num->int)0 =
    (int_add:int->int->int)
    ((int_mul:int->int->int) ((int_of_num:num->int)6) (a:int))
    ((int_of_num:num->int)6) /\
    ((int_of_num:num->int)0 =
     (int_add:int->int->int)
     ((int_mul:int->int->int)
      ((int_neg:int->int) ((int_of_num:num->int)3))
     (a:int))
     ((int_of_num:num->int)6) \/
     (int_of_num:num->int)0 =
     (int_add:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)5) (a:int))
     ((int_of_num:num->int)8)) \/
    (int_divides:int->int->bool) ((int_of_num:num->int)6)
    ((int_add:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int))
    ((int_of_num:num->int)3)) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_add:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int))
    ((int_neg:int->int) ((int_of_num:num->int)3))) /\
    (int_of_num:num->int)0 =
    (int_mul:int->int->int)
    ((int_neg:int->int) ((int_of_num:num->int)6))
    (a:int) /\
    ((int_of_num:num->int)0 =
     (int_add:int->int->int)
     ((int_mul:int->int->int)
      ((int_neg:int->int) ((int_of_num:num->int)9))
     (a:int))
     ((int_of_num:num->int)3) \/
     (int_of_num:num->int)0 =
     (int_add:int->int->int)
     ((int_mul:int->int->int)
      ((int_neg:int->int) ((int_of_num:num->int)1))
     (a:int))
     ((int_of_num:num->int)5))) \/
   (int_divides:int->int->bool) ((int_of_num:num->int)6)
   ((int_add:int->int->int)
    ((int_mul:int->int->int) ((int_of_num:num->int)4) (a:int))
   ((int_of_num:num->int)2)) /\
   (int_lt:int->int->bool) ((int_of_num:num->int)0)
   ((int_add:int->int->int)
    ((int_mul:int->int->int) ((int_of_num:num->int)4) (a:int))
   ((int_neg:int->int) ((int_of_num:num->int)4))) /\
   ((int_of_num:num->int)0 =
    (int_add:int->int->int) (a:int) ((int_of_num:num->int)2) \/
    (int_of_num:num->int)0 =
    (int_add:int->int->int)
    ((int_mul:int->int->int)
     ((int_neg:int->int) ((int_of_num:num->int)5))
    (a:int))
    ((int_neg:int->int) ((int_of_num:num->int)1))) /\
   (int_of_num:num->int)0 =
   (int_add:int->int->int)
   ((int_mul:int->int->int)
    ((int_neg:int->int) ((int_of_num:num->int)8))
   (a:int))
   ((int_of_num:num->int)2) \/
   (int_divides:int->int->bool) ((int_of_num:num->int)6)
   ((int_add:int->int->int)
    ((int_mul:int->int->int) ((int_of_num:num->int)12) (a:int))
   ((int_of_num:num->int)4)) /\
   (int_lt:int->int->bool) ((int_of_num:num->int)0)
   ((int_add:int->int->int)
    ((int_mul:int->int->int) ((int_of_num:num->int)12) (a:int))
   ((int_neg:int->int) ((int_of_num:num->int)2))) /\
   ((int_of_num:num->int)0 =
    (int_add:int->int->int)
    ((int_mul:int->int->int) ((int_of_num:num->int)9) (a:int))
    ((int_of_num:num->int)4) \/
    (int_of_num:num->int)0 =
    (int_add:int->int->int)
    ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int))
    ((int_of_num:num->int)1)) /\
   (int_of_num:num->int)0 =
   (int_add:int->int->int)
   ((int_mul:int->int->int) ((int_of_num:num->int)8) (a:int))
   ((int_of_num:num->int)6) \/
   (int_divides:int->int->bool) ((int_of_num:num->int)6)
   ((int_add:int->int->int)
    ((int_mul:int->int->int) ((int_of_num:num->int)9) (a:int))
   ((int_of_num:num->int)7)) /\
   (int_lt:int->int->bool) ((int_of_num:num->int)0)
   ((int_add:int->int->int)
    ((int_mul:int->int->int) ((int_of_num:num->int)9) (a:int))
   ((int_of_num:num->int)1)) /\
   (int_of_num:num->int)0 =
   (int_add:int->int->int)
   ((int_mul:int->int->int) ((int_of_num:num->int)6) (a:int))
   ((int_of_num:num->int)7) /\
   ((int_of_num:num->int)0 =
    (int_add:int->int->int)
    ((int_mul:int->int->int)
     ((int_neg:int->int) ((int_of_num:num->int)3))
    (a:int))
    ((int_of_num:num->int)7) \/
    (int_of_num:num->int)0 =
    (int_add:int->int->int)
    ((int_mul:int->int->int) ((int_of_num:num->int)5) (a:int))
    ((int_of_num:num->int)9)) \/
   (int_divides:int->int->bool) ((int_of_num:num->int)6)
   ((int_add:int->int->int)
    ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int))
   ((int_of_num:num->int)4)) /\
   (int_lt:int->int->bool) ((int_of_num:num->int)0)
   ((int_add:int->int->int)
    ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int))
   ((int_neg:int->int) ((int_of_num:num->int)2))) /\
   (int_of_num:num->int)0 =
   (int_add:int->int->int)
   ((int_mul:int->int->int)
    ((int_neg:int->int) ((int_of_num:num->int)6))
   (a:int))
   ((int_of_num:num->int)1) /\
   ((int_of_num:num->int)0 =
    (int_add:int->int->int)
    ((int_mul:int->int->int)
     ((int_neg:int->int) ((int_of_num:num->int)9))
    (a:int))
    ((int_of_num:num->int)4) \/
    (int_of_num:num->int)0 =
    (int_add:int->int->int)
    ((int_mul:int->int->int)
     ((int_neg:int->int) ((int_of_num:num->int)1))
    (a:int))
    ((int_of_num:num->int)6))) \/
  ((int_of_num:num->int)0 =
   (int_add:int->int->int)
   ((int_mul:int->int->int)
    ((int_neg:int->int) ((int_of_num:num->int)3))
   (a:int))
   ((int_of_num:num->int)12) \/
   (int_of_num:num->int)0 =
   (int_add:int->int->int)
   ((int_mul:int->int->int)
    ((int_neg:int->int) ((int_of_num:num->int)9))
   (a:int))
   ((int_of_num:num->int)9)) /\
  ((int_of_num:num->int)0 =
   (int_add:int->int->int)
   ((int_mul:int->int->int)
    ((int_neg:int->int) ((int_of_num:num->int)12))
   (a:int))
   ((int_of_num:num->int)12) \/
   (int_of_num:num->int)0 =
   (int_add:int->int->int)
   ((int_mul:int->int->int)
    ((int_neg:int->int) ((int_of_num:num->int)4))
   (a:int))
   ((int_of_num:num->int)14)) \/
  (int_divides:int->int->bool) ((int_of_num:num->int)6)
  ((int_add:int->int->int)
   ((int_mul:int->int->int) ((int_of_num:num->int)4) (a:int))
  ((int_of_num:num->int)3)) /\
  (int_lt:int->int->bool) ((int_of_num:num->int)0)
  ((int_add:int->int->int)
   ((int_mul:int->int->int) ((int_of_num:num->int)4) (a:int))
  ((int_neg:int->int) ((int_of_num:num->int)3))) /\
  ((int_of_num:num->int)0 =
   (int_add:int->int->int) (a:int) ((int_of_num:num->int)3) \/
   (int_of_num:num->int)0 =
   (int_mul:int->int->int)
   ((int_neg:int->int) ((int_of_num:num->int)5))
   (a:int)) /\
  (int_of_num:num->int)0 =
  (int_add:int->int->int)
  ((int_mul:int->int->int)
   ((int_neg:int->int) ((int_of_num:num->int)8))
  (a:int))
  ((int_of_num:num->int)3) \/
  (int_divides:int->int->bool) ((int_of_num:num->int)6)
  ((int_add:int->int->int)
   ((int_mul:int->int->int) ((int_of_num:num->int)12) (a:int))
  ((int_of_num:num->int)5)) /\
  (int_lt:int->int->bool) ((int_of_num:num->int)0)
  ((int_add:int->int->int)
   ((int_mul:int->int->int) ((int_of_num:num->int)12) (a:int))
  ((int_neg:int->int) ((int_of_num:num->int)1))) /\
  ((int_of_num:num->int)0 =
   (int_add:int->int->int)
   ((int_mul:int->int->int) ((int_of_num:num->int)9) (a:int))
   ((int_of_num:num->int)5) \/
   (int_of_num:num->int)0 =
   (int_add:int->int->int)
   ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int))
   ((int_of_num:num->int)2)) /\
  (int_of_num:num->int)0 =
  (int_add:int->int->int)
  ((int_mul:int->int->int) ((int_of_num:num->int)8) (a:int))
  ((int_of_num:num->int)7) \/
  (int_divides:int->int->bool) ((int_of_num:num->int)6)
  ((int_add:int->int->int)
   ((int_mul:int->int->int) ((int_of_num:num->int)9) (a:int))
  ((int_of_num:num->int)8)) /\
  (int_lt:int->int->bool) ((int_of_num:num->int)0)
  ((int_add:int->int->int)
   ((int_mul:int->int->int) ((int_of_num:num->int)9) (a:int))
  ((int_of_num:num->int)2)) /\
  (int_of_num:num->int)0 =
  (int_add:int->int->int)
  ((int_mul:int->int->int) ((int_of_num:num->int)6) (a:int))
  ((int_of_num:num->int)8) /\
  ((int_of_num:num->int)0 =
   (int_add:int->int->int)
   ((int_mul:int->int->int)
    ((int_neg:int->int) ((int_of_num:num->int)3))
   (a:int))
   ((int_of_num:num->int)8) \/
   (int_of_num:num->int)0 =
   (int_add:int->int->int)
   ((int_mul:int->int->int) ((int_of_num:num->int)5) (a:int))
   ((int_of_num:num->int)10)) \/
  (int_divides:int->int->bool) ((int_of_num:num->int)6)
  ((int_add:int->int->int)
   ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int))
  ((int_of_num:num->int)5)) /\
  (int_lt:int->int->bool) ((int_of_num:num->int)0)
  ((int_add:int->int->int)
   ((int_mul:int->int->int) ((int_of_num:num->int)3) (a:int))
  ((int_neg:int->int) ((int_of_num:num->int)1))) /\
  (int_of_num:num->int)0 =
  (int_add:int->int->int)
  ((int_mul:int->int->int)
   ((int_neg:int->int) ((int_of_num:num->int)6))
  (a:int))
  ((int_of_num:num->int)2) /\
  ((int_of_num:num->int)0 =
   (int_add:int->int->int)
   ((int_mul:int->int->int)
    ((int_neg:int->int) ((int_of_num:num->int)9))
   (a:int))
   ((int_of_num:num->int)5) \/
   (int_of_num:num->int)0 =
   (int_add:int->int->int)
   ((int_mul:int->int->int)
    ((int_neg:int->int) ((int_of_num:num->int)1))
   (a:int))
   ((int_of_num:num->int)7)))) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "?b. a > &1 /\\ b > &1 /\\\n      ((&2 * b = a) \\/ (&2 * b = &3 * a + &1)) /\\\n      ((&2 * a = b) \\/ (&2 * a = &3 * b + &1))"));
|miz});;

(*************** These seem to take a long time

time COOPER_CONV
 `?a b. a > &1 /\ b > &1 /\
             ((&2 * b = a) \/ (&2 * b = &3 * a + &1)) /\
             ((&2 * a = b) \/ (&2 * a = &3 * b + &1))`;;

let fm = (dnf ** parse)
 `((2 * b = a) \/ (2 * b = &3 * a + 1)) /\
  ((2 * c = b) \/ (2 * c = &3 * b + 1)) /\
  ((2 * d = c) \/ (2 * d = &3 * c + 1)) /\
  ((2 * e = d) \/ (2 * e = &3 * d + 1)) /\
  ((2 * f = e) \/ (2 * f = &3 * e + 1)) /\
  (f = a)`;;

let fms =
  map (itlist (fun x p -> Exists(x,And(Atom(R(`>`,[Var x; Fn(`1`,[])])),p)))
              [`b`; `c`; `d`; `e`; `f`])
      (disjuncts fm);;

let fm = el &15 fms;;
integer_qelim fm;;

******************)

(* ------------------------------------------------------------------------- *)
(* More old examples.                                                        *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1472:0:__miz3_expression_1472_0:0" {miz|parameter y z be int;
(?(x:int).
     (int_lt:int->int->bool)
     ((int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)5) (x:int))
     ((int_add:int->int->int) (x:int) (x:int)))
     (x:int) \/
     (y:int) = (int_sub:int->int->int) ((int_of_num:num->int)7) (x:int) /\
     (int_lt:int->int->bool)
     ((int_add:int->int->int) ((int_of_num:num->int)33) (z:int))
     (x:int) /\
     (int_le:int->int->bool)
     ((int_add:int->int->int) (x:int) ((int_of_num:num->int)1))
     ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int)) \/
     (int_divides:int->int->bool) ((int_of_num:num->int)3)
     ((int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)4) (x:int))
     (z:int)) /\
     (int_add:int->int->int) (x:int)
     ((int_add:int->int->int) (y:int) (z:int)) =
     (int_mul:int->int->int) ((int_of_num:num->int)7) (z:int)) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "?x. &5 * x + x + x < x \\/\n      (y = &7 - x) /\\ &33 + z < x /\\ x + &1 <= &2 * y \\/\n      &3 divides &4 * x + z /\\ (x + y + z = &7 * z)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1477:0:__miz3_expression_1477_0:0" {miz|parameter y z be int;
(?(x:int).
     (int_lt:int->int->bool)
     ((int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)5) (x:int))
     ((int_add:int->int->int) (x:int) (x:int)))
     (x:int) \/
     (y:int) = (int_sub:int->int->int) ((int_of_num:num->int)7) (x:int) /\
     (int_lt:int->int->bool)
     ((int_add:int->int->int) ((int_of_num:num->int)33) (z:int))
     (x:int) /\
     (int_le:int->int->bool)
     ((int_add:int->int->int) (x:int) ((int_of_num:num->int)1))
     ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int)) \/
     (int_divides:int->int->bool) ((int_of_num:num->int)3)
     ((int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)4) (x:int))
     (z:int)) /\
     (int_add:int->int->int) (x:int)
     ((int_add:int->int->int) (y:int) (z:int)) =
     (int_mul:int->int->int) ((int_of_num:num->int)7) (z:int)) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "?x. &5 * x + x + x < x \\/\n      (y = &7 - x) /\\\n      &33 + z < x /\\\n      x + &1 <= &2 * y \\/\n      &3 divides (&4 * x + z) /\\\n      (x + y + z = &7 * z)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1485:0:__miz3_expression_1485_0:0" {miz|parameter y z be int;
(?(x:int).
     (int_lt:int->int->bool)
     ((int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)5) (x:int))
     ((int_add:int->int->int) (x:int) (x:int)))
     (x:int) \/
     (y:int) = (int_sub:int->int->int) ((int_of_num:num->int)7) (x:int) /\
     (int_lt:int->int->bool)
     ((int_add:int->int->int) ((int_of_num:num->int)33) (z:int))
     (x:int) /\
     (int_le:int->int->bool)
     ((int_add:int->int->int) (x:int) ((int_of_num:num->int)1))
     ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int)) \/
     (int_divides:int->int->bool) ((int_of_num:num->int)3)
     ((int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)4) (x:int))
     (z:int)) /\
     (int_add:int->int->int) (x:int)
     ((int_add:int->int->int) (y:int) (z:int)) =
     (int_mul:int->int->int) ((int_of_num:num->int)7) (z:int)) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "?x. &5 * x + x + x < x \\/\n      (y = &7 - x) /\\\n      &33 + z < x /\\\n      x + &1 <= &2 * y \\/\n      &3 divides (&4 * x + z) /\\\n      (x + y + z = &7 * z)"));
|miz});;

(**** This also seems very slow; one quantifier less maybe?

time COOPER_CONV
 `?z y x. &5 * x + x + x < x \/
          (y = &7 - x) /\
          &33 + z < x /\
          x + &1 <= &2 * y \/
          &3 divides (&4 * x + z) /\
          (x + y + z = &7 * z)`;;

time COOPER_CONV
 `?y x. &5 * x + x + x < x \/
        (y = &7 - x) /\
        &33 + z < x /\
        x + &1 <= &2 * y \/
        &3 divides (&4 * x + z) /\
        (x + y + z = &7 * z)`;;

*****)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1513:0:__miz3_expression_1513_0:0" {miz|parameter y z be int;
(?(x:int).
     (int_lt:int->int->bool)
     ((int_add:int->int->int) (x:int) ((int_of_num:num->int)1))
     ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int)) /\
     (int_divides:int->int->bool) ((int_of_num:num->int)3)
     ((int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)4) (x:int))
     (z:int)) /\
     (int_add:int->int->int)
     ((int_mul:int->int->int) ((int_of_num:num->int)6) (x:int))
     ((int_add:int->int->int) (y:int) (z:int)) =
     (int_mul:int->int->int) ((int_of_num:num->int)7) (z:int)) =
((int_divides:int->int->bool) ((int_of_num:num->int)12)
 ((int_add:int->int->int)
  ((int_mul:int->int->int)
   ((int_neg:int->int) ((int_of_num:num->int)2))
  (y:int))
 ((int_mul:int->int->int) ((int_of_num:num->int)12) (z:int))) /\
 (int_gt:int->int->bool) ((int_of_num:num->int)0)
 ((int_add:int->int->int)
  ((int_mul:int->int->int)
   ((int_neg:int->int) ((int_of_num:num->int)26))
  (y:int))
 ((int_add:int->int->int)
  ((int_mul:int->int->int) ((int_of_num:num->int)12) (z:int))
 ((int_of_num:num->int)12))) /\
 (int_divides:int->int->bool) ((int_of_num:num->int)9)
 ((int_add:int->int->int)
  ((int_mul:int->int->int)
   ((int_neg:int->int) ((int_of_num:num->int)2))
  (y:int))
 ((int_mul:int->int->int) ((int_of_num:num->int)15) (z:int)))) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "?x. x + &1 < &2 * y /\\\n          &3 divides (&4 * x + z) /\\\n          (&6 * x + y + z = &7 * z)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1518:0:__miz3_expression_1518_0:0" {miz|parameter y z be int;
(?(x:int).
     (int_lt:int->int->bool)
     ((int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)5) (x:int))
     ((int_add:int->int->int) (x:int) (x:int)))
     (x:int) \/
     (y:int) = (int_sub:int->int->int) ((int_of_num:num->int)7) (x:int) /\
     (int_lt:int->int->bool)
     ((int_add:int->int->int) ((int_of_num:num->int)33) (z:int))
     (x:int) /\
     (int_lt:int->int->bool)
     ((int_add:int->int->int) (x:int) ((int_of_num:num->int)1))
     ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int)) \/
     (int_divides:int->int->bool) ((int_of_num:num->int)3)
     ((int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)4) (x:int))
     (z:int)) /\
     (int_add:int->int->int) (x:int)
     ((int_add:int->int->int) (y:int) (z:int)) =
     (int_mul:int->int->int) ((int_of_num:num->int)7) (z:int)) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "?x. &5 * x + x + x < x \\/\n          (y = &7 - x) /\\\n          &33 + z < x /\\\n          x + &1 < &2 * y \\/\n          &3 divides (&4 * x + z) /\\\n          (x + y + z = &7 * z)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Stamp problem.                                                            *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1530:0:__miz3_expression_1530_0:0" {miz|(!(x:int).
     (int_ge:int->int->bool) (x:int) ((int_of_num:num->int)8)
     ==> (?(u:int) (v:int).
              (int_ge:int->int->bool) (u:int) ((int_of_num:num->int)0) /\
              (int_ge:int->int->bool) (v:int) ((int_of_num:num->int)0) /\
              (x:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) ((int_of_num:num->int)3)
              (u:int))
              ((int_mul:int->int->int) ((int_of_num:num->int)5)
              (v:int)))) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!x. x >= &8 ==> ?u v. u >= &0 /\\ v >= &0 /\\\n                                         (x = &3 * u + &5 * v)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1533:0:__miz3_expression_1533_0:0" {miz|(!(x:int).
     (int_ge:int->int->bool) (x:int) ((int_of_num:num->int)10)
     ==> (?(u:int) (v:int).
              (int_ge:int->int->bool) (u:int) ((int_of_num:num->int)0) /\
              (int_ge:int->int->bool) (v:int) ((int_of_num:num->int)0) /\
              (x:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) ((int_of_num:num->int)3)
              (u:int))
              ((int_mul:int->int->int) ((int_of_num:num->int)7)
              (v:int)))) =
(F:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!x. x >= &10 ==> ?u v. u >= &0 /\\ v >= &0 /\\\n                                         (x = &3 * u + &7 * v)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1536:0:__miz3_expression_1536_0:0" {miz|(!(x:int).
     (int_ge:int->int->bool) (x:int) ((int_of_num:num->int)30)
     ==> (?(u:int) (v:int).
              (int_ge:int->int->bool) (u:int) ((int_of_num:num->int)0) /\
              (int_ge:int->int->bool) (v:int) ((int_of_num:num->int)0) /\
              (x:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) ((int_of_num:num->int)3)
              (u:int))
              ((int_mul:int->int->int) ((int_of_num:num->int)7)
              (v:int)))) =
(T:bool) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!x. x >= &30 ==> ?u v. u >= &0 /\\ v >= &0 /\\\n                                         (x = &3 * u + &7 * v)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Decision procedures in the style of INT_ARITH and ARITH_RULE.             *)
(*                                                                           *)
(* Really I should locate the free alien subterms.                           *)
(* ------------------------------------------------------------------------- *)

let INT_COOPER tm =
  let fvs = frees tm in
  let tm' = list_mk_forall(fvs,tm) in
  SPECL fvs (EQT_ELIM(COOPER_CONV tm'));;

let COOPER_RULE tm =
  let fvs = frees tm in
  let tm' = list_mk_forall(fvs,tm) in
  let th = (NUM_TO_INT_CONV THENC COOPER_CONV) tm' in
  SPECL fvs (EQT_ELIM th);;

(* ------------------------------------------------------------------------- *)
(* Examples.                                                                 *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1560:0:__miz3_expression_1560_0:0" {miz|parameter x be int;
(int_lt:int->int->bool) ((int_abs:int->int) (x:int))
((int_of_num:num->int)1)
==> (x:int) = (int_of_num:num->int)0 [1] by ACCEPT_TAC (time INT_COOPER (parse_term "abs(x) < &1 ==> (x = &0)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1562:0:__miz3_expression_1562_0:0" {miz|parameter n be num;
(ODD:num->bool) (n:num) ==> 2 * (n:num) DIV 2 < (n:num) [1] by ACCEPT_TAC (time COOPER_RULE (parse_term "ODD n ==> 2 * n DIV 2 < n"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1564:0:__miz3_expression_1564_0:0" {miz|!(n:num). (EVEN:num->bool) (n:num) ==> 2 * (n:num) DIV 2 = (n:num) [1] by ACCEPT_TAC (time COOPER_RULE (parse_term "!n. EVEN(n) ==> (2 * n DIV 2 = n)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1566:0:__miz3_expression_1566_0:0" {miz|!(n:num). (ODD:num->bool) (n:num) = (2 * (n:num) DIV 2 < (n:num)) [1] by ACCEPT_TAC (time COOPER_RULE (parse_term "!n. ODD n <=> 2 * n DIV 2 < n"));
|miz});;

(**** This seems quite slow (maybe not very) as well
time COOPER_RULE `n DIV 3 <= n DIV 2`;;
 ****)

(*** This one too?
time COOPER_RULE `!x. ?y. if EVEN x then x = 2 * y else x = 2 * (y - 1) + 1`;;
 ***)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1576:0:__miz3_expression_1576_0:0" {miz|!(n:num).
    (n:num) >= 8
    ==> (?(a:num) (b:num). (n:num) = 3 * (a:num) + 5 * (b:num)) [1] by ACCEPT_TAC (time COOPER_RULE (parse_term "!n. n >= 8 ==> ?a b. n = 3 * a + 5 * b"));
|miz});;

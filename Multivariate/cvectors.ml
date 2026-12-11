(* ========================================================================= *)
(* A library for vectors of complex numbers.                                 *)
(* Much inspired from HOL-Light real vector library <"vectors.ml">.          *)
(*                                                                           *)
(*            (c) Copyright, Sanaz Khan Afshar & Vincent Aravantinos 2011-13 *)
(*                           Hardware Verification Group,                    *)
(*                           Concordia University                            *)
(*                                                                           *)
(*                Contact:   <s_khanaf@encs.concordia.ca>                    *)
(*                           <vincent.aravantinos@fortiss.org>               *)
(*                                                                           *)
(* Acknowledgements:                                                         *)
(* - Harsh Singhal: n-dimensional dot product, utility theorems              *)
(*                                                                           *)
(* Updated for the latest version of HOL Light (JULY 2014)                   *)
(*                                                                           *)
(*            Distributed under the same license as HOL Light.               *)
(* ========================================================================= *)

needs "Multivariate/complexes.ml";;
needs "Multivariate/cross.ml";;

(* ========================================================================= *)
(* ADDITIONS TO THE BASE LIBRARY                                             *)
(* ========================================================================= *)

  (* ----------------------------------------------------------------------- *)
  (* Additional tacticals                                                    *)
  (* ----------------------------------------------------------------------- *)


let SINGLE f x = f [x];;

let distrib fs x = map (fun f -> f x) fs;;

let DISTRIB ttacs x = EVERY (distrib ttacs x);;

let REWRITE_TACS = MAP_EVERY (SINGLE REWRITE_TAC);;

let GCONJUNCTS thm = map GEN_ALL (CONJUNCTS (SPEC_ALL thm));;

  (* ----------------------------------------------------------------------- *)
  (* Additions to the vectors library                                        *)
  (* ----------------------------------------------------------------------- *)

let COMPONENT_LE_NORM_ALT = Miz3_inline.prove
  (`!x:real^N i. 1 <= i /\ i <= dimindex (:N) ==> x$i <= norm x`,
  ("@binding:Multivariate/cvectors.ml:46:4:COMPONENT_LE_NORM_ALT:0", {miz|!(x:real^N) i. (1 <= i /\ i <= dimindex (:N) ==> x$i <= norm x) by MESON_TAC [REAL_ABS_LE; COMPONENT_LE_NORM; REAL_LE_TRANS];
|miz}));;

  (* ----------------------------------------------------------------------- *)
  (* Additions to the library of complex numbers                             *)
  (* ----------------------------------------------------------------------- *)

(* Lemmas *)
let RE_IM_NORM = Miz3_inline.prove
  (`!x. Re x <= norm x /\ Im x <= norm x /\ abs(Re x) <= norm x
  /\ abs(Im x) <= norm x`,
  ("@binding:Multivariate/cvectors.ml:55:4:RE_IM_NORM:0", {miz|!x. (Re x <= norm x /\
Im x <= norm x /\
abs (Re x) <= norm x /\
abs (Im x) <= norm x)
proof
  forall x.
      x$1 <= (norm :real^2->real) x /\
      x$2 <= (norm :real^2->real) x /\
      abs (x$1) <= (norm :real^2->real) x /\
      abs (x$2) <= (norm :real^2->real) x [sufficient]
  proof
    let x be real^2;
    x$1 <= norm x [branch] by orelse_
      (then_
         (then_ (MATCH_MP_TAC COMPONENT_LE_NORM_ALT) (REWRITE_TAC [DIMINDEX_2]))
         ARITH_TAC) (SIMP_TAC [COMPONENT_LE_NORM]);
    x$2 <= norm x [branch2] by orelse_
      (then_
         (then_ (MATCH_MP_TAC COMPONENT_LE_NORM_ALT) (REWRITE_TAC [DIMINDEX_2]))
         ARITH_TAC) (SIMP_TAC [COMPONENT_LE_NORM]);
    abs (x$1) <= norm x [branch3] by orelse_
      (then_
         (then_ (MATCH_MP_TAC COMPONENT_LE_NORM_ALT) (REWRITE_TAC [DIMINDEX_2]))
         ARITH_TAC) (SIMP_TAC [COMPONENT_LE_NORM]);
    abs (x$2) <= norm x [branch4] by orelse_
      (then_
         (then_ (MATCH_MP_TAC COMPONENT_LE_NORM_ALT) (REWRITE_TAC [DIMINDEX_2]))
         ARITH_TAC) (SIMP_TAC [COMPONENT_LE_NORM]);
  qed by REPEAT CONJ_TAC, branch, branch2, branch3, branch4;
qed by REWRITE_TAC [RE_DEF; IM_DEF], sufficient;
|miz}));;

let [RE_NORM;IM_NORM;ABS_RE_NORM;ABS_IM_NORM] = [(Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:62:5:RE_NORM:0" {miz|!(x:real^2).
    (real_le:real->real->bool) ((Re:real^2->real) (x:real^2))
    ((vector_norm:real^2->real) (x:real^2)) [1] by exec_tactic "ACCEPT_TAC (List.nth (GCONJUNCTS RE_IM_NORM) 0)";
|miz});(Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:62:13:IM_NORM:0" {miz|!(x:real^2).
    (real_le:real->real->bool) ((Im:real^2->real) (x:real^2))
    ((vector_norm:real^2->real) (x:real^2)) [1] by exec_tactic "ACCEPT_TAC (List.nth (GCONJUNCTS RE_IM_NORM) 1)";
|miz});(Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:62:21:ABS_RE_NORM:0" {miz|!(x:real^2).
    (real_le:real->real->bool)
    ((real_abs:real->real) ((Re:real^2->real) (x:real^2)))
    ((vector_norm:real^2->real) (x:real^2)) [1] by exec_tactic "ACCEPT_TAC (List.nth (GCONJUNCTS RE_IM_NORM) 2)";
|miz});(Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:62:33:ABS_IM_NORM:0" {miz|!(x:real^2).
    (real_le:real->real->bool)
    ((real_abs:real->real) ((Im:real^2->real) (x:real^2)))
    ((vector_norm:real^2->real) (x:real^2)) [1] by exec_tactic "ACCEPT_TAC (List.nth (GCONJUNCTS RE_IM_NORM) 3)";
|miz})];;

let NORM_RE = Miz3_inline.prove
  (`!x. &0 <= norm x + Re x /\ &0 <= norm x - Re x`,
  ("@binding:Multivariate/cvectors.ml:64:4:NORM_RE:0", {miz|forall x. &0 <= norm x + Re x /\ &0 <= norm x - Re x
proof
  let x be real^2;
qed by (MP_TAC (SPEC_ALL ABS_RE_NORM) THEN REAL_ARITH_TAC);
|miz}));;

let [NORM_RE_ADD;NORM_RE_SUB] = [(Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:68:5:NORM_RE_ADD:0" {miz|!(x:real^2).
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_add:real->real->real)
     ((vector_norm:real^2->real) (x:real^2))
    ((Re:real^2->real) (x:real^2))) [1] by exec_tactic "ACCEPT_TAC (List.nth (GCONJUNCTS NORM_RE) 0)";
|miz});(Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:68:17:NORM_RE_SUB:0" {miz|!(x:real^2).
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_sub:real->real->real)
     ((vector_norm:real^2->real) (x:real^2))
    ((Re:real^2->real) (x:real^2))) [1] by exec_tactic "ACCEPT_TAC (List.nth (GCONJUNCTS NORM_RE) 1)";
|miz})];;

let NORM2_ADD_REAL = Miz3_inline.prove
  (`!x y.
    real x /\ real y ==> norm (x + ii * y) pow 2 = norm x pow 2 + norm y pow 2`,
  ("@binding:Multivariate/cvectors.ml:70:4:NORM2_ADD_REAL:0", {miz|forall x y.
    real x /\ real y
    ==> norm (x + ii * y) pow 2 = norm x pow 2 + norm y pow 2 by SIMP_TAC
  [real;
  complex_norm;
  RE_ADD;
  IM_ADD;
  RE_MUL_II;
  IM_MUL_II;
  REAL_NEG_0;
  REAL_ADD_LID;
  REAL_ADD_RID;
  REAL_POW_ZERO;
  ARITH_RULE `~(2=0)`;
  REAL_LE_POW_2;
  SQRT_POW_2;
  REAL_LE_ADD];
|miz}));;

let COMPLEX_EQ_RCANCEL_IMP = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:77:4:COMPLEX_EQ_RCANCEL_IMP:0" {miz|forall x y z. x * z = y * z /\ ~(x = y) ==> z = Cx (&0) by GEN_ALL
  (MATCH_MP (MESON [] `(p <=> r \/ q) ==> (p /\ ~r ==> q) `)
     (SPEC_ALL COMPLEX_EQ_MUL_RCANCEL));
|miz});;

let COMPLEX_BALANCE_DIV_MUL = Miz3_inline.prove
  (`!x y z t. ~(z=Cx(&0)) ==> (x = y/z * t <=> x*z = y * t)`,
  ("@binding:Multivariate/cvectors.ml:80:4:COMPLEX_BALANCE_DIV_MUL:0", {miz|forall x y z t. ~(z = Cx (&0)) ==> (x = y / z * t <=> x * z = y * t) by CONV_TAC COMPLEX_FIELD;
|miz}));;

let CSQRT_MUL_LCX_LT = Miz3_inline.prove
  (`!x y. &0 < x ==> csqrt(Cx x * y) = Cx(sqrt x) * csqrt y`,
  ("@binding:Multivariate/cvectors.ml:91:4:CSQRT_MUL_LCX_LT:0", {miz|!(x:real) (y:real^2).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (csqrt:real^2->real^2)
        ((complex_mul:real^2->real^2->real^2)
         ((Cx:real->real^2) (x:real))
        (y:real^2)) =
        (complex_mul:real^2->real^2->real^2)
        ((Cx:real->real^2) ((sqrt:real->real) (x:real)))
        ((csqrt:real^2->real^2) (y:real^2)) [1]
proof
  !(x:real) (y:real^2).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (if (real_mul:real->real->real) (x:real)
              ((Im:real^2->real) (y:real^2)) =
              (real_of_num:num->real)0
           then if (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_mul:real->real->real) (x:real)
                   ((Re:real^2->real) (y:real^2)))
                then (complex:real#real->real^2)
                     ((sqrt:real->real)
                      ((real_mul:real->real->real) (x:real)
                      ((Re:real^2->real) (y:real^2))),
                      (real_of_num:num->real)0)
                else (complex:real#real->real^2)
                     ((real_of_num:num->real)0,
                      (sqrt:real->real)
                      ((real_neg:real->real)
                      ((real_mul:real->real->real) (x:real)
                      ((Re:real^2->real) (y:real^2)))))
           else (complex:real#real->real^2)
                ((sqrt:real->real)
                 ((real_div:real->real->real)
                  ((real_add:real->real->real)
                   ((vector_norm:real^2->real)
                   ((complex:real#real->real^2)
                   ((real_mul:real->real->real) (x:real)
                    ((Re:real^2->real) (y:real^2)),
                    (real_mul:real->real->real) (x:real)
                    ((Im:real^2->real) (y:real^2)))))
                  ((real_mul:real->real->real) (x:real)
                  ((Re:real^2->real) (y:real^2))))
                 ((real_of_num:num->real)2)),
                 (real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_mul:real->real->real) (x:real)
                  ((Im:real^2->real) (y:real^2)))
                 ((real_abs:real->real)
                 ((real_mul:real->real->real) (x:real)
                 ((Im:real^2->real) (y:real^2)))))
                 ((sqrt:real->real)
                 ((real_div:real->real->real)
                  ((real_sub:real->real->real)
                   ((vector_norm:real^2->real)
                   ((complex:real#real->real^2)
                   ((real_mul:real->real->real) (x:real)
                    ((Re:real^2->real) (y:real^2)),
                    (real_mul:real->real->real) (x:real)
                    ((Im:real^2->real) (y:real^2)))))
                  ((real_mul:real->real->real) (x:real)
                  ((Re:real^2->real) (y:real^2))))
                 ((real_of_num:num->real)2))))) =
          (complex:real#real->real^2)
          ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((Re:real^2->real)
           (if (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
            then if (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((Re:real^2->real) (y:real^2))
                 then (complex:real#real->real^2)
                      ((sqrt:real->real) ((Re:real^2->real) (y:real^2)),
                       (real_of_num:num->real)0)
                 else (complex:real#real->real^2)
                      ((real_of_num:num->real)0,
                       (sqrt:real->real)
                       ((real_neg:real->real)
                       ((Re:real^2->real) (y:real^2))))
            else (complex:real#real->real^2)
                 ((sqrt:real->real)
                  ((real_div:real->real->real)
                   ((real_add:real->real->real)
                    ((vector_norm:real^2->real) (y:real^2))
                   ((Re:real^2->real) (y:real^2)))
                  ((real_of_num:num->real)2)),
                  (real_mul:real->real->real)
                  ((real_div:real->real->real)
                   ((Im:real^2->real) (y:real^2))
                  ((real_abs:real->real)
                  ((Im:real^2->real) (y:real^2))))
                  ((sqrt:real->real)
                  ((real_div:real->real->real)
                   ((real_sub:real->real->real)
                    ((vector_norm:real^2->real) (y:real^2))
                   ((Re:real^2->real) (y:real^2)))
                  ((real_of_num:num->real)2)))))),
           (real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((Im:real^2->real)
           (if (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
            then if (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((Re:real^2->real) (y:real^2))
                 then (complex:real#real->real^2)
                      ((sqrt:real->real) ((Re:real^2->real) (y:real^2)),
                       (real_of_num:num->real)0)
                 else (complex:real#real->real^2)
                      ((real_of_num:num->real)0,
                       (sqrt:real->real)
                       ((real_neg:real->real)
                       ((Re:real^2->real) (y:real^2))))
            else (complex:real#real->real^2)
                 ((sqrt:real->real)
                  ((real_div:real->real->real)
                   ((real_add:real->real->real)
                    ((vector_norm:real^2->real) (y:real^2))
                   ((Re:real^2->real) (y:real^2)))
                  ((real_of_num:num->real)2)),
                  (real_mul:real->real->real)
                  ((real_div:real->real->real)
                   ((Im:real^2->real) (y:real^2))
                  ((real_abs:real->real)
                  ((Im:real^2->real) (y:real^2))))
                  ((sqrt:real->real)
                  ((real_div:real->real->real)
                   ((real_sub:real->real->real)
                    ((vector_norm:real^2->real) (y:real^2))
                   ((Re:real^2->real) (y:real^2)))
                  ((real_of_num:num->real)2))))))) [2]
  proof
    let x be real;
    let y be real^2;
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [3];
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((Re:real^2->real) (y:real^2))
    ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2)))
    ==> (real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)) =
    (real_of_num:num->real)0
    ==> (complex:real#real->real^2)
    ((sqrt:real->real)
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2))),
    (real_of_num:num->real)0) =
    (complex:real#real->real^2)
    ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
    ((Re:real^2->real)
    ((complex:real#real->real^2)
    ((sqrt:real->real) ((Re:real^2->real) (y:real^2)),
    (real_of_num:num->real)0))),
    (real_mul:real->real->real) ((sqrt:real->real) (x:real))
    ((Im:real^2->real)
    ((complex:real#real->real^2)
    ((sqrt:real->real) ((Re:real^2->real) (y:real^2)),
    (real_of_num:num->real)0)))) [4]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((Re:real^2->real) (y:real^2)) [5];
      assume (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0 [6];
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((real_mul:real->real->real) (x:real)
             ((Re:real^2->real) (y:real^2))) [7];
      assume (real_mul:real->real->real) (x:real)
             ((Im:real^2->real) (y:real^2)) =
             (real_of_num:num->real)0 [8];
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (complex:real#real->real^2)
          ((sqrt:real->real)
           ((real_mul:real->real->real) (x:real)
           ((Re:real^2->real) (y:real^2))),
           (real_of_num:num->real)0) =
          (complex:real#real->real^2)
          ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((Re:real^2->real)
           ((complex:real#real->real^2)
           ((sqrt:real->real) ((Re:real^2->real) (y:real^2)),
            (real_of_num:num->real)0))),
           (real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((Im:real^2->real)
           ((complex:real#real->real^2)
           ((sqrt:real->real) ((Re:real^2->real) (y:real^2)),
            (real_of_num:num->real)0)))) [9]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (x:real) [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [IM; RE; REAL_MUL_RZERO; SQRT_MUL]),3,8,7,6,5,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP REAL_LT_IMP_LE))),3,8,7,6,5,9;
    ~(real_le:real->real->bool) ((real_of_num:num->real)0)
    ((Re:real^2->real) (y:real^2))
    ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2)))
    ==> (real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)) =
    (real_of_num:num->real)0
    ==> (complex:real#real->real^2)
    ((sqrt:real->real)
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2))),
    (real_of_num:num->real)0) =
    (complex:real#real->real^2)
    ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
    ((Re:real^2->real)
    ((complex:real#real->real^2)
    ((real_of_num:num->real)0,
    (sqrt:real->real)
    ((real_neg:real->real) ((Re:real^2->real) (y:real^2)))))),
    (real_mul:real->real->real) ((sqrt:real->real) (x:real))
    ((Im:real^2->real)
    ((complex:real#real->real^2)
    ((real_of_num:num->real)0,
    (sqrt:real->real)
    ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))))) [11]
    proof
      assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
              ((Re:real^2->real) (y:real^2)) [12];
      assume (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0 [13];
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((real_mul:real->real->real) (x:real)
             ((Re:real^2->real) (y:real^2))) [14];
      assume (real_mul:real->real->real) (x:real)
             ((Im:real^2->real) (y:real^2)) =
             (real_of_num:num->real)0 [15];
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (complex:real#real->real^2)
          ((sqrt:real->real)
           ((real_mul:real->real->real) (x:real)
           ((Re:real^2->real) (y:real^2))),
           (real_of_num:num->real)0) =
          (complex:real#real->real^2)
          ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((Re:real^2->real)
           ((complex:real#real->real^2)
           ((real_of_num:num->real)0,
            (sqrt:real->real)
            ((real_neg:real->real) ((Re:real^2->real) (y:real^2)))))),
           (real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((Im:real^2->real)
           ((complex:real#real->real^2)
           ((real_of_num:num->real)0,
            (sqrt:real->real)
            ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))))) [16]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (x:real) [17];
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             ((Re:real^2->real) (y:real^2))
        ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> (x:real) = (real_of_num:num->real)0
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real) ((Re:real^2->real) (y:real^2))),
             (real_of_num:num->real)0) =
            (complex:real#real->real^2)
            ((real_of_num:num->real)0,
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) [18]
        proof
          assume (real_le:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) [19];
          assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((Re:real^2->real) (y:real^2)) [20];
          assume (Im:real^2->real) (y:real^2) =
                 (real_of_num:num->real)0 [21];
          assume (x:real) = (real_of_num:num->real)0 [22];
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) [23];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [SQRT_0; REAL_MUL_LZERO; REAL_MUL_RZERO]),23,22,21,20,19;
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             ((Re:real^2->real) (y:real^2))
        ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> (Re:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> (x:real) = (real_of_num:num->real)0
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real) ((Re:real^2->real) (y:real^2))),
             (real_of_num:num->real)0) =
            (complex:real#real->real^2)
            ((real_of_num:num->real)0,
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) [24]
        proof
          assume (real_le:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) [25];
          assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((Re:real^2->real) (y:real^2)) [26];
          assume (Im:real^2->real) (y:real^2) =
                 (real_of_num:num->real)0 [27];
          assume (Re:real^2->real) (y:real^2) =
                 (real_of_num:num->real)0 [28];
          assume (x:real) = (real_of_num:num->real)0 [29];
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) [30];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [SQRT_0; REAL_MUL_LZERO; REAL_MUL_RZERO]),30,29,28,27,26,25;
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             ((Re:real^2->real) (y:real^2))
        ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((Re:real^2->real) (y:real^2))
        ==> (x:real) = (real_of_num:num->real)0
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real) ((Re:real^2->real) (y:real^2))),
             (real_of_num:num->real)0) =
            (complex:real#real->real^2)
            ((real_of_num:num->real)0,
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) [31]
        proof
          assume (real_le:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) [32];
          assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((Re:real^2->real) (y:real^2)) [33];
          assume (Im:real^2->real) (y:real^2) =
                 (real_of_num:num->real)0 [34];
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((Re:real^2->real) (y:real^2)) [35];
          assume (x:real) = (real_of_num:num->real)0 [36];
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) [37];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [SQRT_0; REAL_MUL_LZERO; REAL_MUL_RZERO]),37,36,35,34,33,32;
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             ((Re:real^2->real) (y:real^2))
        ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> (real_lt:real->real->bool) ((Re:real^2->real) (y:real^2))
            ((real_of_num:num->real)0)
        ==> (real_lt:real->real->bool) (x:real)
            ((real_of_num:num->real)0)
        ==> (x:real) = (real_of_num:num->real)0
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real) ((Re:real^2->real) (y:real^2))),
             (real_of_num:num->real)0) =
            (complex:real#real->real^2)
            ((real_of_num:num->real)0,
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) [38]
        proof
          assume (real_le:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) [39];
          assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((Re:real^2->real) (y:real^2)) [40];
          assume (Im:real^2->real) (y:real^2) =
                 (real_of_num:num->real)0 [41];
          assume (real_lt:real->real->bool)
                 ((Re:real^2->real) (y:real^2))
                 ((real_of_num:num->real)0) [42];
          assume (real_lt:real->real->bool) (x:real)
                 ((real_of_num:num->real)0) [43];
          assume (x:real) = (real_of_num:num->real)0 [44];
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) [45];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [SQRT_0; REAL_MUL_LZERO; REAL_MUL_RZERO]),45,44,43,42,41,40,39;
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             ((Re:real^2->real) (y:real^2))
        ==> (x:real) = (real_of_num:num->real)0
        ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real) ((Re:real^2->real) (y:real^2))),
             (real_of_num:num->real)0) =
            (complex:real#real->real^2)
            ((real_of_num:num->real)0,
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) [46]
        proof
          assume (real_le:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) [47];
          assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((Re:real^2->real) (y:real^2)) [48];
          assume (x:real) = (real_of_num:num->real)0 [49];
          assume (Im:real^2->real) (y:real^2) =
                 (real_of_num:num->real)0 [50];
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) [51];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [SQRT_0; REAL_MUL_LZERO; REAL_MUL_RZERO]),51,50,49,48,47;
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             ((Re:real^2->real) (y:real^2))
        ==> (Re:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real) ((Re:real^2->real) (y:real^2))),
             (real_of_num:num->real)0) =
            (complex:real#real->real^2)
            ((real_of_num:num->real)0,
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) [52]
        proof
          assume (real_le:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) [53];
          assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((Re:real^2->real) (y:real^2)) [54];
          assume (Re:real^2->real) (y:real^2) =
                 (real_of_num:num->real)0 [55];
          assume (Im:real^2->real) (y:real^2) =
                 (real_of_num:num->real)0 [56];
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) [57];
          (complex:real#real->real^2)
          ((real_of_num:num->real)0,(real_of_num:num->real)0) =
          (complex:real#real->real^2)
          ((real_of_num:num->real)0,
           (real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((sqrt:real->real)
           ((real_neg:real->real) ((real_of_num:num->real)0)))) [58]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SIMP_TAC [REAL_NEG_0; SQRT_0; REAL_MUL_RZERO]),57,56,55,54,53;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SQRT_0; REAL_MUL_LZERO; REAL_MUL_RZERO]),57,56,55,54,53,58;
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             ((Re:real^2->real) (y:real^2))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((Re:real^2->real) (y:real^2))
        ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real) ((Re:real^2->real) (y:real^2))),
             (real_of_num:num->real)0) =
            (complex:real#real->real^2)
            ((real_of_num:num->real)0,
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) [59]
        proof
          assume (real_le:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) [60];
          assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((Re:real^2->real) (y:real^2)) [61];
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((Re:real^2->real) (y:real^2)) [62];
          assume (Im:real^2->real) (y:real^2) =
                 (real_of_num:num->real)0 [63];
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) [64];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_ARITH (parse_term "~(x<y /\\ ~(x <=y))")]),64,63,62,61,60;
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             ((Re:real^2->real) (y:real^2))
        ==> (real_lt:real->real->bool) ((Re:real^2->real) (y:real^2))
            ((real_of_num:num->real)0)
        ==> (real_lt:real->real->bool) (x:real)
            ((real_of_num:num->real)0)
        ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real) ((Re:real^2->real) (y:real^2))),
             (real_of_num:num->real)0) =
            (complex:real#real->real^2)
            ((real_of_num:num->real)0,
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) [65]
        proof
          assume (real_le:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) [66];
          assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((Re:real^2->real) (y:real^2)) [67];
          assume (real_lt:real->real->bool)
                 ((Re:real^2->real) (y:real^2))
                 ((real_of_num:num->real)0) [68];
          assume (real_lt:real->real->bool) (x:real)
                 ((real_of_num:num->real)0) [69];
          assume (Im:real^2->real) (y:real^2) =
                 (real_of_num:num->real)0 [70];
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) [71];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_ARITH (parse_term "~(x<y /\\ y<x)")]),71,70,69,68,67,66;
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> (x:real) = (real_of_num:num->real)0 \/
            (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> (x:real) = (real_of_num:num->real)0 \/
            (Re:real^2->real) (y:real^2) = (real_of_num:num->real)0 \/
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real) /\
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((Re:real^2->real) (y:real^2)) \/
            (real_lt:real->real->bool) (x:real)
            ((real_of_num:num->real)0) /\
            (real_lt:real->real->bool) ((Re:real^2->real) (y:real^2))
            ((real_of_num:num->real)0)
        ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             ((Re:real^2->real) (y:real^2))
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real) ((Re:real^2->real) (y:real^2))),
             (real_of_num:num->real)0) =
            (complex:real#real->real^2)
            ((real_of_num:num->real)0,
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) [72]
          by MIZ3_HOL_BRANCHES [] 8 (REPEAT STRIP_TAC),18,24,31,38,46,52,59,65;
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> (real_mul:real->real->real) (x:real)
            ((Im:real^2->real) (y:real^2)) =
            (real_of_num:num->real)0
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2)))
        ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             ((Re:real^2->real) (y:real^2))
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real) ((Re:real^2->real) (y:real^2))),
             (real_of_num:num->real)0) =
            (complex:real#real->real^2)
            ((real_of_num:num->real)0,
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) [73]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ENTIRE; REAL_MUL_POS_LE]),72;
        (complex:real#real->real^2)
        ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
         ((sqrt:real->real) ((Re:real^2->real) (y:real^2))),
         (real_of_num:num->real)0) =
        (complex:real#real->real^2)
        ((real_of_num:num->real)0,
         (real_mul:real->real->real) ((sqrt:real->real) (x:real))
         ((sqrt:real->real)
         ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) [74]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),3,15,14,13,12,17,73;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IM; RE; REAL_MUL_RZERO; SQRT_MUL]),3,15,14,13,12,17,74;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP REAL_LT_IMP_LE))),3,15,14,13,12,16;
    ~((Im:real^2->real) (y:real^2) = (real_of_num:num->real)0)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2)))
    ==> (real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)) =
    (real_of_num:num->real)0
    ==> (complex:real#real->real^2)
    ((sqrt:real->real)
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2))),
    (real_of_num:num->real)0) =
    (complex:real#real->real^2)
    ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
    ((Re:real^2->real)
    ((complex:real#real->real^2)
    ((sqrt:real->real)
    ((real_div:real->real->real)
    ((real_add:real->real->real) ((vector_norm:real^2->real) (y:real^2))
    ((Re:real^2->real) (y:real^2)))
    ((real_of_num:num->real)2)),
    (real_mul:real->real->real)
    ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
    ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
    ((sqrt:real->real)
    ((real_div:real->real->real)
    ((real_sub:real->real->real) ((vector_norm:real^2->real) (y:real^2))
    ((Re:real^2->real) (y:real^2)))
    ((real_of_num:num->real)2)))))),
    (real_mul:real->real->real) ((sqrt:real->real) (x:real))
    ((Im:real^2->real)
    ((complex:real#real->real^2)
    ((sqrt:real->real)
    ((real_div:real->real->real)
    ((real_add:real->real->real) ((vector_norm:real^2->real) (y:real^2))
    ((Re:real^2->real) (y:real^2)))
    ((real_of_num:num->real)2)),
    (real_mul:real->real->real)
    ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
    ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
    ((sqrt:real->real)
    ((real_div:real->real->real)
    ((real_sub:real->real->real) ((vector_norm:real^2->real) (y:real^2))
    ((Re:real^2->real) (y:real^2)))
    ((real_of_num:num->real)2))))))) [75]
    proof
      assume ~((Im:real^2->real) (y:real^2) = (real_of_num:num->real)0) [76];
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((real_mul:real->real->real) (x:real)
             ((Re:real^2->real) (y:real^2))) [77];
      assume (real_mul:real->real->real) (x:real)
             ((Im:real^2->real) (y:real^2)) =
             (real_of_num:num->real)0 [78];
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (complex:real#real->real^2)
          ((sqrt:real->real)
           ((real_mul:real->real->real) (x:real)
           ((Re:real^2->real) (y:real^2))),
           (real_of_num:num->real)0) =
          (complex:real#real->real^2)
          ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((Re:real^2->real)
           ((complex:real#real->real^2)
           ((sqrt:real->real)
            ((real_div:real->real->real)
             ((real_add:real->real->real)
              ((vector_norm:real^2->real) (y:real^2))
             ((Re:real^2->real) (y:real^2)))
            ((real_of_num:num->real)2)),
            (real_mul:real->real->real)
            ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
            ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
            ((sqrt:real->real)
            ((real_div:real->real->real)
             ((real_sub:real->real->real)
              ((vector_norm:real^2->real) (y:real^2))
             ((Re:real^2->real) (y:real^2)))
            ((real_of_num:num->real)2)))))),
           (real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((Im:real^2->real)
           ((complex:real#real->real^2)
           ((sqrt:real->real)
            ((real_div:real->real->real)
             ((real_add:real->real->real)
              ((vector_norm:real^2->real) (y:real^2))
             ((Re:real^2->real) (y:real^2)))
            ((real_of_num:num->real)2)),
            (real_mul:real->real->real)
            ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
            ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
            ((sqrt:real->real)
            ((real_div:real->real->real)
             ((real_sub:real->real->real)
              ((vector_norm:real^2->real) (y:real^2))
             ((Re:real^2->real) (y:real^2)))
            ((real_of_num:num->real)2))))))) [79]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (x:real) [80];
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> (x:real) = (real_of_num:num->real)0 \/
            (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2)))
        ==> ~((Im:real^2->real) (y:real^2) = (real_of_num:num->real)0)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real) ((Re:real^2->real) (y:real^2))),
             (real_of_num:num->real)0) =
            (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_add:real->real->real)
               ((vector_norm:real^2->real) (y:real^2))
              ((Re:real^2->real) (y:real^2)))
             ((real_of_num:num->real)2))),
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((real_mul:real->real->real)
              ((real_div:real->real->real)
               ((Im:real^2->real) (y:real^2))
              ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_sub:real->real->real)
               ((vector_norm:real^2->real) (y:real^2))
              ((Re:real^2->real) (y:real^2)))
             ((real_of_num:num->real)2))))) [81]
          from MESON_TAC [REAL_LT_IMP_NZ];
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> (real_mul:real->real->real) (x:real)
            ((Im:real^2->real) (y:real^2)) =
            (real_of_num:num->real)0
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2)))
        ==> ~((Im:real^2->real) (y:real^2) = (real_of_num:num->real)0)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real) ((Re:real^2->real) (y:real^2))),
             (real_of_num:num->real)0) =
            (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_add:real->real->real)
               ((vector_norm:real^2->real) (y:real^2))
              ((Re:real^2->real) (y:real^2)))
             ((real_of_num:num->real)2))),
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((real_mul:real->real->real)
              ((real_div:real->real->real)
               ((Im:real^2->real) (y:real^2))
              ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_sub:real->real->real)
               ((vector_norm:real^2->real) (y:real^2))
              ((Re:real^2->real) (y:real^2)))
             ((real_of_num:num->real)2))))) [82]
          by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_ENTIRE]),81;
        (complex:real#real->real^2)
        ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
         ((sqrt:real->real) ((Re:real^2->real) (y:real^2))),
         (real_of_num:num->real)0) =
        (complex:real#real->real^2)
        ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
         ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_add:real->real->real)
           ((vector_norm:real^2->real) (y:real^2))
          ((Re:real^2->real) (y:real^2)))
         ((real_of_num:num->real)2))),
         (real_mul:real->real->real) ((sqrt:real->real) (x:real))
         ((real_mul:real->real->real)
          ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
         ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_sub:real->real->real)
           ((vector_norm:real^2->real) (y:real^2))
          ((Re:real^2->real) (y:real^2)))
         ((real_of_num:num->real)2))))) [83]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),3,78,77,76,80,82;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IM; RE; REAL_MUL_RZERO; SQRT_MUL]),3,78,77,76,80,83;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP REAL_LT_IMP_LE))),3,78,77,76,79;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((Re:real^2->real) (y:real^2))
    ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
    ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2)))
    ==> (real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)) =
    (real_of_num:num->real)0
    ==> (complex:real#real->real^2)
    ((real_of_num:num->real)0,
    (sqrt:real->real)
    ((real_neg:real->real)
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2))))) =
    (complex:real#real->real^2)
    ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
    ((Re:real^2->real)
    ((complex:real#real->real^2)
    ((sqrt:real->real) ((Re:real^2->real) (y:real^2)),
    (real_of_num:num->real)0))),
    (real_mul:real->real->real) ((sqrt:real->real) (x:real))
    ((Im:real^2->real)
    ((complex:real#real->real^2)
    ((sqrt:real->real) ((Re:real^2->real) (y:real^2)),
    (real_of_num:num->real)0)))) [84]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((Re:real^2->real) (y:real^2)) [85];
      assume (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0 [86];
      assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2))) [87];
      assume (real_mul:real->real->real) (x:real)
             ((Im:real^2->real) (y:real^2)) =
             (real_of_num:num->real)0 [88];
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (complex:real#real->real^2)
          ((real_of_num:num->real)0,
           (sqrt:real->real)
           ((real_neg:real->real)
           ((real_mul:real->real->real) (x:real)
           ((Re:real^2->real) (y:real^2))))) =
          (complex:real#real->real^2)
          ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((Re:real^2->real)
           ((complex:real#real->real^2)
           ((sqrt:real->real) ((Re:real^2->real) (y:real^2)),
            (real_of_num:num->real)0))),
           (real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((Im:real^2->real)
           ((complex:real#real->real^2)
           ((sqrt:real->real) ((Re:real^2->real) (y:real^2)),
            (real_of_num:num->real)0)))) [89]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (x:real) [90];
        (complex:real#real->real^2)
        ((real_of_num:num->real)0,
         (sqrt:real->real)
         ((real_neg:real->real)
         ((real_mul:real->real->real) (x:real)
         ((Re:real^2->real) (y:real^2))))) =
        (complex:real#real->real^2)
        ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
         ((sqrt:real->real) ((Re:real^2->real) (y:real^2))),
         (real_of_num:num->real)0) [91]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_LE_MUL_EQ; REAL_ARITH (parse_term "~(&0 <= y) = &0 > y")]),3,88,87,86,85,90;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IM; RE; REAL_MUL_RZERO; SQRT_MUL]),3,88,87,86,85,90,91;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP REAL_LT_IMP_LE))),3,88,87,86,85,89;
    ~(real_le:real->real->bool) ((real_of_num:num->real)0)
    ((Re:real^2->real) (y:real^2))
    ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
    ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2)))
    ==> (real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)) =
    (real_of_num:num->real)0
    ==> (complex:real#real->real^2)
    ((real_of_num:num->real)0,
    (sqrt:real->real)
    ((real_neg:real->real)
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2))))) =
    (complex:real#real->real^2)
    ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
    ((Re:real^2->real)
    ((complex:real#real->real^2)
    ((real_of_num:num->real)0,
    (sqrt:real->real)
    ((real_neg:real->real) ((Re:real^2->real) (y:real^2)))))),
    (real_mul:real->real->real) ((sqrt:real->real) (x:real))
    ((Im:real^2->real)
    ((complex:real#real->real^2)
    ((real_of_num:num->real)0,
    (sqrt:real->real)
    ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))))) [92]
    proof
      assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
              ((Re:real^2->real) (y:real^2)) [93];
      assume (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0 [94];
      assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2))) [95];
      assume (real_mul:real->real->real) (x:real)
             ((Im:real^2->real) (y:real^2)) =
             (real_of_num:num->real)0 [96];
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (complex:real#real->real^2)
          ((real_of_num:num->real)0,
           (sqrt:real->real)
           ((real_neg:real->real)
           ((real_mul:real->real->real) (x:real)
           ((Re:real^2->real) (y:real^2))))) =
          (complex:real#real->real^2)
          ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((Re:real^2->real)
           ((complex:real#real->real^2)
           ((real_of_num:num->real)0,
            (sqrt:real->real)
            ((real_neg:real->real) ((Re:real^2->real) (y:real^2)))))),
           (real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((Im:real^2->real)
           ((complex:real#real->real^2)
           ((real_of_num:num->real)0,
            (sqrt:real->real)
            ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))))) [97]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (x:real) [98];
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> (real_mul:real->real->real) (x:real)
            ((Im:real^2->real) (y:real^2)) =
            (real_of_num:num->real)0
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_neg:real->real)
            ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2))))
        ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_neg:real->real) ((Re:real^2->real) (y:real^2)))
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((real_of_num:num->real)0,
             (sqrt:real->real)
             ((real_mul:real->real->real) (x:real)
             ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) =
            (complex:real#real->real^2)
            ((real_of_num:num->real)0,
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) [99]
          from MESON_TAC [REAL_LT_IMP_LE; SQRT_MUL];
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> (real_mul:real->real->real) (x:real)
            ((Im:real^2->real) (y:real^2)) =
            (real_of_num:num->real)0
        ==> (real_lt:real->real->bool)
            ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2)))
            ((real_of_num:num->real)0)
        ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> (real_lt:real->real->bool) ((Re:real^2->real) (y:real^2))
            ((real_of_num:num->real)0)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((real_of_num:num->real)0,
             (sqrt:real->real)
             ((real_mul:real->real->real) (x:real)
             ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) =
            (complex:real#real->real^2)
            ((real_of_num:num->real)0,
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) [100]
          by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM REAL_NEG_GT0]),99;
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> (real_mul:real->real->real) (x:real)
            ((Im:real^2->real) (y:real^2)) =
            (real_of_num:num->real)0
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             ((real_mul:real->real->real) (x:real)
             ((Re:real^2->real) (y:real^2)))
        ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             ((Re:real^2->real) (y:real^2))
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((real_of_num:num->real)0,
             (sqrt:real->real)
             ((real_mul:real->real->real) (x:real)
             ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) =
            (complex:real#real->real^2)
            ((real_of_num:num->real)0,
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) [101]
          by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_ARITH (parse_term "~(&0 <= y) = y < &0")]),100;
        (complex:real#real->real^2)
        ((real_of_num:num->real)0,
         (sqrt:real->real)
         ((real_mul:real->real->real) (x:real)
         ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) =
        (complex:real#real->real^2)
        ((real_of_num:num->real)0,
         (real_mul:real->real->real) ((sqrt:real->real) (x:real))
         ((sqrt:real->real)
         ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) [102]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),3,96,95,94,93,98,101;
        (complex:real#real->real^2)
        ((real_of_num:num->real)0,
         (sqrt:real->real)
         ((real_neg:real->real)
         ((real_mul:real->real->real) (x:real)
         ((Re:real^2->real) (y:real^2))))) =
        (complex:real#real->real^2)
        ((real_of_num:num->real)0,
         (real_mul:real->real->real) ((sqrt:real->real) (x:real))
         ((sqrt:real->real)
         ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) [103]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_NEG_RMUL]),3,96,95,94,93,98,102;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IM; RE; REAL_MUL_RZERO; SQRT_MUL]),3,96,95,94,93,98,103;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP REAL_LT_IMP_LE))),3,96,95,94,93,97;
    ~((Im:real^2->real) (y:real^2) = (real_of_num:num->real)0)
    ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2)))
    ==> (real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)) =
    (real_of_num:num->real)0
    ==> (complex:real#real->real^2)
    ((real_of_num:num->real)0,
    (sqrt:real->real)
    ((real_neg:real->real)
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2))))) =
    (complex:real#real->real^2)
    ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
    ((Re:real^2->real)
    ((complex:real#real->real^2)
    ((sqrt:real->real)
    ((real_div:real->real->real)
    ((real_add:real->real->real) ((vector_norm:real^2->real) (y:real^2))
    ((Re:real^2->real) (y:real^2)))
    ((real_of_num:num->real)2)),
    (real_mul:real->real->real)
    ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
    ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
    ((sqrt:real->real)
    ((real_div:real->real->real)
    ((real_sub:real->real->real) ((vector_norm:real^2->real) (y:real^2))
    ((Re:real^2->real) (y:real^2)))
    ((real_of_num:num->real)2)))))),
    (real_mul:real->real->real) ((sqrt:real->real) (x:real))
    ((Im:real^2->real)
    ((complex:real#real->real^2)
    ((sqrt:real->real)
    ((real_div:real->real->real)
    ((real_add:real->real->real) ((vector_norm:real^2->real) (y:real^2))
    ((Re:real^2->real) (y:real^2)))
    ((real_of_num:num->real)2)),
    (real_mul:real->real->real)
    ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
    ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
    ((sqrt:real->real)
    ((real_div:real->real->real)
    ((real_sub:real->real->real) ((vector_norm:real^2->real) (y:real^2))
    ((Re:real^2->real) (y:real^2)))
    ((real_of_num:num->real)2))))))) [104]
    proof
      assume ~((Im:real^2->real) (y:real^2) = (real_of_num:num->real)0) [105];
      assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2))) [106];
      assume (real_mul:real->real->real) (x:real)
             ((Im:real^2->real) (y:real^2)) =
             (real_of_num:num->real)0 [107];
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (complex:real#real->real^2)
          ((real_of_num:num->real)0,
           (sqrt:real->real)
           ((real_neg:real->real)
           ((real_mul:real->real->real) (x:real)
           ((Re:real^2->real) (y:real^2))))) =
          (complex:real#real->real^2)
          ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((Re:real^2->real)
           ((complex:real#real->real^2)
           ((sqrt:real->real)
            ((real_div:real->real->real)
             ((real_add:real->real->real)
              ((vector_norm:real^2->real) (y:real^2))
             ((Re:real^2->real) (y:real^2)))
            ((real_of_num:num->real)2)),
            (real_mul:real->real->real)
            ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
            ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
            ((sqrt:real->real)
            ((real_div:real->real->real)
             ((real_sub:real->real->real)
              ((vector_norm:real^2->real) (y:real^2))
             ((Re:real^2->real) (y:real^2)))
            ((real_of_num:num->real)2)))))),
           (real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((Im:real^2->real)
           ((complex:real#real->real^2)
           ((sqrt:real->real)
            ((real_div:real->real->real)
             ((real_add:real->real->real)
              ((vector_norm:real^2->real) (y:real^2))
             ((Re:real^2->real) (y:real^2)))
            ((real_of_num:num->real)2)),
            (real_mul:real->real->real)
            ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
            ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
            ((sqrt:real->real)
            ((real_div:real->real->real)
             ((real_sub:real->real->real)
              ((vector_norm:real^2->real) (y:real^2))
             ((Re:real^2->real) (y:real^2)))
            ((real_of_num:num->real)2))))))) [108]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (x:real) [109];
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> (x:real) = (real_of_num:num->real)0 \/
            (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             ((real_mul:real->real->real) (x:real)
             ((Re:real^2->real) (y:real^2)))
        ==> ~((Im:real^2->real) (y:real^2) = (real_of_num:num->real)0)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((real_of_num:num->real)0,
             (sqrt:real->real)
             ((real_neg:real->real)
             ((real_mul:real->real->real) (x:real)
             ((Re:real^2->real) (y:real^2))))) =
            (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_add:real->real->real)
               ((vector_norm:real^2->real) (y:real^2))
              ((Re:real^2->real) (y:real^2)))
             ((real_of_num:num->real)2))),
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((real_mul:real->real->real)
              ((real_div:real->real->real)
               ((Im:real^2->real) (y:real^2))
              ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_sub:real->real->real)
               ((vector_norm:real^2->real) (y:real^2))
              ((Re:real^2->real) (y:real^2)))
             ((real_of_num:num->real)2))))) [110]
          from MESON_TAC [REAL_LT_IMP_NZ];
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> (real_mul:real->real->real) (x:real)
            ((Im:real^2->real) (y:real^2)) =
            (real_of_num:num->real)0
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             ((real_mul:real->real->real) (x:real)
             ((Re:real^2->real) (y:real^2)))
        ==> ~((Im:real^2->real) (y:real^2) = (real_of_num:num->real)0)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((real_of_num:num->real)0,
             (sqrt:real->real)
             ((real_neg:real->real)
             ((real_mul:real->real->real) (x:real)
             ((Re:real^2->real) (y:real^2))))) =
            (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_add:real->real->real)
               ((vector_norm:real^2->real) (y:real^2))
              ((Re:real^2->real) (y:real^2)))
             ((real_of_num:num->real)2))),
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((real_mul:real->real->real)
              ((real_div:real->real->real)
               ((Im:real^2->real) (y:real^2))
              ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_sub:real->real->real)
               ((vector_norm:real^2->real) (y:real^2))
              ((Re:real^2->real) (y:real^2)))
             ((real_of_num:num->real)2))))) [111]
          by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_ENTIRE]),110;
        (complex:real#real->real^2)
        ((real_of_num:num->real)0,
         (sqrt:real->real)
         ((real_neg:real->real)
         ((real_mul:real->real->real) (x:real)
         ((Re:real^2->real) (y:real^2))))) =
        (complex:real#real->real^2)
        ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
         ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_add:real->real->real)
           ((vector_norm:real^2->real) (y:real^2))
          ((Re:real^2->real) (y:real^2)))
         ((real_of_num:num->real)2))),
         (real_mul:real->real->real) ((sqrt:real->real) (x:real))
         ((real_mul:real->real->real)
          ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
         ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_sub:real->real->real)
           ((vector_norm:real^2->real) (y:real^2))
          ((Re:real^2->real) (y:real^2)))
         ((real_of_num:num->real)2))))) [112]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),3,107,106,105,109,111;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IM; RE; REAL_MUL_RZERO; SQRT_MUL]),3,107,106,105,109,112;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP REAL_LT_IMP_LE))),3,107,106,105,108;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((Re:real^2->real) (y:real^2))
    ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
    ==> ~((real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)) =
    (real_of_num:num->real)0)
    ==> (complex:real#real->real^2)
    ((sqrt:real->real)
    ((real_div:real->real->real)
    ((real_add:real->real->real)
    ((vector_norm:real^2->real)
    ((complex:real#real->real^2)
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2)),
    (real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)))))
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2))))
    ((real_of_num:num->real)2)),
    (real_mul:real->real->real)
    ((real_div:real->real->real)
    ((real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)))
    ((real_abs:real->real)
    ((real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)))))
    ((sqrt:real->real)
    ((real_div:real->real->real)
    ((real_sub:real->real->real)
    ((vector_norm:real^2->real)
    ((complex:real#real->real^2)
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2)),
    (real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)))))
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2))))
    ((real_of_num:num->real)2)))) =
    (complex:real#real->real^2)
    ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
    ((Re:real^2->real)
    ((complex:real#real->real^2)
    ((sqrt:real->real) ((Re:real^2->real) (y:real^2)),
    (real_of_num:num->real)0))),
    (real_mul:real->real->real) ((sqrt:real->real) (x:real))
    ((Im:real^2->real)
    ((complex:real#real->real^2)
    ((sqrt:real->real) ((Re:real^2->real) (y:real^2)),
    (real_of_num:num->real)0)))) [113]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((Re:real^2->real) (y:real^2)) [114];
      assume (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0 [115];
      assume ~((real_mul:real->real->real) (x:real)
               ((Im:real^2->real) (y:real^2)) =
               (real_of_num:num->real)0) [116];
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (complex:real#real->real^2)
          ((sqrt:real->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((vector_norm:real^2->real)
             ((complex:real#real->real^2)
             ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2)),
              (real_mul:real->real->real) (x:real)
              ((Im:real^2->real) (y:real^2)))))
            ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2))))
           ((real_of_num:num->real)2)),
           (real_mul:real->real->real)
           ((real_div:real->real->real)
            ((real_mul:real->real->real) (x:real)
            ((Im:real^2->real) (y:real^2)))
           ((real_abs:real->real)
           ((real_mul:real->real->real) (x:real)
           ((Im:real^2->real) (y:real^2)))))
           ((sqrt:real->real)
           ((real_div:real->real->real)
            ((real_sub:real->real->real)
             ((vector_norm:real^2->real)
             ((complex:real#real->real^2)
             ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2)),
              (real_mul:real->real->real) (x:real)
              ((Im:real^2->real) (y:real^2)))))
            ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2))))
           ((real_of_num:num->real)2)))) =
          (complex:real#real->real^2)
          ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((Re:real^2->real)
           ((complex:real#real->real^2)
           ((sqrt:real->real) ((Re:real^2->real) (y:real^2)),
            (real_of_num:num->real)0))),
           (real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((Im:real^2->real)
           ((complex:real#real->real^2)
           ((sqrt:real->real) ((Re:real^2->real) (y:real^2)),
            (real_of_num:num->real)0)))) [117]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (x:real) [118];
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> ~((x:real) = (real_of_num:num->real)0 \/
              (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0)
        ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((Re:real^2->real) (y:real^2))
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_add:real->real->real)
               ((vector_norm:real^2->real)
               ((complex:real#real->real^2)
               ((real_mul:real->real->real) (x:real)
                ((Re:real^2->real) (y:real^2)),
                (real_of_num:num->real)0)))
              ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2))))
             ((real_of_num:num->real)2)),
             (real_mul:real->real->real)
             ((real_div:real->real->real) ((real_of_num:num->real)0)
             ((real_abs:real->real) ((real_of_num:num->real)0)))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_sub:real->real->real)
               ((vector_norm:real^2->real)
               ((complex:real#real->real^2)
               ((real_mul:real->real->real) (x:real)
                ((Re:real^2->real) (y:real^2)),
                (real_of_num:num->real)0)))
              ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2))))
             ((real_of_num:num->real)2)))) =
            (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real) ((Re:real^2->real) (y:real^2))),
             (real_of_num:num->real)0) [119]
          from SIMP_TAC [DE_MORGAN_THM];
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> ~((real_mul:real->real->real) (x:real)
              ((Im:real^2->real) (y:real^2)) =
              (real_of_num:num->real)0)
        ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((Re:real^2->real) (y:real^2))
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_add:real->real->real)
               ((vector_norm:real^2->real)
               ((complex:real#real->real^2)
               ((real_mul:real->real->real) (x:real)
                ((Re:real^2->real) (y:real^2)),
                (real_of_num:num->real)0)))
              ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2))))
             ((real_of_num:num->real)2)),
             (real_mul:real->real->real)
             ((real_div:real->real->real) ((real_of_num:num->real)0)
             ((real_abs:real->real) ((real_of_num:num->real)0)))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_sub:real->real->real)
               ((vector_norm:real^2->real)
               ((complex:real#real->real^2)
               ((real_mul:real->real->real) (x:real)
                ((Re:real^2->real) (y:real^2)),
                (real_of_num:num->real)0)))
              ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2))))
             ((real_of_num:num->real)2)))) =
            (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real) ((Re:real^2->real) (y:real^2))),
             (real_of_num:num->real)0) [120]
          by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_ENTIRE]),119;
        (complex:real#real->real^2)
        ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_add:real->real->real)
           ((vector_norm:real^2->real)
           ((complex:real#real->real^2)
           ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2)),
            (real_of_num:num->real)0)))
          ((real_mul:real->real->real) (x:real)
          ((Re:real^2->real) (y:real^2))))
         ((real_of_num:num->real)2)),
         (real_mul:real->real->real)
         ((real_div:real->real->real) ((real_of_num:num->real)0)
         ((real_abs:real->real) ((real_of_num:num->real)0)))
         ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_sub:real->real->real)
           ((vector_norm:real^2->real)
           ((complex:real#real->real^2)
           ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2)),
            (real_of_num:num->real)0)))
          ((real_mul:real->real->real) (x:real)
          ((Re:real^2->real) (y:real^2))))
         ((real_of_num:num->real)2)))) =
        (complex:real#real->real^2)
        ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
         ((sqrt:real->real) ((Re:real^2->real) (y:real^2))),
         (real_of_num:num->real)0) [121]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),3,116,115,114,118,120;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IM; RE; REAL_MUL_RZERO; SQRT_MUL]),3,116,115,114,118,121;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP REAL_LT_IMP_LE))),3,116,115,114,117;
    ~(real_le:real->real->bool) ((real_of_num:num->real)0)
    ((Re:real^2->real) (y:real^2))
    ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
    ==> ~((real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)) =
    (real_of_num:num->real)0)
    ==> (complex:real#real->real^2)
    ((sqrt:real->real)
    ((real_div:real->real->real)
    ((real_add:real->real->real)
    ((vector_norm:real^2->real)
    ((complex:real#real->real^2)
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2)),
    (real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)))))
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2))))
    ((real_of_num:num->real)2)),
    (real_mul:real->real->real)
    ((real_div:real->real->real)
    ((real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)))
    ((real_abs:real->real)
    ((real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)))))
    ((sqrt:real->real)
    ((real_div:real->real->real)
    ((real_sub:real->real->real)
    ((vector_norm:real^2->real)
    ((complex:real#real->real^2)
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2)),
    (real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)))))
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2))))
    ((real_of_num:num->real)2)))) =
    (complex:real#real->real^2)
    ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
    ((Re:real^2->real)
    ((complex:real#real->real^2)
    ((real_of_num:num->real)0,
    (sqrt:real->real)
    ((real_neg:real->real) ((Re:real^2->real) (y:real^2)))))),
    (real_mul:real->real->real) ((sqrt:real->real) (x:real))
    ((Im:real^2->real)
    ((complex:real#real->real^2)
    ((real_of_num:num->real)0,
    (sqrt:real->real)
    ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))))) [122]
    proof
      assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
              ((Re:real^2->real) (y:real^2)) [123];
      assume (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0 [124];
      assume ~((real_mul:real->real->real) (x:real)
               ((Im:real^2->real) (y:real^2)) =
               (real_of_num:num->real)0) [125];
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (complex:real#real->real^2)
          ((sqrt:real->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((vector_norm:real^2->real)
             ((complex:real#real->real^2)
             ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2)),
              (real_mul:real->real->real) (x:real)
              ((Im:real^2->real) (y:real^2)))))
            ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2))))
           ((real_of_num:num->real)2)),
           (real_mul:real->real->real)
           ((real_div:real->real->real)
            ((real_mul:real->real->real) (x:real)
            ((Im:real^2->real) (y:real^2)))
           ((real_abs:real->real)
           ((real_mul:real->real->real) (x:real)
           ((Im:real^2->real) (y:real^2)))))
           ((sqrt:real->real)
           ((real_div:real->real->real)
            ((real_sub:real->real->real)
             ((vector_norm:real^2->real)
             ((complex:real#real->real^2)
             ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2)),
              (real_mul:real->real->real) (x:real)
              ((Im:real^2->real) (y:real^2)))))
            ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2))))
           ((real_of_num:num->real)2)))) =
          (complex:real#real->real^2)
          ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((Re:real^2->real)
           ((complex:real#real->real^2)
           ((real_of_num:num->real)0,
            (sqrt:real->real)
            ((real_neg:real->real) ((Re:real^2->real) (y:real^2)))))),
           (real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((Im:real^2->real)
           ((complex:real#real->real^2)
           ((real_of_num:num->real)0,
            (sqrt:real->real)
            ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))))) [126]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (x:real) [127];
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> ~((x:real) = (real_of_num:num->real)0 \/
              (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0)
        ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             ((Re:real^2->real) (y:real^2))
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_add:real->real->real)
               ((vector_norm:real^2->real)
               ((complex:real#real->real^2)
               ((real_mul:real->real->real) (x:real)
                ((Re:real^2->real) (y:real^2)),
                (real_of_num:num->real)0)))
              ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2))))
             ((real_of_num:num->real)2)),
             (real_mul:real->real->real)
             ((real_div:real->real->real) ((real_of_num:num->real)0)
             ((real_abs:real->real) ((real_of_num:num->real)0)))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_sub:real->real->real)
               ((vector_norm:real^2->real)
               ((complex:real#real->real^2)
               ((real_mul:real->real->real) (x:real)
                ((Re:real^2->real) (y:real^2)),
                (real_of_num:num->real)0)))
              ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2))))
             ((real_of_num:num->real)2)))) =
            (complex:real#real->real^2)
            ((real_of_num:num->real)0,
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) [128]
          from SIMP_TAC [DE_MORGAN_THM];
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> ~((real_mul:real->real->real) (x:real)
              ((Im:real^2->real) (y:real^2)) =
              (real_of_num:num->real)0)
        ==> (Im:real^2->real) (y:real^2) = (real_of_num:num->real)0
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             ((Re:real^2->real) (y:real^2))
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (complex:real#real->real^2)
            ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_add:real->real->real)
               ((vector_norm:real^2->real)
               ((complex:real#real->real^2)
               ((real_mul:real->real->real) (x:real)
                ((Re:real^2->real) (y:real^2)),
                (real_of_num:num->real)0)))
              ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2))))
             ((real_of_num:num->real)2)),
             (real_mul:real->real->real)
             ((real_div:real->real->real) ((real_of_num:num->real)0)
             ((real_abs:real->real) ((real_of_num:num->real)0)))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_sub:real->real->real)
               ((vector_norm:real^2->real)
               ((complex:real#real->real^2)
               ((real_mul:real->real->real) (x:real)
                ((Re:real^2->real) (y:real^2)),
                (real_of_num:num->real)0)))
              ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2))))
             ((real_of_num:num->real)2)))) =
            (complex:real#real->real^2)
            ((real_of_num:num->real)0,
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) [129]
          by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_ENTIRE]),128;
        (complex:real#real->real^2)
        ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_add:real->real->real)
           ((vector_norm:real^2->real)
           ((complex:real#real->real^2)
           ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2)),
            (real_of_num:num->real)0)))
          ((real_mul:real->real->real) (x:real)
          ((Re:real^2->real) (y:real^2))))
         ((real_of_num:num->real)2)),
         (real_mul:real->real->real)
         ((real_div:real->real->real) ((real_of_num:num->real)0)
         ((real_abs:real->real) ((real_of_num:num->real)0)))
         ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_sub:real->real->real)
           ((vector_norm:real^2->real)
           ((complex:real#real->real^2)
           ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2)),
            (real_of_num:num->real)0)))
          ((real_mul:real->real->real) (x:real)
          ((Re:real^2->real) (y:real^2))))
         ((real_of_num:num->real)2)))) =
        (complex:real#real->real^2)
        ((real_of_num:num->real)0,
         (real_mul:real->real->real) ((sqrt:real->real) (x:real))
         ((sqrt:real->real)
         ((real_neg:real->real) ((Re:real^2->real) (y:real^2))))) [130]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),3,125,124,123,127,129;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IM; RE; REAL_MUL_RZERO; SQRT_MUL]),3,125,124,123,127,130;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP REAL_LT_IMP_LE))),3,125,124,123,126;
    ~((Im:real^2->real) (y:real^2) = (real_of_num:num->real)0)
    ==> ~((real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)) =
    (real_of_num:num->real)0)
    ==> (complex:real#real->real^2)
    ((sqrt:real->real)
    ((real_div:real->real->real)
    ((real_add:real->real->real)
    ((vector_norm:real^2->real)
    ((complex:real#real->real^2)
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2)),
    (real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)))))
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2))))
    ((real_of_num:num->real)2)),
    (real_mul:real->real->real)
    ((real_div:real->real->real)
    ((real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)))
    ((real_abs:real->real)
    ((real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)))))
    ((sqrt:real->real)
    ((real_div:real->real->real)
    ((real_sub:real->real->real)
    ((vector_norm:real^2->real)
    ((complex:real#real->real^2)
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2)),
    (real_mul:real->real->real) (x:real) ((Im:real^2->real) (y:real^2)))))
    ((real_mul:real->real->real) (x:real) ((Re:real^2->real) (y:real^2))))
    ((real_of_num:num->real)2)))) =
    (complex:real#real->real^2)
    ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
    ((Re:real^2->real)
    ((complex:real#real->real^2)
    ((sqrt:real->real)
    ((real_div:real->real->real)
    ((real_add:real->real->real) ((vector_norm:real^2->real) (y:real^2))
    ((Re:real^2->real) (y:real^2)))
    ((real_of_num:num->real)2)),
    (real_mul:real->real->real)
    ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
    ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
    ((sqrt:real->real)
    ((real_div:real->real->real)
    ((real_sub:real->real->real) ((vector_norm:real^2->real) (y:real^2))
    ((Re:real^2->real) (y:real^2)))
    ((real_of_num:num->real)2)))))),
    (real_mul:real->real->real) ((sqrt:real->real) (x:real))
    ((Im:real^2->real)
    ((complex:real#real->real^2)
    ((sqrt:real->real)
    ((real_div:real->real->real)
    ((real_add:real->real->real) ((vector_norm:real^2->real) (y:real^2))
    ((Re:real^2->real) (y:real^2)))
    ((real_of_num:num->real)2)),
    (real_mul:real->real->real)
    ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
    ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
    ((sqrt:real->real)
    ((real_div:real->real->real)
    ((real_sub:real->real->real) ((vector_norm:real^2->real) (y:real^2))
    ((Re:real^2->real) (y:real^2)))
    ((real_of_num:num->real)2))))))) [131]
    proof
      assume ~((Im:real^2->real) (y:real^2) = (real_of_num:num->real)0) [132];
      assume ~((real_mul:real->real->real) (x:real)
               ((Im:real^2->real) (y:real^2)) =
               (real_of_num:num->real)0) [133];
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (complex:real#real->real^2)
          ((sqrt:real->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((vector_norm:real^2->real)
             ((complex:real#real->real^2)
             ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2)),
              (real_mul:real->real->real) (x:real)
              ((Im:real^2->real) (y:real^2)))))
            ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2))))
           ((real_of_num:num->real)2)),
           (real_mul:real->real->real)
           ((real_div:real->real->real)
            ((real_mul:real->real->real) (x:real)
            ((Im:real^2->real) (y:real^2)))
           ((real_abs:real->real)
           ((real_mul:real->real->real) (x:real)
           ((Im:real^2->real) (y:real^2)))))
           ((sqrt:real->real)
           ((real_div:real->real->real)
            ((real_sub:real->real->real)
             ((vector_norm:real^2->real)
             ((complex:real#real->real^2)
             ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2)),
              (real_mul:real->real->real) (x:real)
              ((Im:real^2->real) (y:real^2)))))
            ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2))))
           ((real_of_num:num->real)2)))) =
          (complex:real#real->real^2)
          ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((Re:real^2->real)
           ((complex:real#real->real^2)
           ((sqrt:real->real)
            ((real_div:real->real->real)
             ((real_add:real->real->real)
              ((vector_norm:real^2->real) (y:real^2))
             ((Re:real^2->real) (y:real^2)))
            ((real_of_num:num->real)2)),
            (real_mul:real->real->real)
            ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
            ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
            ((sqrt:real->real)
            ((real_div:real->real->real)
             ((real_sub:real->real->real)
              ((vector_norm:real^2->real) (y:real^2))
             ((Re:real^2->real) (y:real^2)))
            ((real_of_num:num->real)2)))))),
           (real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((Im:real^2->real)
           ((complex:real#real->real^2)
           ((sqrt:real->real)
            ((real_div:real->real->real)
             ((real_add:real->real->real)
              ((vector_norm:real^2->real) (y:real^2))
             ((Re:real^2->real) (y:real^2)))
            ((real_of_num:num->real)2)),
            (real_mul:real->real->real)
            ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
            ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
            ((sqrt:real->real)
            ((real_div:real->real->real)
             ((real_sub:real->real->real)
              ((vector_norm:real^2->real) (y:real^2))
             ((Re:real^2->real) (y:real^2)))
            ((real_of_num:num->real)2))))))) [134]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (x:real) [135];
        (real_abs:real->real) (x:real) = (x:real)
        ==> (complex:real#real->real^2)
            ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (x:real)
               ((vector_norm:real^2->real) (y:real^2)))
              ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2))))
             ((real_of_num:num->real)2)),
             (real_mul:real->real->real)
             ((real_div:real->real->real)
              ((real_mul:real->real->real) (x:real)
              ((Im:real^2->real) (y:real^2)))
             ((real_abs:real->real)
             ((real_mul:real->real->real) (x:real)
             ((Im:real^2->real) (y:real^2)))))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) (x:real)
               ((vector_norm:real^2->real) (y:real^2)))
              ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2))))
             ((real_of_num:num->real)2)))) =
            (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_add:real->real->real)
               ((vector_norm:real^2->real) (y:real^2))
              ((Re:real^2->real) (y:real^2)))
             ((real_of_num:num->real)2))),
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((real_mul:real->real->real)
              ((real_div:real->real->real)
               ((Im:real^2->real) (y:real^2))
              ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_sub:real->real->real)
               ((vector_norm:real^2->real) (y:real^2))
              ((Re:real^2->real) (y:real^2)))
             ((real_of_num:num->real)2))))) [136]
        proof
          assume (real_abs:real->real) (x:real) = (x:real) [137];
          (real_mul:real->real->real) ((Im:real^2->real) (y:real^2))
          ((real_mul:real->real->real) (x:real)
          ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
          ((real_inv:real->real)
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2)))))) =
          (real_mul:real->real->real) ((Im:real^2->real) (y:real^2))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) (x:real)
           ((real_inv:real->real) (x:real)))
          ((real_inv:real->real)
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))) [138]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SIMP_TAC [REAL_MUL_AC]),3,133,132,137;
          (real_mul:real->real->real) ((Im:real^2->real) (y:real^2))
          ((real_mul:real->real->real) (x:real)
          ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
          ((real_inv:real->real)
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2)))))) =
          (real_mul:real->real->real) ((Im:real^2->real) (y:real^2))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) (x:real)
           ((real_inv:real->real) (x:real)))
          ((real_inv:real->real)
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2)))))
          ==> (real_mul:real->real->real)
              ((Im:real^2->real) (y:real^2))
              ((real_mul:real->real->real) (x:real)
              ((real_mul:real->real->real)
               ((real_inv:real->real) (x:real))
              ((real_inv:real->real)
              ((real_abs:real->real) ((Im:real^2->real) (y:real^2)))))) =
              (real_mul:real->real->real)
              ((real_inv:real->real)
              ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
              ((Im:real^2->real) (y:real^2)) [139]
          proof
            assume (real_mul:real->real->real)
                   ((Im:real^2->real) (y:real^2))
                   ((real_mul:real->real->real) (x:real)
                   ((real_mul:real->real->real)
                    ((real_inv:real->real) (x:real))
                   ((real_inv:real->real)
                   ((real_abs:real->real)
                   ((Im:real^2->real) (y:real^2)))))) =
                   (real_mul:real->real->real)
                   ((Im:real^2->real) (y:real^2))
                   ((real_mul:real->real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((real_inv:real->real) (x:real)))
                   ((real_inv:real->real)
                   ((real_abs:real->real)
                   ((Im:real^2->real) (y:real^2))))) [140];
            (real_mul:real->real->real) ((Im:real^2->real) (y:real^2))
            ((real_inv:real->real)
            ((real_abs:real->real) ((Im:real^2->real) (y:real^2)))) =
            (real_mul:real->real->real)
            ((real_inv:real->real)
            ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
            ((Im:real^2->real) (y:real^2)) [141]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SIMP_TAC [REAL_MUL_AC]),3,133,132,137,140;
            (real_mul:real->real->real) ((Im:real^2->real) (y:real^2))
            ((real_mul:real->real->real) ((real_of_num:num->real)1)
            ((real_inv:real->real)
            ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))) =
            (real_mul:real->real->real)
            ((real_inv:real->real)
            ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
            ((Im:real^2->real) (y:real^2)) [142]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_MUL_LID]),3,133,132,137,140,141;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_MUL_RINV; REAL_LT_IMP_NZ]),3,133,132,137,140,142;
          (real_mul:real->real->real) ((Im:real^2->real) (y:real^2))
          ((real_mul:real->real->real) (x:real)
          ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
          ((real_inv:real->real)
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2)))))) =
          (real_mul:real->real->real)
          ((real_inv:real->real)
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
          ((Im:real^2->real) (y:real^2)) [143] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "Im y * x * inv x * inv (abs(Im y)) =\n        Im y * (x * inv x) * inv (abs (Im y)) ")
  ASSUME_TAC),3,133,132,137,138,139;
          (real_mul:real->real->real) (x:real)
          ((real_mul:real->real->real) ((Im:real^2->real) (y:real^2))
          ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
          ((real_inv:real->real)
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2)))))) =
          (real_mul:real->real->real) ((Im:real^2->real) (y:real^2))
          ((real_inv:real->real)
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2)))) [144]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_AC]),3,133,132,137,143;
          (real_mul:real->real->real)
          ((real_mul:real->real->real) (x:real)
          ((Im:real^2->real) (y:real^2)))
          ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
          ((real_inv:real->real)
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))) =
          (real_mul:real->real->real) ((Im:real^2->real) (y:real^2))
          ((real_inv:real->real)
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2)))) [145]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [GSYM REAL_MUL_ASSOC]),3,133,132,137,144;
          (real_mul:real->real->real)
          ((real_mul:real->real->real) (x:real)
          ((Im:real^2->real) (y:real^2)))
          ((real_inv:real->real)
          ((real_mul:real->real->real) (x:real)
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))) =
          (real_mul:real->real->real) ((Im:real^2->real) (y:real^2))
          ((real_inv:real->real)
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2)))) [146]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [REAL_INV_MUL]),3,133,132,137,145;
          (real_div:real->real->real)
          ((real_mul:real->real->real) (x:real)
          ((Im:real^2->real) (y:real^2)))
          ((real_mul:real->real->real) (x:real)
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2)))) =
          (real_div:real->real->real) ((Im:real^2->real) (y:real^2))
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2))) [147]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [real_div]),3,133,132,137,146;
          (real_div:real->real->real)
          ((real_mul:real->real->real) (x:real)
          ((Im:real^2->real) (y:real^2)))
          ((real_mul:real->real->real) (x:real)
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2)))) =
          (real_div:real->real->real) ((Im:real^2->real) (y:real^2))
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2)))
          ==> (complex:real#real->real^2)
              ((sqrt:real->real)
               ((real_div:real->real->real)
                ((real_mul:real->real->real) (x:real)
                ((real_add:real->real->real)
                 ((vector_norm:real^2->real) (y:real^2))
                ((Re:real^2->real) (y:real^2))))
               ((real_of_num:num->real)2)),
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_mul:real->real->real) (x:real)
                ((Im:real^2->real) (y:real^2)))
               ((real_mul:real->real->real) (x:real)
               ((real_abs:real->real) ((Im:real^2->real) (y:real^2)))))
               ((sqrt:real->real)
               ((real_div:real->real->real)
                ((real_mul:real->real->real) (x:real)
                ((real_sub:real->real->real)
                 ((vector_norm:real^2->real) (y:real^2))
                ((Re:real^2->real) (y:real^2))))
               ((real_of_num:num->real)2)))) =
              (complex:real#real->real^2)
              ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
               ((sqrt:real->real)
               ((real_div:real->real->real)
                ((real_add:real->real->real)
                 ((vector_norm:real^2->real) (y:real^2))
                ((Re:real^2->real) (y:real^2)))
               ((real_of_num:num->real)2))),
               (real_mul:real->real->real) ((sqrt:real->real) (x:real))
               ((real_mul:real->real->real)
                ((real_div:real->real->real)
                 ((Im:real^2->real) (y:real^2))
                ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
               ((sqrt:real->real)
               ((real_div:real->real->real)
                ((real_sub:real->real->real)
                 ((vector_norm:real^2->real) (y:real^2))
                ((Re:real^2->real) (y:real^2)))
               ((real_of_num:num->real)2))))) [148]
          proof
            assume (real_div:real->real->real)
                   ((real_mul:real->real->real) (x:real)
                   ((Im:real^2->real) (y:real^2)))
                   ((real_mul:real->real->real) (x:real)
                   ((real_abs:real->real)
                   ((Im:real^2->real) (y:real^2)))) =
                   (real_div:real->real->real)
                   ((Im:real^2->real) (y:real^2))
                   ((real_abs:real->real)
                   ((Im:real^2->real) (y:real^2))) [149];
            (real_mul:real->real->real) ((sqrt:real->real) (x:real))
            ((real_mul:real->real->real)
             ((real_div:real->real->real)
              ((Im:real^2->real) (y:real^2))
             ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
            ((sqrt:real->real)
            ((real_div:real->real->real)
             ((real_sub:real->real->real)
              ((vector_norm:real^2->real) (y:real^2))
             ((Re:real^2->real) (y:real^2)))
            ((real_of_num:num->real)2)))) =
            (real_mul:real->real->real)
            ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
            ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
            ((sqrt:real->real)
            ((real_div:real->real->real)
             ((real_sub:real->real->real)
              ((vector_norm:real^2->real) (y:real^2))
             ((Re:real^2->real) (y:real^2)))
            ((real_of_num:num->real)2)))) [150]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SIMP_TAC [REAL_MUL_AC]),3,133,132,137,149;
            (real_mul:real->real->real) ((sqrt:real->real) (x:real))
            ((real_mul:real->real->real)
             ((real_div:real->real->real)
              ((Im:real^2->real) (y:real^2))
             ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
            ((sqrt:real->real)
            ((real_div:real->real->real)
             ((real_sub:real->real->real)
              ((vector_norm:real^2->real) (y:real^2))
             ((Re:real^2->real) (y:real^2)))
            ((real_of_num:num->real)2)))) =
            (real_mul:real->real->real)
            ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
            ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
            ((sqrt:real->real)
            ((real_div:real->real->real)
             ((real_sub:real->real->real)
              ((vector_norm:real^2->real) (y:real^2))
             ((Re:real^2->real) (y:real^2)))
            ((real_of_num:num->real)2))))
            ==> (complex:real#real->real^2)
                ((sqrt:real->real)
                 ((real_div:real->real->real)
                  ((real_mul:real->real->real) (x:real)
                  ((real_add:real->real->real)
                   ((vector_norm:real^2->real) (y:real^2))
                  ((Re:real^2->real) (y:real^2))))
                 ((real_of_num:num->real)2)),
                 (real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((Im:real^2->real) (y:real^2))
                 ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
                 ((sqrt:real->real)
                 ((real_div:real->real->real)
                  ((real_mul:real->real->real) (x:real)
                  ((real_sub:real->real->real)
                   ((vector_norm:real^2->real) (y:real^2))
                  ((Re:real^2->real) (y:real^2))))
                 ((real_of_num:num->real)2)))) =
                (complex:real#real->real^2)
                ((real_mul:real->real->real)
                 ((sqrt:real->real) (x:real))
                 ((sqrt:real->real)
                 ((real_div:real->real->real)
                  ((real_add:real->real->real)
                   ((vector_norm:real^2->real) (y:real^2))
                  ((Re:real^2->real) (y:real^2)))
                 ((real_of_num:num->real)2))),
                 (real_mul:real->real->real)
                 ((sqrt:real->real) (x:real))
                 ((real_mul:real->real->real)
                  ((real_div:real->real->real)
                   ((Im:real^2->real) (y:real^2))
                  ((real_abs:real->real)
                  ((Im:real^2->real) (y:real^2))))
                 ((sqrt:real->real)
                 ((real_div:real->real->real)
                  ((real_sub:real->real->real)
                   ((vector_norm:real^2->real) (y:real^2))
                  ((Re:real^2->real) (y:real^2)))
                 ((real_of_num:num->real)2))))) [151]
            proof
              assume (real_mul:real->real->real)
                     ((sqrt:real->real) (x:real))
                     ((real_mul:real->real->real)
                      ((real_div:real->real->real)
                       ((Im:real^2->real) (y:real^2))
                      ((real_abs:real->real)
                      ((Im:real^2->real) (y:real^2))))
                     ((sqrt:real->real)
                     ((real_div:real->real->real)
                      ((real_sub:real->real->real)
                       ((vector_norm:real^2->real) (y:real^2))
                      ((Re:real^2->real) (y:real^2)))
                     ((real_of_num:num->real)2)))) =
                     (real_mul:real->real->real)
                     ((real_div:real->real->real)
                      ((Im:real^2->real) (y:real^2))
                     ((real_abs:real->real)
                     ((Im:real^2->real) (y:real^2))))
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) (x:real))
                     ((sqrt:real->real)
                     ((real_div:real->real->real)
                      ((real_sub:real->real->real)
                       ((vector_norm:real^2->real) (y:real^2))
                      ((Re:real^2->real) (y:real^2)))
                     ((real_of_num:num->real)2)))) [152];
              (sqrt:real->real)
              ((real_div:real->real->real)
               ((real_mul:real->real->real) (x:real)
               ((real_sub:real->real->real)
                ((vector_norm:real^2->real) (y:real^2))
               ((Re:real^2->real) (y:real^2))))
              ((real_of_num:num->real)2)) =
              (real_div:real->real->real)
              ((sqrt:real->real)
              ((real_mul:real->real->real) (x:real)
              ((real_sub:real->real->real)
               ((vector_norm:real^2->real) (y:real^2))
              ((Re:real^2->real) (y:real^2)))))
              ((sqrt:real->real) ((real_of_num:num->real)2)) [153]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SIMP_TAC [SQRT_DIV]),3,133,132,137,149,152;
              (sqrt:real->real)
              ((real_div:real->real->real)
               ((real_mul:real->real->real) (x:real)
               ((real_sub:real->real->real)
                ((vector_norm:real^2->real) (y:real^2))
               ((Re:real^2->real) (y:real^2))))
              ((real_of_num:num->real)2)) =
              (real_div:real->real->real)
              ((sqrt:real->real)
              ((real_mul:real->real->real) (x:real)
              ((real_sub:real->real->real)
               ((vector_norm:real^2->real) (y:real^2))
              ((Re:real^2->real) (y:real^2)))))
              ((sqrt:real->real) ((real_of_num:num->real)2))
              ==> (complex:real#real->real^2)
                  ((sqrt:real->real)
                   ((real_div:real->real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((real_add:real->real->real)
                     ((vector_norm:real^2->real) (y:real^2))
                    ((Re:real^2->real) (y:real^2))))
                   ((real_of_num:num->real)2)),
                   (real_mul:real->real->real)
                   ((real_div:real->real->real)
                    ((Im:real^2->real) (y:real^2))
                   ((real_abs:real->real)
                   ((Im:real^2->real) (y:real^2))))
                   ((sqrt:real->real)
                   ((real_div:real->real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((real_sub:real->real->real)
                     ((vector_norm:real^2->real) (y:real^2))
                    ((Re:real^2->real) (y:real^2))))
                   ((real_of_num:num->real)2)))) =
                  (complex:real#real->real^2)
                  ((real_mul:real->real->real)
                   ((sqrt:real->real) (x:real))
                   ((sqrt:real->real)
                   ((real_div:real->real->real)
                    ((real_add:real->real->real)
                     ((vector_norm:real^2->real) (y:real^2))
                    ((Re:real^2->real) (y:real^2)))
                   ((real_of_num:num->real)2))),
                   (real_mul:real->real->real)
                   ((real_div:real->real->real)
                    ((Im:real^2->real) (y:real^2))
                   ((real_abs:real->real)
                   ((Im:real^2->real) (y:real^2))))
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) (x:real))
                   ((sqrt:real->real)
                   ((real_div:real->real->real)
                    ((real_sub:real->real->real)
                     ((vector_norm:real^2->real) (y:real^2))
                    ((Re:real^2->real) (y:real^2)))
                   ((real_of_num:num->real)2))))) [154]
              proof
                assume (sqrt:real->real)
                       ((real_div:real->real->real)
                        ((real_mul:real->real->real) (x:real)
                        ((real_sub:real->real->real)
                         ((vector_norm:real^2->real) (y:real^2))
                        ((Re:real^2->real) (y:real^2))))
                       ((real_of_num:num->real)2)) =
                       (real_div:real->real->real)
                       ((sqrt:real->real)
                       ((real_mul:real->real->real) (x:real)
                       ((real_sub:real->real->real)
                        ((vector_norm:real^2->real) (y:real^2))
                       ((Re:real^2->real) (y:real^2)))))
                       ((sqrt:real->real) ((real_of_num:num->real)2)) [155];
                (sqrt:real->real)
                ((real_div:real->real->real)
                 ((real_sub:real->real->real)
                  ((vector_norm:real^2->real) (y:real^2))
                 ((Re:real^2->real) (y:real^2)))
                ((real_of_num:num->real)2)) =
                (real_div:real->real->real)
                ((sqrt:real->real)
                ((real_sub:real->real->real)
                 ((vector_norm:real^2->real) (y:real^2))
                ((Re:real^2->real) (y:real^2))))
                ((sqrt:real->real) ((real_of_num:num->real)2)) [156]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [SQRT_DIV]),3,133,132,137,149,152,155;
                (sqrt:real->real)
                ((real_div:real->real->real)
                 ((real_sub:real->real->real)
                  ((vector_norm:real^2->real) (y:real^2))
                 ((Re:real^2->real) (y:real^2)))
                ((real_of_num:num->real)2)) =
                (real_div:real->real->real)
                ((sqrt:real->real)
                ((real_sub:real->real->real)
                 ((vector_norm:real^2->real) (y:real^2))
                ((Re:real^2->real) (y:real^2))))
                ((sqrt:real->real) ((real_of_num:num->real)2))
                ==> (complex:real#real->real^2)
                    ((sqrt:real->real)
                     ((real_div:real->real->real)
                      ((real_mul:real->real->real) (x:real)
                      ((real_add:real->real->real)
                       ((vector_norm:real^2->real) (y:real^2))
                      ((Re:real^2->real) (y:real^2))))
                     ((real_of_num:num->real)2)),
                     (real_mul:real->real->real)
                     ((real_div:real->real->real)
                      ((Im:real^2->real) (y:real^2))
                     ((real_abs:real->real)
                     ((Im:real^2->real) (y:real^2))))
                     ((real_div:real->real->real)
                      ((sqrt:real->real)
                      ((real_mul:real->real->real) (x:real)
                      ((real_sub:real->real->real)
                       ((vector_norm:real^2->real) (y:real^2))
                      ((Re:real^2->real) (y:real^2)))))
                     ((sqrt:real->real) ((real_of_num:num->real)2)))) =
                    (complex:real#real->real^2)
                    ((real_mul:real->real->real)
                     ((sqrt:real->real) (x:real))
                     ((sqrt:real->real)
                     ((real_div:real->real->real)
                      ((real_add:real->real->real)
                       ((vector_norm:real^2->real) (y:real^2))
                      ((Re:real^2->real) (y:real^2)))
                     ((real_of_num:num->real)2))),
                     (real_mul:real->real->real)
                     ((real_div:real->real->real)
                      ((Im:real^2->real) (y:real^2))
                     ((real_abs:real->real)
                     ((Im:real^2->real) (y:real^2))))
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) (x:real))
                     ((sqrt:real->real)
                     ((real_div:real->real->real)
                      ((real_sub:real->real->real)
                       ((vector_norm:real^2->real) (y:real^2))
                      ((Re:real^2->real) (y:real^2)))
                     ((real_of_num:num->real)2))))) [157]
                proof
                  assume (sqrt:real->real)
                         ((real_div:real->real->real)
                          ((real_sub:real->real->real)
                           ((vector_norm:real^2->real) (y:real^2))
                          ((Re:real^2->real) (y:real^2)))
                         ((real_of_num:num->real)2)) =
                         (real_div:real->real->real)
                         ((sqrt:real->real)
                         ((real_sub:real->real->real)
                          ((vector_norm:real^2->real) (y:real^2))
                         ((Re:real^2->real) (y:real^2))))
                         ((sqrt:real->real) ((real_of_num:num->real)2)) [158];
                  (sqrt:real->real)
                  ((real_div:real->real->real)
                   ((real_mul:real->real->real) (x:real)
                   ((real_add:real->real->real)
                    ((vector_norm:real^2->real) (y:real^2))
                   ((Re:real^2->real) (y:real^2))))
                  ((real_of_num:num->real)2)) =
                  (real_div:real->real->real)
                  ((sqrt:real->real)
                  ((real_mul:real->real->real) (x:real)
                  ((real_add:real->real->real)
                   ((vector_norm:real^2->real) (y:real^2))
                  ((Re:real^2->real) (y:real^2)))))
                  ((sqrt:real->real) ((real_of_num:num->real)2)) [159]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [SQRT_DIV]),3,133,132,137,149,152,155,158;
                  (sqrt:real->real)
                  ((real_div:real->real->real)
                   ((real_mul:real->real->real) (x:real)
                   ((real_add:real->real->real)
                    ((vector_norm:real^2->real) (y:real^2))
                   ((Re:real^2->real) (y:real^2))))
                  ((real_of_num:num->real)2)) =
                  (real_div:real->real->real)
                  ((sqrt:real->real)
                  ((real_mul:real->real->real) (x:real)
                  ((real_add:real->real->real)
                   ((vector_norm:real^2->real) (y:real^2))
                  ((Re:real^2->real) (y:real^2)))))
                  ((sqrt:real->real) ((real_of_num:num->real)2))
                  ==> (complex:real#real->real^2)
                      ((sqrt:real->real)
                       ((real_div:real->real->real)
                        ((real_mul:real->real->real) (x:real)
                        ((real_add:real->real->real)
                         ((vector_norm:real^2->real) (y:real^2))
                        ((Re:real^2->real) (y:real^2))))
                       ((real_of_num:num->real)2)),
                       (real_mul:real->real->real)
                       ((real_div:real->real->real)
                        ((Im:real^2->real) (y:real^2))
                       ((real_abs:real->real)
                       ((Im:real^2->real) (y:real^2))))
                       ((real_div:real->real->real)
                        ((sqrt:real->real)
                        ((real_mul:real->real->real) (x:real)
                        ((real_sub:real->real->real)
                         ((vector_norm:real^2->real) (y:real^2))
                        ((Re:real^2->real) (y:real^2)))))
                       ((sqrt:real->real) ((real_of_num:num->real)2)))) =
                      (complex:real#real->real^2)
                      ((real_mul:real->real->real)
                       ((sqrt:real->real) (x:real))
                       ((sqrt:real->real)
                       ((real_div:real->real->real)
                        ((real_add:real->real->real)
                         ((vector_norm:real^2->real) (y:real^2))
                        ((Re:real^2->real) (y:real^2)))
                       ((real_of_num:num->real)2))),
                       (real_mul:real->real->real)
                       ((real_div:real->real->real)
                        ((Im:real^2->real) (y:real^2))
                       ((real_abs:real->real)
                       ((Im:real^2->real) (y:real^2))))
                       ((real_mul:real->real->real)
                        ((sqrt:real->real) (x:real))
                       ((real_div:real->real->real)
                        ((sqrt:real->real)
                        ((real_sub:real->real->real)
                         ((vector_norm:real^2->real) (y:real^2))
                        ((Re:real^2->real) (y:real^2))))
                       ((sqrt:real->real) ((real_of_num:num->real)2))))) [160]
                  proof
                    assume (sqrt:real->real)
                           ((real_div:real->real->real)
                            ((real_mul:real->real->real) (x:real)
                            ((real_add:real->real->real)
                             ((vector_norm:real^2->real) (y:real^2))
                            ((Re:real^2->real) (y:real^2))))
                           ((real_of_num:num->real)2)) =
                           (real_div:real->real->real)
                           ((sqrt:real->real)
                           ((real_mul:real->real->real) (x:real)
                           ((real_add:real->real->real)
                            ((vector_norm:real^2->real) (y:real^2))
                           ((Re:real^2->real) (y:real^2)))))
                           ((sqrt:real->real)
                           ((real_of_num:num->real)2)) [161];
                    (sqrt:real->real)
                    ((real_div:real->real->real)
                     ((real_add:real->real->real)
                      ((vector_norm:real^2->real) (y:real^2))
                     ((Re:real^2->real) (y:real^2)))
                    ((real_of_num:num->real)2)) =
                    (real_div:real->real->real)
                    ((sqrt:real->real)
                    ((real_add:real->real->real)
                     ((vector_norm:real^2->real) (y:real^2))
                    ((Re:real^2->real) (y:real^2))))
                    ((sqrt:real->real) ((real_of_num:num->real)2)) [162]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [SQRT_DIV]),3,133,132,137,149,152,155,158,161;
                    (sqrt:real->real)
                    ((real_div:real->real->real)
                     ((real_add:real->real->real)
                      ((vector_norm:real^2->real) (y:real^2))
                     ((Re:real^2->real) (y:real^2)))
                    ((real_of_num:num->real)2)) =
                    (real_div:real->real->real)
                    ((sqrt:real->real)
                    ((real_add:real->real->real)
                     ((vector_norm:real^2->real) (y:real^2))
                    ((Re:real^2->real) (y:real^2))))
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                    ==> (complex:real#real->real^2)
                        ((sqrt:real->real)
                         ((real_div:real->real->real)
                          ((real_mul:real->real->real) (x:real)
                          ((real_add:real->real->real)
                           ((vector_norm:real^2->real) (y:real^2))
                          ((Re:real^2->real) (y:real^2))))
                         ((real_of_num:num->real)2)),
                         (real_mul:real->real->real)
                         ((real_div:real->real->real)
                          ((Im:real^2->real) (y:real^2))
                         ((real_abs:real->real)
                         ((Im:real^2->real) (y:real^2))))
                         ((real_div:real->real->real)
                          ((sqrt:real->real)
                          ((real_mul:real->real->real) (x:real)
                          ((real_sub:real->real->real)
                           ((vector_norm:real^2->real) (y:real^2))
                          ((Re:real^2->real) (y:real^2)))))
                         ((sqrt:real->real) ((real_of_num:num->real)2)))) =
                        (complex:real#real->real^2)
                        ((real_mul:real->real->real)
                         ((sqrt:real->real) (x:real))
                         ((sqrt:real->real)
                         ((real_div:real->real->real)
                          ((real_add:real->real->real)
                           ((vector_norm:real^2->real) (y:real^2))
                          ((Re:real^2->real) (y:real^2)))
                         ((real_of_num:num->real)2))),
                         (real_mul:real->real->real)
                         ((real_div:real->real->real)
                          ((Im:real^2->real) (y:real^2))
                         ((real_abs:real->real)
                         ((Im:real^2->real) (y:real^2))))
                         ((real_mul:real->real->real)
                          ((sqrt:real->real) (x:real))
                         ((real_div:real->real->real)
                          ((sqrt:real->real)
                          ((real_sub:real->real->real)
                           ((vector_norm:real^2->real) (y:real^2))
                          ((Re:real^2->real) (y:real^2))))
                         ((sqrt:real->real) ((real_of_num:num->real)2))))) [163]
                    proof
                      assume (sqrt:real->real)
                             ((real_div:real->real->real)
                              ((real_add:real->real->real)
                               ((vector_norm:real^2->real) (y:real^2))
                              ((Re:real^2->real) (y:real^2)))
                             ((real_of_num:num->real)2)) =
                             (real_div:real->real->real)
                             ((sqrt:real->real)
                             ((real_add:real->real->real)
                              ((vector_norm:real^2->real) (y:real^2))
                             ((Re:real^2->real) (y:real^2))))
                             ((sqrt:real->real)
                             ((real_of_num:num->real)2)) [164];
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      (x:real)
                      ==> (complex:real#real->real^2)
                          ((real_div:real->real->real)
                           ((sqrt:real->real)
                           ((real_mul:real->real->real) (x:real)
                           ((real_add:real->real->real)
                            ((vector_norm:real^2->real) (y:real^2))
                           ((Re:real^2->real) (y:real^2)))))
                           ((sqrt:real->real)
                           ((real_of_num:num->real)2)),
                           (real_mul:real->real->real)
                           ((real_div:real->real->real)
                            ((Im:real^2->real) (y:real^2))
                           ((real_abs:real->real)
                           ((Im:real^2->real) (y:real^2))))
                           ((real_div:real->real->real)
                            ((sqrt:real->real)
                            ((real_mul:real->real->real) (x:real)
                            ((real_sub:real->real->real)
                             ((vector_norm:real^2->real) (y:real^2))
                            ((Re:real^2->real) (y:real^2)))))
                           ((sqrt:real->real)
                           ((real_of_num:num->real)2)))) =
                          (complex:real#real->real^2)
                          ((real_mul:real->real->real)
                           ((sqrt:real->real) (x:real))
                           ((real_div:real->real->real)
                            ((sqrt:real->real)
                            ((real_add:real->real->real)
                             ((vector_norm:real^2->real) (y:real^2))
                            ((Re:real^2->real) (y:real^2))))
                           ((sqrt:real->real)
                           ((real_of_num:num->real)2))),
                           (real_mul:real->real->real)
                           ((real_div:real->real->real)
                            ((Im:real^2->real) (y:real^2))
                           ((real_abs:real->real)
                           ((Im:real^2->real) (y:real^2))))
                           ((real_mul:real->real->real)
                            ((sqrt:real->real) (x:real))
                           ((real_div:real->real->real)
                            ((sqrt:real->real)
                            ((real_sub:real->real->real)
                             ((vector_norm:real^2->real) (y:real^2))
                            ((Re:real^2->real) (y:real^2))))
                           ((sqrt:real->real)
                           ((real_of_num:num->real)2))))) [165]
                      proof
                        assume (real_le:real->real->bool)
                               ((real_of_num:num->real)0)
                               (x:real) [166];
                        (real_mul:real->real->real)
                        ((sqrt:real->real) (x:real))
                        ((real_div:real->real->real)
                         ((sqrt:real->real)
                         ((real_add:real->real->real)
                          ((vector_norm:real^2->real) (y:real^2))
                         ((Re:real^2->real) (y:real^2))))
                        ((sqrt:real->real) ((real_of_num:num->real)2))) =
                        (real_div:real->real->real)
                        ((real_mul:real->real->real)
                         ((sqrt:real->real) (x:real))
                        ((sqrt:real->real)
                        ((real_add:real->real->real)
                         ((vector_norm:real^2->real) (y:real^2))
                        ((Re:real^2->real) (y:real^2)))))
                        ((sqrt:real->real) ((real_of_num:num->real)2)) [167]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),3,133,132,137,149,152,155,158,161,164,166;
                        (real_mul:real->real->real)
                        ((sqrt:real->real) (x:real))
                        ((real_div:real->real->real)
                         ((sqrt:real->real)
                         ((real_add:real->real->real)
                          ((vector_norm:real^2->real) (y:real^2))
                         ((Re:real^2->real) (y:real^2))))
                        ((sqrt:real->real) ((real_of_num:num->real)2))) =
                        (real_div:real->real->real)
                        ((real_mul:real->real->real)
                         ((sqrt:real->real) (x:real))
                        ((sqrt:real->real)
                        ((real_add:real->real->real)
                         ((vector_norm:real^2->real) (y:real^2))
                        ((Re:real^2->real) (y:real^2)))))
                        ((sqrt:real->real) ((real_of_num:num->real)2))
                        ==> (real_div:real->real->real)
                            ((sqrt:real->real)
                            ((real_mul:real->real->real) (x:real)
                            ((real_add:real->real->real)
                             ((vector_norm:real^2->real) (y:real^2))
                            ((Re:real^2->real) (y:real^2)))))
                            ((sqrt:real->real)
                            ((real_of_num:num->real)2)) =
                            (real_mul:real->real->real)
                            ((sqrt:real->real) (x:real))
                            ((real_div:real->real->real)
                             ((sqrt:real->real)
                             ((real_add:real->real->real)
                              ((vector_norm:real^2->real) (y:real^2))
                             ((Re:real^2->real) (y:real^2))))
                            ((sqrt:real->real)
                            ((real_of_num:num->real)2))) [168]
                        proof
                          assume (real_mul:real->real->real)
                                 ((sqrt:real->real) (x:real))
                                 ((real_div:real->real->real)
                                  ((sqrt:real->real)
                                  ((real_add:real->real->real)
                                   ((vector_norm:real^2->real)
                                   (y:real^2))
                                  ((Re:real^2->real) (y:real^2))))
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)2))) =
                                 (real_div:real->real->real)
                                 ((real_mul:real->real->real)
                                  ((sqrt:real->real) (x:real))
                                 ((sqrt:real->real)
                                 ((real_add:real->real->real)
                                  ((vector_norm:real^2->real)
                                  (y:real^2))
                                 ((Re:real^2->real) (y:real^2)))))
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)2)) [169];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SQRT_MUL; NORM_RE_ADD]),3,133,132,137,149,152,155,158,161,164,166,169;
                        (real_div:real->real->real)
                        ((sqrt:real->real)
                        ((real_mul:real->real->real) (x:real)
                        ((real_add:real->real->real)
                         ((vector_norm:real^2->real) (y:real^2))
                        ((Re:real^2->real) (y:real^2)))))
                        ((sqrt:real->real) ((real_of_num:num->real)2)) =
                        (real_mul:real->real->real)
                        ((sqrt:real->real) (x:real))
                        ((real_div:real->real->real)
                         ((sqrt:real->real)
                         ((real_add:real->real->real)
                          ((vector_norm:real^2->real) (y:real^2))
                         ((Re:real^2->real) (y:real^2))))
                        ((sqrt:real->real) ((real_of_num:num->real)2))) [170] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "sqrt x * sqrt (norm y + Re y) / sqrt (&2) =\n        (sqrt x * sqrt (norm y + Re y)) / sqrt (&2)")
  ASSUME_TAC),3,133,132,137,149,152,155,158,161,164,166,167,168;
                        (real_mul:real->real->real)
                        ((real_div:real->real->real)
                         ((Im:real^2->real) (y:real^2))
                        ((real_abs:real->real)
                        ((Im:real^2->real) (y:real^2))))
                        ((real_mul:real->real->real)
                         ((sqrt:real->real) (x:real))
                        ((real_div:real->real->real)
                         ((sqrt:real->real)
                         ((real_sub:real->real->real)
                          ((vector_norm:real^2->real) (y:real^2))
                         ((Re:real^2->real) (y:real^2))))
                        ((sqrt:real->real) ((real_of_num:num->real)2)))) =
                        (real_mul:real->real->real)
                        ((real_div:real->real->real)
                         ((Im:real^2->real) (y:real^2))
                        ((real_abs:real->real)
                        ((Im:real^2->real) (y:real^2))))
                        ((real_div:real->real->real)
                         ((real_mul:real->real->real)
                          ((sqrt:real->real) (x:real))
                         ((sqrt:real->real)
                         ((real_sub:real->real->real)
                          ((vector_norm:real^2->real) (y:real^2))
                         ((Re:real^2->real) (y:real^2)))))
                        ((sqrt:real->real) ((real_of_num:num->real)2))) [171]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),3,133,132,137,149,152,155,158,161,164,166;
                        (real_mul:real->real->real)
                        ((real_div:real->real->real)
                         ((Im:real^2->real) (y:real^2))
                        ((real_abs:real->real)
                        ((Im:real^2->real) (y:real^2))))
                        ((real_mul:real->real->real)
                         ((sqrt:real->real) (x:real))
                        ((real_div:real->real->real)
                         ((sqrt:real->real)
                         ((real_sub:real->real->real)
                          ((vector_norm:real^2->real) (y:real^2))
                         ((Re:real^2->real) (y:real^2))))
                        ((sqrt:real->real) ((real_of_num:num->real)2)))) =
                        (real_mul:real->real->real)
                        ((real_div:real->real->real)
                         ((Im:real^2->real) (y:real^2))
                        ((real_abs:real->real)
                        ((Im:real^2->real) (y:real^2))))
                        ((real_div:real->real->real)
                         ((real_mul:real->real->real)
                          ((sqrt:real->real) (x:real))
                         ((sqrt:real->real)
                         ((real_sub:real->real->real)
                          ((vector_norm:real^2->real) (y:real^2))
                         ((Re:real^2->real) (y:real^2)))))
                        ((sqrt:real->real) ((real_of_num:num->real)2)))
                        ==> (real_mul:real->real->real)
                            ((real_div:real->real->real)
                             ((Im:real^2->real) (y:real^2))
                            ((real_abs:real->real)
                            ((Im:real^2->real) (y:real^2))))
                            ((real_div:real->real->real)
                             ((sqrt:real->real)
                             ((real_mul:real->real->real) (x:real)
                             ((real_sub:real->real->real)
                              ((vector_norm:real^2->real) (y:real^2))
                             ((Re:real^2->real) (y:real^2)))))
                            ((sqrt:real->real)
                            ((real_of_num:num->real)2))) =
                            (real_mul:real->real->real)
                            ((real_div:real->real->real)
                             ((Im:real^2->real) (y:real^2))
                            ((real_abs:real->real)
                            ((Im:real^2->real) (y:real^2))))
                            ((real_mul:real->real->real)
                             ((sqrt:real->real) (x:real))
                            ((real_div:real->real->real)
                             ((sqrt:real->real)
                             ((real_sub:real->real->real)
                              ((vector_norm:real^2->real) (y:real^2))
                             ((Re:real^2->real) (y:real^2))))
                            ((sqrt:real->real)
                            ((real_of_num:num->real)2)))) [172]
                        proof
                          assume (real_mul:real->real->real)
                                 ((real_div:real->real->real)
                                  ((Im:real^2->real) (y:real^2))
                                 ((real_abs:real->real)
                                 ((Im:real^2->real) (y:real^2))))
                                 ((real_mul:real->real->real)
                                  ((sqrt:real->real) (x:real))
                                 ((real_div:real->real->real)
                                  ((sqrt:real->real)
                                  ((real_sub:real->real->real)
                                   ((vector_norm:real^2->real)
                                   (y:real^2))
                                  ((Re:real^2->real) (y:real^2))))
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)2)))) =
                                 (real_mul:real->real->real)
                                 ((real_div:real->real->real)
                                  ((Im:real^2->real) (y:real^2))
                                 ((real_abs:real->real)
                                 ((Im:real^2->real) (y:real^2))))
                                 ((real_div:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((sqrt:real->real) (x:real))
                                  ((sqrt:real->real)
                                  ((real_sub:real->real->real)
                                   ((vector_norm:real^2->real)
                                   (y:real^2))
                                  ((Re:real^2->real) (y:real^2)))))
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)2))) [173];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SQRT_MUL; NORM_RE_SUB]),3,133,132,137,149,152,155,158,161,164,166,173;
                        (real_mul:real->real->real)
                        ((real_div:real->real->real)
                         ((Im:real^2->real) (y:real^2))
                        ((real_abs:real->real)
                        ((Im:real^2->real) (y:real^2))))
                        ((real_div:real->real->real)
                         ((sqrt:real->real)
                         ((real_mul:real->real->real) (x:real)
                         ((real_sub:real->real->real)
                          ((vector_norm:real^2->real) (y:real^2))
                         ((Re:real^2->real) (y:real^2)))))
                        ((sqrt:real->real) ((real_of_num:num->real)2))) =
                        (real_mul:real->real->real)
                        ((real_div:real->real->real)
                         ((Im:real^2->real) (y:real^2))
                        ((real_abs:real->real)
                        ((Im:real^2->real) (y:real^2))))
                        ((real_mul:real->real->real)
                         ((sqrt:real->real) (x:real))
                        ((real_div:real->real->real)
                         ((sqrt:real->real)
                         ((real_sub:real->real->real)
                          ((vector_norm:real^2->real) (y:real^2))
                         ((Re:real^2->real) (y:real^2))))
                        ((sqrt:real->real) ((real_of_num:num->real)2)))) [174] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "Im y/abs(Im y) * sqrt x * sqrt (norm y-Re y) / sqrt(&2) =\n        Im y/abs (Im y) * (sqrt x * sqrt (norm y - Re y))/sqrt(&2)")
  ASSUME_TAC),3,133,132,137,149,152,155,158,161,164,166,171,172;
                        (real_div:real->real->real)
                        ((sqrt:real->real)
                        ((real_mul:real->real->real) (x:real)
                        ((real_add:real->real->real)
                         ((vector_norm:real^2->real) (y:real^2))
                        ((Re:real^2->real) (y:real^2)))))
                        ((sqrt:real->real) ((real_of_num:num->real)2)) =
                        (real_mul:real->real->real)
                        ((sqrt:real->real) (x:real))
                        ((real_div:real->real->real)
                         ((sqrt:real->real)
                         ((real_add:real->real->real)
                          ((vector_norm:real^2->real) (y:real^2))
                         ((Re:real^2->real) (y:real^2))))
                        ((sqrt:real->real) ((real_of_num:num->real)2))) /\
                        (real_mul:real->real->real)
                        ((real_div:real->real->real)
                         ((Im:real^2->real) (y:real^2))
                        ((real_abs:real->real)
                        ((Im:real^2->real) (y:real^2))))
                        ((real_div:real->real->real)
                         ((sqrt:real->real)
                         ((real_mul:real->real->real) (x:real)
                         ((real_sub:real->real->real)
                          ((vector_norm:real^2->real) (y:real^2))
                         ((Re:real^2->real) (y:real^2)))))
                        ((sqrt:real->real) ((real_of_num:num->real)2))) =
                        (real_mul:real->real->real)
                        ((real_div:real->real->real)
                         ((Im:real^2->real) (y:real^2))
                        ((real_abs:real->real)
                        ((Im:real^2->real) (y:real^2))))
                        ((real_mul:real->real->real)
                         ((sqrt:real->real) (x:real))
                        ((real_div:real->real->real)
                         ((sqrt:real->real)
                         ((real_sub:real->real->real)
                          ((vector_norm:real^2->real) (y:real^2))
                         ((Re:real^2->real) (y:real^2))))
                        ((sqrt:real->real) ((real_of_num:num->real)2)))) [175]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,133,132,137,149,152,155,158,161,164,166,170,174;
                        (Re:real^2->real)
                        ((complex:real#real->real^2)
                        ((real_div:real->real->real)
                         ((sqrt:real->real)
                         ((real_mul:real->real->real) (x:real)
                         ((real_add:real->real->real)
                          ((vector_norm:real^2->real) (y:real^2))
                         ((Re:real^2->real) (y:real^2)))))
                         ((sqrt:real->real) ((real_of_num:num->real)2)),
                         (real_mul:real->real->real)
                         ((real_div:real->real->real)
                          ((Im:real^2->real) (y:real^2))
                         ((real_abs:real->real)
                         ((Im:real^2->real) (y:real^2))))
                         ((real_div:real->real->real)
                          ((sqrt:real->real)
                          ((real_mul:real->real->real) (x:real)
                          ((real_sub:real->real->real)
                           ((vector_norm:real^2->real) (y:real^2))
                          ((Re:real^2->real) (y:real^2)))))
                         ((sqrt:real->real) ((real_of_num:num->real)2))))) =
                        (Re:real^2->real)
                        ((complex:real#real->real^2)
                        ((real_mul:real->real->real)
                         ((sqrt:real->real) (x:real))
                         ((real_div:real->real->real)
                          ((sqrt:real->real)
                          ((real_add:real->real->real)
                           ((vector_norm:real^2->real) (y:real^2))
                          ((Re:real^2->real) (y:real^2))))
                         ((sqrt:real->real) ((real_of_num:num->real)2))),
                         (real_mul:real->real->real)
                         ((real_div:real->real->real)
                          ((Im:real^2->real) (y:real^2))
                         ((real_abs:real->real)
                         ((Im:real^2->real) (y:real^2))))
                         ((real_mul:real->real->real)
                          ((sqrt:real->real) (x:real))
                         ((real_div:real->real->real)
                          ((sqrt:real->real)
                          ((real_sub:real->real->real)
                           ((vector_norm:real^2->real) (y:real^2))
                          ((Re:real^2->real) (y:real^2))))
                         ((sqrt:real->real) ((real_of_num:num->real)2)))))) /\
                        (Im:real^2->real)
                        ((complex:real#real->real^2)
                        ((real_div:real->real->real)
                         ((sqrt:real->real)
                         ((real_mul:real->real->real) (x:real)
                         ((real_add:real->real->real)
                          ((vector_norm:real^2->real) (y:real^2))
                         ((Re:real^2->real) (y:real^2)))))
                         ((sqrt:real->real) ((real_of_num:num->real)2)),
                         (real_mul:real->real->real)
                         ((real_div:real->real->real)
                          ((Im:real^2->real) (y:real^2))
                         ((real_abs:real->real)
                         ((Im:real^2->real) (y:real^2))))
                         ((real_div:real->real->real)
                          ((sqrt:real->real)
                          ((real_mul:real->real->real) (x:real)
                          ((real_sub:real->real->real)
                           ((vector_norm:real^2->real) (y:real^2))
                          ((Re:real^2->real) (y:real^2)))))
                         ((sqrt:real->real) ((real_of_num:num->real)2))))) =
                        (Im:real^2->real)
                        ((complex:real#real->real^2)
                        ((real_mul:real->real->real)
                         ((sqrt:real->real) (x:real))
                         ((real_div:real->real->real)
                          ((sqrt:real->real)
                          ((real_add:real->real->real)
                           ((vector_norm:real^2->real) (y:real^2))
                          ((Re:real^2->real) (y:real^2))))
                         ((sqrt:real->real) ((real_of_num:num->real)2))),
                         (real_mul:real->real->real)
                         ((real_div:real->real->real)
                          ((Im:real^2->real) (y:real^2))
                         ((real_abs:real->real)
                         ((Im:real^2->real) (y:real^2))))
                         ((real_mul:real->real->real)
                          ((sqrt:real->real) (x:real))
                         ((real_div:real->real->real)
                          ((sqrt:real->real)
                          ((real_sub:real->real->real)
                           ((vector_norm:real^2->real) (y:real^2))
                          ((Re:real^2->real) (y:real^2))))
                         ((sqrt:real->real) ((real_of_num:num->real)2)))))) [176]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [RE; IM]),3,133,132,137,149,152,155,158,161,164,166,175;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [COMPLEX_EQ]),3,133,132,137,149,152,155,158,161,164,166,176;
                      (complex:real#real->real^2)
                      ((real_div:real->real->real)
                       ((sqrt:real->real)
                       ((real_mul:real->real->real) (x:real)
                       ((real_add:real->real->real)
                        ((vector_norm:real^2->real) (y:real^2))
                       ((Re:real^2->real) (y:real^2)))))
                       ((sqrt:real->real) ((real_of_num:num->real)2)),
                       (real_mul:real->real->real)
                       ((real_div:real->real->real)
                        ((Im:real^2->real) (y:real^2))
                       ((real_abs:real->real)
                       ((Im:real^2->real) (y:real^2))))
                       ((real_div:real->real->real)
                        ((sqrt:real->real)
                        ((real_mul:real->real->real) (x:real)
                        ((real_sub:real->real->real)
                         ((vector_norm:real^2->real) (y:real^2))
                        ((Re:real^2->real) (y:real^2)))))
                       ((sqrt:real->real) ((real_of_num:num->real)2)))) =
                      (complex:real#real->real^2)
                      ((real_mul:real->real->real)
                       ((sqrt:real->real) (x:real))
                       ((real_div:real->real->real)
                        ((sqrt:real->real)
                        ((real_add:real->real->real)
                         ((vector_norm:real^2->real) (y:real^2))
                        ((Re:real^2->real) (y:real^2))))
                       ((sqrt:real->real) ((real_of_num:num->real)2))),
                       (real_mul:real->real->real)
                       ((real_div:real->real->real)
                        ((Im:real^2->real) (y:real^2))
                       ((real_abs:real->real)
                       ((Im:real^2->real) (y:real^2))))
                       ((real_mul:real->real->real)
                        ((sqrt:real->real) (x:real))
                       ((real_div:real->real->real)
                        ((sqrt:real->real)
                        ((real_sub:real->real->real)
                         ((vector_norm:real^2->real) (y:real^2))
                        ((Re:real^2->real) (y:real^2))))
                       ((sqrt:real->real) ((real_of_num:num->real)2))))) [177]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 <= x") ASSUME_TAC),3,133,132,137,149,152,155,158,161,164,135,165;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),3,133,132,137,149,152,155,158,161,164,177;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "sqrt ((norm y + Re y) / &2) =\n      sqrt (norm y + Re y) / sqrt (&2)")
  ASSUME_TAC),3,133,132,137,149,152,155,158,161,162,163;
                  (complex:real#real->real^2)
                  ((sqrt:real->real)
                   ((real_div:real->real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((real_add:real->real->real)
                     ((vector_norm:real^2->real) (y:real^2))
                    ((Re:real^2->real) (y:real^2))))
                   ((real_of_num:num->real)2)),
                   (real_mul:real->real->real)
                   ((real_div:real->real->real)
                    ((Im:real^2->real) (y:real^2))
                   ((real_abs:real->real)
                   ((Im:real^2->real) (y:real^2))))
                   ((real_div:real->real->real)
                    ((sqrt:real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((real_sub:real->real->real)
                     ((vector_norm:real^2->real) (y:real^2))
                    ((Re:real^2->real) (y:real^2)))))
                   ((sqrt:real->real) ((real_of_num:num->real)2)))) =
                  (complex:real#real->real^2)
                  ((real_mul:real->real->real)
                   ((sqrt:real->real) (x:real))
                   ((sqrt:real->real)
                   ((real_div:real->real->real)
                    ((real_add:real->real->real)
                     ((vector_norm:real^2->real) (y:real^2))
                    ((Re:real^2->real) (y:real^2)))
                   ((real_of_num:num->real)2))),
                   (real_mul:real->real->real)
                   ((real_div:real->real->real)
                    ((Im:real^2->real) (y:real^2))
                   ((real_abs:real->real)
                   ((Im:real^2->real) (y:real^2))))
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) (x:real))
                   ((real_div:real->real->real)
                    ((sqrt:real->real)
                    ((real_sub:real->real->real)
                     ((vector_norm:real^2->real) (y:real^2))
                    ((Re:real^2->real) (y:real^2))))
                   ((sqrt:real->real) ((real_of_num:num->real)2))))) [178] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "sqrt ((x * (norm y + Re y)) / &2) =\n      sqrt (x * (norm y + Re y)) / sqrt (&2)")
  ASSUME_TAC),3,133,132,137,149,152,155,158,159,160;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),3,133,132,137,149,152,155,158,178;
                (complex:real#real->real^2)
                ((sqrt:real->real)
                 ((real_div:real->real->real)
                  ((real_mul:real->real->real) (x:real)
                  ((real_add:real->real->real)
                   ((vector_norm:real^2->real) (y:real^2))
                  ((Re:real^2->real) (y:real^2))))
                 ((real_of_num:num->real)2)),
                 (real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((Im:real^2->real) (y:real^2))
                 ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
                 ((real_div:real->real->real)
                  ((sqrt:real->real)
                  ((real_mul:real->real->real) (x:real)
                  ((real_sub:real->real->real)
                   ((vector_norm:real^2->real) (y:real^2))
                  ((Re:real^2->real) (y:real^2)))))
                 ((sqrt:real->real) ((real_of_num:num->real)2)))) =
                (complex:real#real->real^2)
                ((real_mul:real->real->real)
                 ((sqrt:real->real) (x:real))
                 ((sqrt:real->real)
                 ((real_div:real->real->real)
                  ((real_add:real->real->real)
                   ((vector_norm:real^2->real) (y:real^2))
                  ((Re:real^2->real) (y:real^2)))
                 ((real_of_num:num->real)2))),
                 (real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((Im:real^2->real) (y:real^2))
                 ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
                 ((real_mul:real->real->real)
                  ((sqrt:real->real) (x:real))
                 ((sqrt:real->real)
                 ((real_div:real->real->real)
                  ((real_sub:real->real->real)
                   ((vector_norm:real^2->real) (y:real^2))
                  ((Re:real^2->real) (y:real^2)))
                 ((real_of_num:num->real)2))))) [179] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "sqrt ((norm y - Re y) / &2) =\n      sqrt (norm y - Re y) / sqrt (&2)")
  ASSUME_TAC),3,133,132,137,149,152,155,156,157;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),3,133,132,137,149,152,155,179;
              (complex:real#real->real^2)
              ((sqrt:real->real)
               ((real_div:real->real->real)
                ((real_mul:real->real->real) (x:real)
                ((real_add:real->real->real)
                 ((vector_norm:real^2->real) (y:real^2))
                ((Re:real^2->real) (y:real^2))))
               ((real_of_num:num->real)2)),
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((Im:real^2->real) (y:real^2))
               ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
               ((sqrt:real->real)
               ((real_div:real->real->real)
                ((real_mul:real->real->real) (x:real)
                ((real_sub:real->real->real)
                 ((vector_norm:real^2->real) (y:real^2))
                ((Re:real^2->real) (y:real^2))))
               ((real_of_num:num->real)2)))) =
              (complex:real#real->real^2)
              ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
               ((sqrt:real->real)
               ((real_div:real->real->real)
                ((real_add:real->real->real)
                 ((vector_norm:real^2->real) (y:real^2))
                ((Re:real^2->real) (y:real^2)))
               ((real_of_num:num->real)2))),
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((Im:real^2->real) (y:real^2))
               ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
               ((real_mul:real->real->real)
                ((sqrt:real->real) (x:real))
               ((sqrt:real->real)
               ((real_div:real->real->real)
                ((real_sub:real->real->real)
                 ((vector_norm:real^2->real) (y:real^2))
                ((Re:real^2->real) (y:real^2)))
               ((real_of_num:num->real)2))))) [180] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "sqrt ((x * (norm y - Re y)) / &2) =\n      sqrt (x * (norm y - Re y)) / sqrt (&2)")
  ASSUME_TAC),3,133,132,137,149,152,153,154;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),3,133,132,137,149,152,180;
            (complex:real#real->real^2)
            ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_mul:real->real->real) (x:real)
              ((real_add:real->real->real)
               ((vector_norm:real^2->real) (y:real^2))
              ((Re:real^2->real) (y:real^2))))
             ((real_of_num:num->real)2)),
             (real_mul:real->real->real)
             ((real_div:real->real->real)
              ((Im:real^2->real) (y:real^2))
             ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_mul:real->real->real) (x:real)
              ((real_sub:real->real->real)
               ((vector_norm:real^2->real) (y:real^2))
              ((Re:real^2->real) (y:real^2))))
             ((real_of_num:num->real)2)))) =
            (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_add:real->real->real)
               ((vector_norm:real^2->real) (y:real^2))
              ((Re:real^2->real) (y:real^2)))
             ((real_of_num:num->real)2))),
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((real_mul:real->real->real)
              ((real_div:real->real->real)
               ((Im:real^2->real) (y:real^2))
              ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_sub:real->real->real)
               ((vector_norm:real^2->real) (y:real^2))
              ((Re:real^2->real) (y:real^2)))
             ((real_of_num:num->real)2))))) [181] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "sqrt x * Im y / abs(Im y) * sqrt ((norm y-Re y) / &2) =\n      Im y / abs (Im y) * sqrt x * sqrt ((norm y - Re y) / &2)")
  ASSUME_TAC),3,133,132,137,149,150,151;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),3,133,132,137,149,181;
          (complex:real#real->real^2)
          ((sqrt:real->real)
           ((real_div:real->real->real)
            ((real_mul:real->real->real) (x:real)
            ((real_add:real->real->real)
             ((vector_norm:real^2->real) (y:real^2))
            ((Re:real^2->real) (y:real^2))))
           ((real_of_num:num->real)2)),
           (real_mul:real->real->real)
           ((real_div:real->real->real)
            ((real_mul:real->real->real) (x:real)
            ((Im:real^2->real) (y:real^2)))
           ((real_mul:real->real->real) (x:real)
           ((real_abs:real->real) ((Im:real^2->real) (y:real^2)))))
           ((sqrt:real->real)
           ((real_div:real->real->real)
            ((real_mul:real->real->real) (x:real)
            ((real_sub:real->real->real)
             ((vector_norm:real^2->real) (y:real^2))
            ((Re:real^2->real) (y:real^2))))
           ((real_of_num:num->real)2)))) =
          (complex:real#real->real^2)
          ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((sqrt:real->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((vector_norm:real^2->real) (y:real^2))
            ((Re:real^2->real) (y:real^2)))
           ((real_of_num:num->real)2))),
           (real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((real_mul:real->real->real)
            ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
            ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
           ((sqrt:real->real)
           ((real_div:real->real->real)
            ((real_sub:real->real->real)
             ((vector_norm:real^2->real) (y:real^2))
            ((Re:real^2->real) (y:real^2)))
           ((real_of_num:num->real)2))))) [182] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(x*Im y) / (x*abs(Im y)) = Im y / abs(Im y)")
  ASSUME_TAC),3,133,132,137,147,148;
          (complex:real#real->real^2)
          ((sqrt:real->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (x:real)
             ((vector_norm:real^2->real) (y:real^2)))
            ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2))))
           ((real_of_num:num->real)2)),
           (real_mul:real->real->real)
           ((real_div:real->real->real)
            ((real_mul:real->real->real) (x:real)
            ((Im:real^2->real) (y:real^2)))
           ((real_mul:real->real->real) (x:real)
           ((real_abs:real->real) ((Im:real^2->real) (y:real^2)))))
           ((sqrt:real->real)
           ((real_div:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) (x:real)
             ((vector_norm:real^2->real) (y:real^2)))
            ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2))))
           ((real_of_num:num->real)2)))) =
          (complex:real#real->real^2)
          ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((sqrt:real->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((vector_norm:real^2->real) (y:real^2))
            ((Re:real^2->real) (y:real^2)))
           ((real_of_num:num->real)2))),
           (real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((real_mul:real->real->real)
            ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
            ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
           ((sqrt:real->real)
           ((real_div:real->real->real)
            ((real_sub:real->real->real)
             ((vector_norm:real^2->real) (y:real^2))
            ((Re:real^2->real) (y:real^2)))
           ((real_of_num:num->real)2))))) [183]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [GSYM REAL_ADD_LDISTRIB; GSYM REAL_SUB_LDISTRIB]),3,133,132,137,182;
          (complex:real#real->real^2)
          ((sqrt:real->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (x:real)
             ((vector_norm:real^2->real) (y:real^2)))
            ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2))))
           ((real_of_num:num->real)2)),
           (real_mul:real->real->real)
           ((real_div:real->real->real)
            ((real_mul:real->real->real) (x:real)
            ((Im:real^2->real) (y:real^2)))
           ((real_mul:real->real->real)
            ((real_abs:real->real) (x:real))
           ((real_abs:real->real) ((Im:real^2->real) (y:real^2)))))
           ((sqrt:real->real)
           ((real_div:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) (x:real)
             ((vector_norm:real^2->real) (y:real^2)))
            ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2))))
           ((real_of_num:num->real)2)))) =
          (complex:real#real->real^2)
          ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((sqrt:real->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((vector_norm:real^2->real) (y:real^2))
            ((Re:real^2->real) (y:real^2)))
           ((real_of_num:num->real)2))),
           (real_mul:real->real->real) ((sqrt:real->real) (x:real))
           ((real_mul:real->real->real)
            ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
            ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
           ((sqrt:real->real)
           ((real_div:real->real->real)
            ((real_sub:real->real->real)
             ((vector_norm:real^2->real) (y:real^2))
            ((Re:real^2->real) (y:real^2)))
           ((real_of_num:num->real)2))))) [184]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM REAL_ABS_REFL]),3,133,132,137,183;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [REAL_ABS_MUL]),3,133,132,137,184;
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> (complex:real#real->real^2)
            ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_abs:real->real) (x:real))
               ((vector_norm:real^2->real) (y:real^2)))
              ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2))))
             ((real_of_num:num->real)2)),
             (real_mul:real->real->real)
             ((real_div:real->real->real)
              ((real_mul:real->real->real) (x:real)
              ((Im:real^2->real) (y:real^2)))
             ((real_abs:real->real)
             ((real_mul:real->real->real) (x:real)
             ((Im:real^2->real) (y:real^2)))))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_abs:real->real) (x:real))
               ((vector_norm:real^2->real) (y:real^2)))
              ((real_mul:real->real->real) (x:real)
              ((Re:real^2->real) (y:real^2))))
             ((real_of_num:num->real)2)))) =
            (complex:real#real->real^2)
            ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_add:real->real->real)
               ((vector_norm:real^2->real) (y:real^2))
              ((Re:real^2->real) (y:real^2)))
             ((real_of_num:num->real)2))),
             (real_mul:real->real->real) ((sqrt:real->real) (x:real))
             ((real_mul:real->real->real)
              ((real_div:real->real->real)
               ((Im:real^2->real) (y:real^2))
              ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
             ((sqrt:real->real)
             ((real_div:real->real->real)
              ((real_sub:real->real->real)
               ((vector_norm:real^2->real) (y:real^2))
              ((Re:real^2->real) (y:real^2)))
             ((real_of_num:num->real)2))))) [185]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [GSYM REAL_ABS_REFL]),3,133,132,136;
        (complex:real#real->real^2)
        ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_abs:real->real) (x:real))
           ((vector_norm:real^2->real) (y:real^2)))
          ((real_mul:real->real->real) (x:real)
          ((Re:real^2->real) (y:real^2))))
         ((real_of_num:num->real)2)),
         (real_mul:real->real->real)
         ((real_div:real->real->real)
          ((real_mul:real->real->real) (x:real)
          ((Im:real^2->real) (y:real^2)))
         ((real_abs:real->real)
         ((real_mul:real->real->real) (x:real)
         ((Im:real^2->real) (y:real^2)))))
         ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((real_abs:real->real) (x:real))
           ((vector_norm:real^2->real) (y:real^2)))
          ((real_mul:real->real->real) (x:real)
          ((Re:real^2->real) (y:real^2))))
         ((real_of_num:num->real)2)))) =
        (complex:real#real->real^2)
        ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
         ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_add:real->real->real)
           ((vector_norm:real^2->real) (y:real^2))
          ((Re:real^2->real) (y:real^2)))
         ((real_of_num:num->real)2))),
         (real_mul:real->real->real) ((sqrt:real->real) (x:real))
         ((real_mul:real->real->real)
          ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
         ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_sub:real->real->real)
           ((vector_norm:real^2->real) (y:real^2))
          ((Re:real^2->real) (y:real^2)))
         ((real_of_num:num->real)2))))) [186]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),3,133,132,135,185;
        (complex:real#real->real^2)
        ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_add:real->real->real)
           ((vector_norm:real^2->real) ((x:real) % (y:real^2)))
          ((real_mul:real->real->real) (x:real)
          ((Re:real^2->real) (y:real^2))))
         ((real_of_num:num->real)2)),
         (real_mul:real->real->real)
         ((real_div:real->real->real)
          ((real_mul:real->real->real) (x:real)
          ((Im:real^2->real) (y:real^2)))
         ((real_abs:real->real)
         ((real_mul:real->real->real) (x:real)
         ((Im:real^2->real) (y:real^2)))))
         ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_sub:real->real->real)
           ((vector_norm:real^2->real) ((x:real) % (y:real^2)))
          ((real_mul:real->real->real) (x:real)
          ((Re:real^2->real) (y:real^2))))
         ((real_of_num:num->real)2)))) =
        (complex:real#real->real^2)
        ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
         ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_add:real->real->real)
           ((vector_norm:real^2->real) (y:real^2))
          ((Re:real^2->real) (y:real^2)))
         ((real_of_num:num->real)2))),
         (real_mul:real->real->real) ((sqrt:real->real) (x:real))
         ((real_mul:real->real->real)
          ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
         ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_sub:real->real->real)
           ((vector_norm:real^2->real) (y:real^2))
          ((Re:real^2->real) (y:real^2)))
         ((real_of_num:num->real)2))))) [187]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [NORM_MUL]),3,133,132,135,186;
        (complex:real#real->real^2)
        ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_add:real->real->real)
           ((vector_norm:real^2->real)
           ((complex:real#real->real^2)
           ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2)),
            (real_mul:real->real->real) (x:real)
            ((Im:real^2->real) (y:real^2)))))
          ((real_mul:real->real->real) (x:real)
          ((Re:real^2->real) (y:real^2))))
         ((real_of_num:num->real)2)),
         (real_mul:real->real->real)
         ((real_div:real->real->real)
          ((real_mul:real->real->real) (x:real)
          ((Im:real^2->real) (y:real^2)))
         ((real_abs:real->real)
         ((real_mul:real->real->real) (x:real)
         ((Im:real^2->real) (y:real^2)))))
         ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_sub:real->real->real)
           ((vector_norm:real^2->real)
           ((complex:real#real->real^2)
           ((real_mul:real->real->real) (x:real)
            ((Re:real^2->real) (y:real^2)),
            (real_mul:real->real->real) (x:real)
            ((Im:real^2->real) (y:real^2)))))
          ((real_mul:real->real->real) (x:real)
          ((Re:real^2->real) (y:real^2))))
         ((real_of_num:num->real)2)))) =
        (complex:real#real->real^2)
        ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
         ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_add:real->real->real)
           ((vector_norm:real^2->real) (y:real^2))
          ((Re:real^2->real) (y:real^2)))
         ((real_of_num:num->real)2))),
         (real_mul:real->real->real) ((sqrt:real->real) (x:real))
         ((real_mul:real->real->real)
          ((real_div:real->real->real) ((Im:real^2->real) (y:real^2))
          ((real_abs:real->real) ((Im:real^2->real) (y:real^2))))
         ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_sub:real->real->real)
           ((vector_norm:real^2->real) (y:real^2))
          ((Re:real^2->real) (y:real^2)))
         ((real_of_num:num->real)2))))) [188] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM
     (REWRITE_RULE
        [CX_DEF;
        complex_mul;
        RE;
        IM;
        REAL_MUL_LZERO;
        REAL_ADD_RID;
        REAL_SUB_RZERO] COMPLEX_CMUL)]),3,133,132,135,187;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [IM; RE; REAL_MUL_RZERO; SQRT_MUL]),3,133,132,135,188;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP REAL_LT_IMP_LE))),3,133,132,134;
  qed
    by MIZ3_HOL_BRANCHES [""] 9 (REPEAT COND_CASES_TAC),3,4,11,75,84,92,104,113,122,131;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [csqrt;
  complex_mul;
  IM;
  RE;
  IM_CX;
  REAL_MUL_LZERO;
  REAL_ADD_RID;
  RE_CX;
  REAL_SUB_RZERO]),2;
|miz}));;

let CSQRT_MUL_LCX = Miz3_inline.prove
  (`!x y. &0 <= x ==> csqrt(Cx x * y) = Cx(sqrt x) * csqrt y`,
  ("@binding:Multivariate/cvectors.ml:181:4:CSQRT_MUL_LCX:0", {miz|forall x y. &0 <= x ==> csqrt (Cx x * y) = Cx (sqrt x) * csqrt y
proof
  now [first]
    let x be real;
    let y be real^2;
    assume &0 < x [hyp];
    thus csqrt (Cx x * y) = Cx (sqrt x) * csqrt y by ASM_SIMP_TAC [CSQRT_MUL_LCX_LT], hyp;
  end;
  now [second]
    let x be real;
    let y be real^2;
    assume &0 = x [hyp2];
    thus csqrt (Cx x * y) = Cx (sqrt x) * csqrt y by (EXPAND_TAC "x" THEN REWRITE_TAC [COMPLEX_MUL_LZERO; SQRT_0; CSQRT_0]), hyp2;
  end;
  forall x y.
      &0 < x \/ &0 = x ==> csqrt (Cx x * y) = Cx (sqrt x) * csqrt y [sufficient] by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [REAL_LE_LT], sufficient;
|miz}));;

let REAL_ADD_POW_2 = Miz3_inline.prove
  (`!x y:real. (x+y) pow 2 = x pow 2 + y pow 2 + &2 * x * y`,
  ("@binding:Multivariate/cvectors.ml:187:4:REAL_ADD_POW_2:0", {miz|forall x y. (x + y) pow 2 = x pow 2 + y pow 2 + &2 * x * y by REAL_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_POW_2 = Miz3_inline.prove
  (`!x y:complex. (x+y) pow 2 = x pow 2 + y pow 2 + Cx(&2) * x * y`,
  ("@binding:Multivariate/cvectors.ml:191:4:COMPLEX_ADD_POW_2:0", {miz|forall x y. (x + y) pow 2 = x pow 2 + y pow 2 + Cx (&2) * x * y by (REWRITE_TAC [COMPLEX_POW_2] THEN SIMPLE_COMPLEX_ARITH_TAC);
|miz}));;



(* ----------------------------------------------------------------------- *)
(* Additions to the topology library                                       *)
(* ----------------------------------------------------------------------- *)

 prioritize_vector ();;

(* Lemmas *)
let FINITE_INTER_ENUM = Miz3_inline.prove
  (`!s n. FINITE(s INTER (0..n))`,
  ("@binding:Multivariate/cvectors.ml:204:4:FINITE_INTER_ENUM:0", {miz|forall s n. FINITE (s INTER (0..n)) by MESON_TAC [FINITE_INTER; FINITE_NUMSEG];
|miz}));;

let NORM_PASTECART_GE1 = Miz3_inline.prove
  (`!x y. norm x <= norm (pastecart x y)`,
  ("@binding:Multivariate/cvectors.ml:208:4:NORM_PASTECART_GE1:0", {miz|!(x:real^?920520) (y:real^?920527). (norm x <= norm (pastecart x y)) by MESON_TAC [FSTCART_PASTECART; NORM_FSTCART];
|miz}));;

let NORM_PASTECART_GE2 = Miz3_inline.prove
  (`!x y. norm y <= norm (pastecart x y)`,
  ("@binding:Multivariate/cvectors.ml:212:4:NORM_PASTECART_GE2:0", {miz|!(x:real^?920551) (y:real^?920545). (norm y <= norm (pastecart x y)) by MESON_TAC [SNDCART_PASTECART; NORM_SNDCART];
|miz}));;

let SUMS_PASTECART = Miz3_inline.prove
  (`!s f1:num->real^N f2:num->real^M l1 l2. (f1 sums l1) s /\ (f2 sums l2) s
    <=> ((\x. pastecart (f1 x) (f2 x)) sums (pastecart l1 l2)) s`,
  ("@binding:Multivariate/cvectors.ml:216:4:SUMS_PASTECART:0", {miz|!s (f1:num->real^N) (f2:num->real^M) l1 l2. ((f1 sums l1) s /\ (f2 sums l2) s <=>
((\x. pastecart (f1 x) (f2 x)) sums pastecart l1 l2) s) by SIMP_TAC
  [sums; FINITE_INTER_ENUM; GSYM PASTECART_VSUM; GSYM LIM_PASTECART_EQ];
|miz}));;

let LINEAR_SUMS = Miz3_inline.prove(
  `!s f l g. linear g ==> ((f sums l) s ==> ((g o f) sums (g l)) s)`,
  ("@binding:Multivariate/cvectors.ml:222:4:LINEAR_SUMS:0", {miz|!s f l (g:real^?920635->real^?920629). (linear g ==> (f sums l) s ==> (g o f sums g l) s) by SIMP_TAC
  [sums;
  FINITE_INTER_ENUM;
  GSYM LINEAR_VSUM;
  REWRITE_RULE [o_DEF; CONTINUOUS_AT_SEQUENTIALLY] LINEAR_CONTINUOUS_AT];
|miz}));;

  (* ----------------------------------------------------------------------- *)
  (* Embedding of reals in complex numbers                                   *)
  (* ----------------------------------------------------------------------- *)

let real_of_complex = new_definition `real_of_complex c = @r. c = Cx r`;;

let REAL_OF_COMPLEX = Miz3_inline.prove
  (`!c. real c ==> Cx(real_of_complex c) = c`,
  ("@binding:Multivariate/cvectors.ml:233:4:REAL_OF_COMPLEX:0", {miz|forall c. real c ==> Cx (real_of_complex c) = c by MESON_TAC [REAL; real_of_complex];
|miz}));;

let REAL_OF_COMPLEX_RE = Miz3_inline.prove
  (`!c. real c ==> real_of_complex c = Re c`,
  ("@binding:Multivariate/cvectors.ml:237:4:REAL_OF_COMPLEX_RE:0", {miz|forall c. real c ==> real_of_complex c = Re c by MESON_TAC [RE_CX; REAL_OF_COMPLEX];
|miz}));;

let REAL_OF_COMPLEX_CX = Miz3_inline.prove
  (`!r. real_of_complex (Cx r) = r`,
  ("@binding:Multivariate/cvectors.ml:241:4:REAL_OF_COMPLEX_CX:0", {miz|forall r. real_of_complex (Cx r) = r by SIMP_TAC [REAL_CX; REAL_OF_COMPLEX_RE; RE_CX];
|miz}));;

let REAL_OF_COMPLEX_NORM = Miz3_inline.prove
  (`!c. real c ==> norm c = abs (real_of_complex c)`,
  ("@binding:Multivariate/cvectors.ml:245:4:REAL_OF_COMPLEX_NORM:0", {miz|forall c. real c ==> norm c = abs (real_of_complex c) by MESON_TAC [REAL_NORM; REAL_OF_COMPLEX_RE];
|miz}));;

let REAL_OF_COMPLEX_ADD = Miz3_inline.prove
  (`!x y. real x /\ real y
    ==> real_of_complex (x+y) = real_of_complex x + real_of_complex y`,
  ("@binding:Multivariate/cvectors.ml:249:4:REAL_OF_COMPLEX_ADD:0", {miz|forall x y.
    real x /\ real y
    ==> real_of_complex (x + y) = real_of_complex x + real_of_complex y by MESON_TAC [REAL_ADD; REAL_OF_COMPLEX_RE; RE_ADD];
|miz}));;

let REAL_MUL = Miz3_inline.prove
  (`!x y. real x /\ real y ==> real (x*y)`,
  ("@binding:Multivariate/cvectors.ml:254:4:REAL_MUL:0", {miz|forall x y. real x /\ real y ==> real (x * y) by (REWRITE_TAC [real] THEN SIMPLE_COMPLEX_ARITH_TAC);
|miz}));;

let REAL_OF_COMPLEX_MUL = Miz3_inline.prove(
  `!x y. real x /\ real y
    ==> real_of_complex (x*y) = real_of_complex x * real_of_complex y`,
  ("@binding:Multivariate/cvectors.ml:258:4:REAL_OF_COMPLEX_MUL:0", {miz|forall x y.
    real x /\ real y
    ==> real_of_complex (x * y) = real_of_complex x * real_of_complex y by MESON_TAC [REAL_MUL; REAL_OF_COMPLEX; CX_MUL; REAL_OF_COMPLEX_CX];
|miz}));;

let REAL_OF_COMPLEX_0 = Miz3_inline.prove(
  `!x. real x ==> (real_of_complex x = &0 <=> x = Cx(&0))`,
  ("@binding:Multivariate/cvectors.ml:263:4:REAL_OF_COMPLEX_0:0", {miz|forall x. real x ==> (real_of_complex x = &0 <=> x = Cx (&0))
proof
  now [sufficient2]
    let x' be real;
    let x be real^2;
    assume x = Cx x' [hyp];
    thus real_of_complex x = &0 <=> x = Cx (&0) by ASM_SIMP_TAC [REAL_OF_COMPLEX_CX; CX_INJ], hyp;
  end;
  forall x.
      (exists x'. x = Cx x') ==> (real_of_complex x = &0 <=> x = Cx (&0)) [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by REWRITE_TAC [REAL_EXISTS], sufficient;
|miz}));;

let REAL_COMPLEX_ADD_CNJ = Miz3_inline.prove(
  `!x. real(cnj x + x) /\ real(x + cnj x)`,
  ("@binding:Multivariate/cvectors.ml:268:4:REAL_COMPLEX_ADD_CNJ:0", {miz|forall x. real (cnj x + x) /\ real (x + cnj x) by REWRITE_TAC [COMPLEX_ADD_CNJ; REAL_CX];
|miz}));;

(* TODO
 *let RE_EQ_NORM = prove(`!x. Re x = norm x <=> real x /\ &0 <= real_of_complex x`,
 *)

  (* ----------------------------------------------------------------------- *)
  (* Additions to the vectors library                                        *)
  (* ----------------------------------------------------------------------- *)

let vector_const = new_definition
  `vector_const (k:A) :A^N = lambda i. k`;;
let vector_map = new_definition
  `vector_map (f:A->B) (v:A^N) :B^N = lambda i. f(v$i)`;;
let vector_map2 = new_definition
  `vector_map2 (f:A->B->C) (v1:A^N) (v2:B^N) :C^N =
    lambda i. f (v1$i) (v2$i)`;;
let vector_map3 = new_definition
  `vector_map3 (f:A->B->C->D) (v1:A^N) (v2:B^N) (v3:C^N) :D^N =
    lambda i. f (v1$i) (v2$i) (v3$i)`;;

let FINITE_INDEX_INRANGE_2 = Miz3_inline.prove
 (`!i. ?k. 1 <= k /\ k <= dimindex(:N) /\ (!x:A^N. x$i = x$k)
  /\ (!x:B^N. x$i = x$k) /\ (!x:C^N. x$i = x$k) /\ (!x:D^N. x$i = x$k)`,
  ("@binding:Multivariate/cvectors.ml:291:4:FINITE_INDEX_INRANGE_2:0", {miz|!i. (exists k.
    1 <= k /\
    k <= dimindex (:N) /\
    (forall (x :A^N). (x :A^N)$i = (x :A^N)$k) /\
    (forall (x :B^N). (x :B^N)$i = (x :B^N)$k) /\
    (forall (x :C^N). (x :C^N)$i = (x :C^N)$k) /\
    (forall (x :D^N). (x :D^N)$i = (x :D^N)$k)) by (REWRITE_TAC [finite_index] THEN MESON_TAC [FINITE_INDEX_WORKS]);
|miz}));;

let COMPONENT_TAC x =
  REPEAT GEN_TAC THEN CHOOSE_TAC (SPEC_ALL FINITE_INDEX_INRANGE_2)
  THEN ASM_SIMP_TAC[x;LAMBDA_BETA];;

let VECTOR_CONST_COMPONENT = Miz3_inline.prove
  (`!i k. ((vector_const k):A^N)$i = k`,
  ("@binding:Multivariate/cvectors.ml:300:4:VECTOR_CONST_COMPONENT:0", {miz|!i k. ((vector_const :A->A^N) k$i = k) by COMPONENT_TAC vector_const;
|miz}));;
let VECTOR_MAP_COMPONENT = Miz3_inline.prove
  (`!i f:A->B v:A^N. (vector_map f v)$i = f (v$i)`,
  ("@binding:Multivariate/cvectors.ml:303:4:VECTOR_MAP_COMPONENT:0", {miz|!i (f:A->B) (v:A^N). (vector_map f v$i = f (v$i)) by COMPONENT_TAC vector_map;
|miz}));;
let VECTOR_MAP2_COMPONENT = Miz3_inline.prove
  (`!i f:A->B->C v1:A^N v2. (vector_map2 f v1 v2)$i = f (v1$i) (v2$i)`,
  ("@binding:Multivariate/cvectors.ml:306:4:VECTOR_MAP2_COMPONENT:0", {miz|!i (f:A->B->C) (v1:A^N) v2. (vector_map2 f v1 v2$i = f (v1$i) (v2$i)) by COMPONENT_TAC vector_map2;
|miz}));;
let VECTOR_MAP3_COMPONENT = Miz3_inline.prove(
  `!i f:A->B->C->D v1:A^N v2 v3. (vector_map3 f v1 v2 v3)$i =
    f (v1$i) (v2$i) (v3$i)`,
    ("@binding:Multivariate/cvectors.ml:309:4:VECTOR_MAP3_COMPONENT:0", {miz|!i (f:A->B->C->D) (v1:A^N) v2 v3. (vector_map3 f v1 v2 v3$i = f (v1$i) (v2$i) (v3$i)) by COMPONENT_TAC vector_map3;
|miz}));;

let COMMON_TAC =
  REWRITE_TAC[vector_const;vector_map;vector_map2;vector_map3]
  THEN ONCE_REWRITE_TAC[CART_EQ] THEN SIMP_TAC[LAMBDA_BETA;o_DEF];;

let VECTOR_MAP_VECTOR_CONST = Miz3_inline.prove
  (`!f:A->B k. vector_map f ((vector_const k):A^N) = vector_const (f k)`,
  ("@binding:Multivariate/cvectors.ml:318:4:VECTOR_MAP_VECTOR_CONST:0", {miz|!f k. ((vector_map :(A->B)->A^N->B^N) f (vector_const k) = vector_const (f k)) by COMMON_TAC;
|miz}));;

let VECTOR_MAP_VECTOR_MAP = Miz3_inline.prove
  (`!f:A->B g:C->A v:C^N.
    vector_map f (vector_map g v) = vector_map (f o g) v`,
  ("@binding:Multivariate/cvectors.ml:322:4:VECTOR_MAP_VECTOR_MAP:0", {miz|!(f:A->B) g (v:C^N). (vector_map f (vector_map g v) = vector_map (f o g) v) by COMMON_TAC;
|miz}));;

let VECTOR_MAP_VECTOR_MAP2 = Miz3_inline.prove
  (`!f:A->B g:C->D->A u v:D^N.
    vector_map f (vector_map2 g u v) = vector_map2 (\x y. f (g x y)) u v`,
  ("@binding:Multivariate/cvectors.ml:327:4:VECTOR_MAP_VECTOR_MAP2:0", {miz|!(f:A->B) (g:C->D->A) (u:C^N) v. (vector_map f (vector_map2 g u v) = vector_map2 (\x y. f (g x y)) u v) by COMMON_TAC;
|miz}));;

let VECTOR_MAP2_LVECTOR_CONST = Miz3_inline.prove
  (`!f:A->B->C k v:B^N.
    vector_map2 f (vector_const k) v = vector_map (f k) v`,
  ("@binding:Multivariate/cvectors.ml:332:4:VECTOR_MAP2_LVECTOR_CONST:0", {miz|!(f:A->B->C) k (v:B^N). (vector_map2 f (vector_const k) v = vector_map (f k) v) by COMMON_TAC;
|miz}));;

let VECTOR_MAP2_RVECTOR_CONST = Miz3_inline.prove
  (`!f:A->B->C k v:A^N.
    vector_map2 f v (vector_const k) = vector_map (\x. f x k) v`,
  ("@binding:Multivariate/cvectors.ml:337:4:VECTOR_MAP2_RVECTOR_CONST:0", {miz|!(f:A->B->C) k (v:A^N). (vector_map2 f v (vector_const k) = vector_map (\x. f x k) v) by COMMON_TAC;
|miz}));;

let VECTOR_MAP2_LVECTOR_MAP = Miz3_inline.prove
  (`!f:A->B->C g:D->A v1 v2:B^N.
    vector_map2 f (vector_map g v1) v2 = vector_map2 (f o g) v1 v2`,
  ("@binding:Multivariate/cvectors.ml:342:4:VECTOR_MAP2_LVECTOR_MAP:0", {miz|!(f:A->B->C) g (v1:D^N) v2. (vector_map2 f (vector_map g v1) v2 = vector_map2 (f o g) v1 v2) by COMMON_TAC;
|miz}));;

let VECTOR_MAP2_RVECTOR_MAP = Miz3_inline.prove
  (`!f:A->B->C g:D->B v1 v2:D^N.
    vector_map2 f v1 (vector_map g v2) = vector_map2 (\x y. f x (g y)) v1 v2`,
  ("@binding:Multivariate/cvectors.ml:347:4:VECTOR_MAP2_RVECTOR_MAP:0", {miz|!(f:A->B->C) (g:D->B) (v1:A^N) v2. (vector_map2 f v1 (vector_map g v2) =
vector_map2 (\x y. f x (g y)) v1 v2) by COMMON_TAC;
|miz}));;

let VECTOR_MAP2_LVECTOR_MAP2 = Miz3_inline.prove
  (`!f:A->B->C g:D->E->A v1 v2 v3:B^N.
    vector_map2 f (vector_map2 g v1 v2) v3 =
      vector_map3 (\x y. f (g x y)) v1 v2 v3`,
  ("@binding:Multivariate/cvectors.ml:352:4:VECTOR_MAP2_LVECTOR_MAP2:0", {miz|!(f:A->B->C) (g:D->E->A) (v1:D^N) v2 v3. (vector_map2 f (vector_map2 g v1 v2) v3 =
vector_map3 (\x y. f (g x y)) v1 v2 v3) by COMMON_TAC;
|miz}));;

let VECTOR_MAP2_RVECTOR_MAP2 = Miz3_inline.prove(
  `!f:A->B->C g:D->E->B v1 v2 v3:E^N.
    vector_map2 f v1 (vector_map2 g v2 v3) =
      vector_map3 (\x y z. f x (g y z)) v1 v2 v3`,
  ("@binding:Multivariate/cvectors.ml:358:4:VECTOR_MAP2_RVECTOR_MAP2:0", {miz|!(f:A->B->C) (g:D->E->B) (v1:A^N) v2 v3. (vector_map2 f v1 (vector_map2 g v2 v3) =
vector_map3 (\x y z. f x (g y z)) v1 v2 v3) by COMMON_TAC;
|miz}));;

let VECTOR_MAP_SIMP_TAC = REWRITE_TAC[
    VECTOR_MAP_VECTOR_CONST;VECTOR_MAP2_LVECTOR_CONST;
    VECTOR_MAP2_RVECTOR_CONST;VECTOR_MAP_VECTOR_MAP;VECTOR_MAP2_RVECTOR_MAP;
    VECTOR_MAP2_LVECTOR_MAP;VECTOR_MAP2_RVECTOR_MAP2;VECTOR_MAP2_LVECTOR_MAP2;
    VECTOR_MAP_VECTOR_MAP2];;

let VECTOR_MAP_PROPERTY_TAC fs prop =
  REWRITE_TAC fs THEN VECTOR_MAP_SIMP_TAC THEN ONCE_REWRITE_TAC[CART_EQ]
  THEN REWRITE_TAC[VECTOR_MAP_COMPONENT;VECTOR_MAP2_COMPONENT;
    VECTOR_MAP3_COMPONENT;VECTOR_CONST_COMPONENT;o_DEF;prop];;

let VECTOR_MAP_PROPERTY thm f prop =
  prove(thm,VECTOR_MAP_PROPERTY_TAC f prop);;

let COMPLEX_VECTOR_MAP = Miz3_inline.prove
  (`!f:complex->complex g. f = vector_map g
    <=> !z. f z = complex (g (Re z), g (Im z))`,
  ("@binding:Multivariate/cvectors.ml:378:4:COMPLEX_VECTOR_MAP:0", {miz|!(f:real^2->real^2) (g:real->real).
    ((f:real^2->real^2) =
     (vector_map:(real->real)->real^2->real^2) (g:real->real)) =
    (!(z:real^2).
         (f:real^2->real^2) (z:real^2) =
         (complex:real#real->real^2)
         ((g:real->real) ((Re:real^2->real) (z:real^2)),
          (g:real->real) ((Im:real^2->real) (z:real^2)))) [1]
proof
  !(f:real^2->real^2) (g:real->real).
      (!(x:real^2).
           (f:real^2->real^2) (x:real^2) =
           (lambda (i:num). (g:real->real) ((x:real^2)$(i:num))))
      ==> (!(z:real^2).
               (f:real^2->real^2) (z:real^2) =
               (vector:(real)list->real^2)
               [(g:real->real) ((Re:real^2->real) (z:real^2));
                (g:real->real) ((Im:real^2->real) (z:real^2))]) [2]
  proof
    let f be real^2->real^2;
    let g be real->real;
  qed by ASM_SIMP_TAC
  [CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; VECTOR_2; RE_DEF; IM_DEF];
  !(f:real^2->real^2) (g:real->real).
      (!(z:real^2).
           (f:real^2->real^2) (z:real^2) =
           (vector:(real)list->real^2)
           [(g:real->real) ((Re:real^2->real) (z:real^2));
            (g:real->real) ((Im:real^2->real) (z:real^2))])
      ==> (!(x:real^2).
               (f:real^2->real^2) (x:real^2) =
               (lambda (i:num). (g:real->real) ((x:real^2)$(i:num)))) [3]
  proof
    let f be real^2->real^2;
    let g be real->real;
  qed from ASM_SIMP_TAC
  [CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; VECTOR_2; RE_DEF; IM_DEF];
  !(f:real^2->real^2) (g:real->real).
      (!(x:real^2).
           (f:real^2->real^2) (x:real^2) =
           (lambda (i:num). (g:real->real) ((x:real^2)$(i:num)))) =
      (!(z:real^2).
           (f:real^2->real^2) (z:real^2) =
           (vector:(real)list->real^2)
           [(g:real->real) ((Re:real^2->real) (z:real^2));
            (g:real->real) ((Im:real^2->real) (z:real^2))]) [4]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT (orelse_ GEN_TAC EQ_TAC)),2,3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [vector_map; FUN_EQ_THM; complex]),4;
|miz}));;

let COMPLEX_NEG_IS_A_MAP = Miz3_inline.prove
  (`(--):complex->complex = vector_map ((--):real->real)`,
  ("@binding:Multivariate/cvectors.ml:384:4:COMPLEX_NEG_IS_A_MAP:0", {miz|((--) :real^2->real^2) = vector_map (--) by REWRITE_TAC [COMPLEX_VECTOR_MAP; complex_neg];
|miz}));;

let VECTOR_NEG_IS_A_MAP = Miz3_inline.prove
  (`(--):real^N->real^N = vector_map ((--):real->real)`,
  ("@binding:Multivariate/cvectors.ml:388:4:VECTOR_NEG_IS_A_MAP:0", {miz|((--) :real^N->real^N) = vector_map (--) by REWRITE_TAC [FUN_EQ_THM; CART_EQ; VECTOR_NEG_COMPONENT; VECTOR_MAP_COMPONENT];
|miz}));;

let VECTOR_MAP_VECTOR_MAP_ALT = Miz3_inline.prove
  (`!f:A^N->B^N g:C^N->A^N f' g'. f = vector_map f' /\ g = vector_map g' ==>
    f o g = vector_map (f' o g')`,
  ("@binding:Multivariate/cvectors.ml:392:4:VECTOR_MAP_VECTOR_MAP_ALT:0", {miz|!(f:A^N->B^N) (g:C^N->A^N) f' g'. (f = vector_map f' /\ g = vector_map g' ==> f o g = vector_map (f' o g')) by SIMP_TAC [o_DEF; FUN_EQ_THM; VECTOR_MAP_VECTOR_MAP];
|miz}));;

let COMPLEX_VECTOR_MAP2 = Miz3_inline.prove
  (`!f:complex->complex->complex g. f = vector_map2 g <=>
    !z1 z2. f z1 z2 = complex (g (Re z1) (Re z2), g (Im z1) (Im z2))`,
  ("@binding:Multivariate/cvectors.ml:397:4:COMPLEX_VECTOR_MAP2:0", {miz|!(f:real^2->real^2->real^2) (g:real->real->real).
    ((f:real^2->real^2->real^2) =
     (vector_map2:(real->real->real)->real^2->real^2->real^2)
     (g:real->real->real)) =
    (!(z1:real^2) (z2:real^2).
         (f:real^2->real^2->real^2) (z1:real^2) (z2:real^2) =
         (complex:real#real->real^2)
         ((g:real->real->real) ((Re:real^2->real) (z1:real^2))
          ((Re:real^2->real) (z2:real^2)),
          (g:real->real->real) ((Im:real^2->real) (z1:real^2))
          ((Im:real^2->real) (z2:real^2)))) [1]
proof
  !(f:real^2->real^2->real^2) (g:real->real->real).
      (!(x:real^2) (x':real^2).
           (f:real^2->real^2->real^2) (x:real^2) (x':real^2) =
           (lambda (i:num).
                (g:real->real->real) ((x:real^2)$(i:num))
                ((x':real^2)$(i:num))))
      ==> (!(z1:real^2) (z2:real^2).
               (f:real^2->real^2->real^2) (z1:real^2) (z2:real^2) =
               (vector:(real)list->real^2)
               [(g:real->real->real) ((Re:real^2->real) (z1:real^2))
                ((Re:real^2->real) (z2:real^2));
                (g:real->real->real) ((Im:real^2->real) (z1:real^2))
                ((Im:real^2->real) (z2:real^2))]) [2]
  proof
    let f be real^2->real^2->real^2;
    let g be real->real->real;
  qed by ASM_SIMP_TAC
  [CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; VECTOR_2; RE_DEF; IM_DEF];
  !(f:real^2->real^2->real^2) (g:real->real->real).
      (!(z1:real^2) (z2:real^2).
           (f:real^2->real^2->real^2) (z1:real^2) (z2:real^2) =
           (vector:(real)list->real^2)
           [(g:real->real->real) ((Re:real^2->real) (z1:real^2))
            ((Re:real^2->real) (z2:real^2));
            (g:real->real->real) ((Im:real^2->real) (z1:real^2))
            ((Im:real^2->real) (z2:real^2))])
      ==> (!(x:real^2) (x':real^2).
               (f:real^2->real^2->real^2) (x:real^2) (x':real^2) =
               (lambda (i:num).
                    (g:real->real->real) ((x:real^2)$(i:num))
                    ((x':real^2)$(i:num)))) [3]
  proof
    let f be real^2->real^2->real^2;
    let g be real->real->real;
  qed from ASM_SIMP_TAC
  [CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; VECTOR_2; RE_DEF; IM_DEF];
  !(f:real^2->real^2->real^2) (g:real->real->real).
      (!(x:real^2) (x':real^2).
           (f:real^2->real^2->real^2) (x:real^2) (x':real^2) =
           (lambda (i:num).
                (g:real->real->real) ((x:real^2)$(i:num))
                ((x':real^2)$(i:num)))) =
      (!(z1:real^2) (z2:real^2).
           (f:real^2->real^2->real^2) (z1:real^2) (z2:real^2) =
           (vector:(real)list->real^2)
           [(g:real->real->real) ((Re:real^2->real) (z1:real^2))
            ((Re:real^2->real) (z2:real^2));
            (g:real->real->real) ((Im:real^2->real) (z1:real^2))
            ((Im:real^2->real) (z2:real^2))]) [4]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT (orelse_ GEN_TAC EQ_TAC)),2,3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [vector_map2; FUN_EQ_THM; complex]),4;
|miz}));;

let VECTOR_MAP2_RVECTOR_MAP_ALT = Miz3_inline.prove(
  `!f:complex->complex->complex g:complex->complex f' g'.
    f = vector_map2 f' /\ g = vector_map g'
      ==> (\x y. f x (g y)) = vector_map2 (\x y. f' x (g' y))`,
  ("@binding:Multivariate/cvectors.ml:405:4:VECTOR_MAP2_RVECTOR_MAP_ALT:0", {miz|!(f:real^2->real^2->real^2) (g:real^2->real^2) f' g'. (f = vector_map2 f' /\ g = vector_map g'
==> (\x y. f x (g y)) = vector_map2 (\x y. f' x (g' y))) by SIMP_TAC [FUN_EQ_THM; VECTOR_MAP2_RVECTOR_MAP];
|miz}));;

let COMPLEX_ADD_IS_A_MAP = Miz3_inline.prove
  (`(+):complex->complex->complex = vector_map2 ((+):real->real->real)`,
  ("@binding:Multivariate/cvectors.ml:411:4:COMPLEX_ADD_IS_A_MAP:0", {miz|((+) :real^2->real^2->real^2) = vector_map2 (+) by REWRITE_TAC [COMPLEX_VECTOR_MAP2; complex_add];
|miz}));;

let VECTOR_ADD_IS_A_MAP = Miz3_inline.prove
  (`(+):real^N->real^N->real^N = vector_map2 ((+):real->real->real)`,
  ("@binding:Multivariate/cvectors.ml:415:4:VECTOR_ADD_IS_A_MAP:0", {miz|((+) :real^N->real^N->real^N) = vector_map2 (+) by REWRITE_TAC
  [FUN_EQ_THM; CART_EQ; VECTOR_ADD_COMPONENT; VECTOR_MAP2_COMPONENT];
|miz}));;

let COMPLEX_SUB_IS_A_MAP = Miz3_inline.prove
  (`(-):complex->complex->complex = vector_map2 ((-):real->real->real)`,
  ("@binding:Multivariate/cvectors.ml:419:4:COMPLEX_SUB_IS_A_MAP:0", {miz|((-) :real^2->real^2->real^2) = vector_map2 (-)
proof
  ((+) :real^2->real^2->real^2) = vector_map2 (+) /\
  ((--) :real^2->real^2) = vector_map (--) [sufficient4] by REWRITE_TAC [COMPLEX_NEG_IS_A_MAP; COMPLEX_ADD_IS_A_MAP];
  (\x y. x + --y) =
  (vector_map2 :(real->real->real)->real^2->real^2->real^2)
  (\x y. x + --y) [sufficient3] by MATCH_MP_TAC VECTOR_MAP2_RVECTOR_MAP_ALT, sufficient4;
  (\x y. x - y) =
  (vector_map2 :(real->real->real)->real^2->real^2->real^2) (\x y. x - y) [sufficient2] by REWRITE_TAC [complex_sub; real_sub], sufficient3;
  (\x y. x - y) =
  (vector_map2 :(real->real->real)->real^2->real^2->real^2) (-) [sufficient] by ONCE_REWRITE_TAC
    [prove (`(-) = \x y:real. x-y`, (REWRITE_TAC [FUN_EQ_THM]))], sufficient2;
qed by ONCE_REWRITE_TAC
  [prove
     (`(-) = \x y:complex. x-y`, (REWRITE_TAC [FUN_EQ_THM]))], sufficient;
|miz}));;

let VECTOR_SUB_IS_A_MAP = Miz3_inline.prove
  (`(-):real^N->real^N->real^N = vector_map2 ((-):real->real->real)`,
  ("@binding:Multivariate/cvectors.ml:427:4:VECTOR_SUB_IS_A_MAP:0", {miz|((-) :real^N->real^N->real^N) = vector_map2 (-) by REWRITE_TAC
  [FUN_EQ_THM; CART_EQ; VECTOR_SUB_COMPONENT; VECTOR_MAP2_COMPONENT];
|miz}));;

let COMMON_TAC x =
  SIMP_TAC[CART_EQ;pastecart;x;LAMBDA_BETA] THEN REPEAT STRIP_TAC
  THEN REPEAT COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN REWRITE_TAC[]
  THEN SUBGOAL_THEN `1<= i-dimindex(:N) /\ i-dimindex(:N) <= dimindex(:M)`
    ASSUME_TAC
  THEN ASM_SIMP_TAC[LAMBDA_BETA]
  THEN REPEAT (POP_ASSUM (MP_TAC o REWRITE_RULE[DIMINDEX_FINITE_SUM]))
  THEN ARITH_TAC;;

let PASTECART_VECTOR_MAP = Miz3_inline.prove
  (`!f:A->B x:A^N y:A^M.
    pastecart (vector_map f x) (vector_map f y) =
      vector_map f (pastecart x y)`,
    ("@binding:Multivariate/cvectors.ml:440:4:PASTECART_VECTOR_MAP:0", {miz|!(f:A->B) (x:A^N) (y:A^M). (pastecart (vector_map f x) (vector_map f y) =
vector_map f (pastecart x y)) by COMMON_TAC vector_map;
|miz}));;

let PASTECART_VECTOR_MAP2 = Miz3_inline.prove
  (`!f:A->B->C x1:A^N x2 y1:A^M y2.
    pastecart (vector_map2 f x1 x2) (vector_map2 f y1 y2)
      = vector_map2 f (pastecart x1 y1) (pastecart x2 y2)`,
  ("@binding:Multivariate/cvectors.ml:446:4:PASTECART_VECTOR_MAP2:0", {miz|!(f:A->B->C) (x1:A^N) x2 (y1:A^M) y2. (pastecart (vector_map2 f x1 x2) (vector_map2 f y1 y2) =
vector_map2 f (pastecart x1 y1) (pastecart x2 y2)) by COMMON_TAC vector_map2;
|miz}));;

let vector_zip = new_definition
  `vector_zip (v1:A^N) (v2:B^N) : (A#B)^N = lambda i. (v1$i,v2$i)`;;

let VECTOR_ZIP_COMPONENT = Miz3_inline.prove
  (`!i v1:A^N v2:B^N. (vector_zip v1 v2)$i = (v1$i,v2$i)`,
  ("@binding:Multivariate/cvectors.ml:455:4:VECTOR_ZIP_COMPONENT:0", {miz|!i (v1:A^N) (v2:B^N). (vector_zip v1 v2$i = v1$i,v2$i)
proof
  let i be num;
  let v1 be A^N;
  let v2 be B^N;
  now [sufficient]
    let k be num;
    assume 1 <= k /\
    k <= dimindex (:N) /\
    (forall (x :A^N). (x :A^N)$i = (x :A^N)$k) /\
    (forall (x :B^N). (x :B^N)$i = (x :B^N)$k) /\
    (forall (x :(A#B)^N). (x :(A#B)^N)$i = (x :(A#B)^N)$k) /\
    (forall (x :D^N). (x :D^N)$i = (x :D^N)$k) [hyp];
    thus vector_zip v1 v2$i = v1$i,v2$i by ASM_SIMP_TAC [vector_zip; LAMBDA_BETA], hyp;
  end;
qed by CHOOSE_TAC
  (INST_TYPE [((parse_type "A#B"), (parse_type "C"))]
     (SPEC_ALL FINITE_INDEX_INRANGE_2)), sufficient;
|miz}));;

let vector_unzip = new_definition
  `vector_unzip (v:(A#B)^N):(A^N)#(B^N) = vector_map FST v,vector_map SND v`;;

let VECTOR_UNZIP_COMPONENT = Miz3_inline.prove
  (`!i v:(A#B)^N. (FST (vector_unzip v))$i = FST (v$i)
    /\ (SND (vector_unzip v))$i = SND (v$i)`,
  ("@binding:Multivariate/cvectors.ml:463:4:VECTOR_UNZIP_COMPONENT:0", {miz|!i (v:(A#B)^N). (FST (vector_unzip v)$i = FST (v$i) /\
SND (vector_unzip v)$i = SND (v$i)) by REWRITE_TAC [vector_unzip; VECTOR_MAP_COMPONENT];
|miz}));;

let VECTOR_MAP2_AS_VECTOR_MAP = Miz3_inline.prove
  (`!f:A->B->C v1:A^N v2:B^N.
    vector_map2 f v1 v2 = vector_map (UNCURRY f) (vector_zip v1 v2)`,
  ("@binding:Multivariate/cvectors.ml:468:4:VECTOR_MAP2_AS_VECTOR_MAP:0", {miz|!(f:A->B->C) (v1:A^N) v2. (vector_map2 f v1 v2 = vector_map (UNCURRY f) (vector_zip v1 v2)) by REWRITE_TAC
  [CART_EQ;
  VECTOR_MAP2_COMPONENT;
  VECTOR_MAP_COMPONENT;
  VECTOR_ZIP_COMPONENT;
  UNCURRY_DEF];
|miz}));;



(* ========================================================================= *)
(* BASIC ARITHMETIC                                                          *)
(* ========================================================================= *)

make_overloadable "%" `:A-> B-> B`;;

let prioritize_cvector () =
  overload_interface("--",`(cvector_neg):complex^N->complex^N`);
  overload_interface("+",`(cvector_add):complex^N->complex^N->complex^N`);
  overload_interface("-",`(cvector_sub):complex^N->complex^N->complex^N`);
  overload_interface("%",`(cvector_mul):complex->complex^N->complex^N`);;

let cvector_zero = new_definition
  `cvector_zero:complex^N = vector_const (Cx(&0))`;;

let cvector_neg = new_definition
  `cvector_neg :complex^N->complex^N = vector_map (--)`;;

let cvector_add = new_definition
  `cvector_add :complex^N->complex^N->complex^N = vector_map2 (+)`;;

let cvector_sub = new_definition
  `cvector_sub :complex^N->complex^N->complex^N = vector_map2 (-)`;;

let cvector_mul = new_definition
  `(cvector_mul:complex->complex^N->complex^N) a = vector_map (( * ) a)`;;

overload_interface("%",`(%):real->real^N->real^N`);;
prioritize_cvector ();;

let CVECTOR_ZERO_COMPONENT = Miz3_inline.prove
  (`!i. (cvector_zero:complex^N)$i = Cx(&0)`,
  ("@binding:Multivariate/cvectors.ml:506:4:CVECTOR_ZERO_COMPONENT:0", {miz|!i. ((cvector_zero :real^2^N)$i = Cx (&0)) by REWRITE_TAC [cvector_zero; VECTOR_CONST_COMPONENT];
|miz}));;

let CVECTOR_NON_ZERO = Miz3_inline.prove
  (`!x:complex^N. ~(x=cvector_zero)
    <=> ?i. 1 <= i /\ i <= dimindex(:N) /\ ~(x$i = Cx(&0))`,
  ("@binding:Multivariate/cvectors.ml:510:4:CVECTOR_NON_ZERO:0", {miz|!(x:real^2^N). (~(x = cvector_zero) <=>
(exists i. 1 <= i /\ i <= dimindex (:N) /\ ~(x$i = Cx (&0))))
proof
  let x be real^2^N;
  ~(forall i.
        1 <= i /\ i <= dimindex (:N) ==> x$i = (cvector_zero :real^2^N)$i) <=>
  (exists i. 1 <= i /\ i <= dimindex (:N) /\ ~(x$i = Cx (&0))) [sufficient] by (REWRITE_TAC [CVECTOR_ZERO_COMPONENT] THEN MESON_TAC []);
qed by GEN_REWRITE_TAC ((o) RATOR_CONV ONCE_DEPTH_CONV) [CART_EQ], sufficient;
|miz}));;

let CVECTOR_ADD_COMPONENT = Miz3_inline.prove
  (`!X Y:complex^N i. ((X + Y)$i = X$i + Y$i)`,
  ("@binding:Multivariate/cvectors.ml:516:4:CVECTOR_ADD_COMPONENT:0", {miz|!(X:real^2^N) Y i. ((X + Y)$i = X$i + Y$i) by REWRITE_TAC [cvector_add; VECTOR_MAP2_COMPONENT];
|miz}));;

let CVECTOR_SUB_COMPONENT = Miz3_inline.prove
  (`!X:complex^N Y i. ((X - Y)$i = X$i - Y$i)`,
  ("@binding:Multivariate/cvectors.ml:520:4:CVECTOR_SUB_COMPONENT:0", {miz|!(X:real^2^N) Y i. ((X - Y)$i = X$i - Y$i) by REWRITE_TAC [cvector_sub; VECTOR_MAP2_COMPONENT];
|miz}));;

let CVECTOR_NEG_COMPONENT = Miz3_inline.prove
  (`!X:complex^N i. ((--X)$i = --(X$i))`,
  ("@binding:Multivariate/cvectors.ml:524:4:CVECTOR_NEG_COMPONENT:0", {miz|!(X:real^2^N) i. (--X$i = --(X$i)) by REWRITE_TAC [cvector_neg; VECTOR_MAP_COMPONENT];
|miz}));;

let CVECTOR_MUL_COMPONENT = Miz3_inline.prove
  (`!c:complex X:complex^N i. ((c % X)$i = c * X$i)`,
  ("@binding:Multivariate/cvectors.ml:528:4:CVECTOR_MUL_COMPONENT:0", {miz|!c (X:real^2^N) i. ((c % X)$i = c * X$i) by REWRITE_TAC [cvector_mul; VECTOR_MAP_COMPONENT];
|miz}));;

(* Simple generic tactic adapted from VECTOR_ARITH_TAC *)
let CVECTOR_ARITH_TAC =
  let RENAMED_LAMBDA_BETA th =
    if fst(dest_fun_ty(type_of(funpow 3 rand (concl th)))) = aty
    then INST_TYPE [aty,bty; bty,aty] LAMBDA_BETA else LAMBDA_BETA
  in
  POP_ASSUM_LIST(K ALL_TAC) THEN
  REPEAT(GEN_TAC ORELSE CONJ_TAC ORELSE DISCH_TAC ORELSE EQ_TAC) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN
  GEN_REWRITE_TAC ONCE_DEPTH_CONV [CART_EQ] THEN
  REWRITE_TAC[AND_FORALL_THM] THEN TRY EQ_TAC THEN
  TRY(MATCH_MP_TAC MONO_FORALL) THEN GEN_TAC THEN
  REWRITE_TAC[TAUT `(a ==> b) /\ (a ==> c) <=> a ==> b /\ c`;
              TAUT `(a ==> b) \/ (a ==> c) <=> a ==> b \/ c`] THEN
  TRY(MATCH_MP_TAC(TAUT `(a ==> b ==> c) ==> (a ==> b) ==> (a ==> c)`)) THEN
  REWRITE_TAC[cvector_zero;cvector_add; cvector_sub; cvector_neg; cvector_mul; vector_map;vector_map2;vector_const] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP(RENAMED_LAMBDA_BETA th) th]) THEN
  SIMPLE_COMPLEX_ARITH_TAC;;

let CVECTOR_ARITH tm = prove(tm,CVECTOR_ARITH_TAC);;

(* ========================================================================= *)
(*  VECTOR SPACE AXIOMS AND ADDITIONAL BASIC RESULTS                         *)
(* ========================================================================= *)

let CVECTOR_MAP_PROPERTY thm =
  VECTOR_MAP_PROPERTY thm [cvector_zero;cvector_add;cvector_sub;cvector_neg;
    cvector_mul];;

let CVECTOR_ADD_SYM = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:561:4:CVECTOR_ADD_SYM:0" {miz|!(x:real^2^N) y. (x + y = y + x) by CVECTOR_MAP_PROPERTY `!x y:complex^N. x + y = y + x`
  COMPLEX_ADD_SYM;
|miz});;

let CVECTOR_ADD_ASSOC = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:565:4:CVECTOR_ADD_ASSOC:0" {miz|!(x:real^2^N) y z. (x + y + z = (x + y) + z) by CVECTOR_MAP_PROPERTY
  `!x y z:complex^N. x + (y + z) = (x + y) + z`
  COMPLEX_ADD_ASSOC;
|miz});;

let CVECTOR_ADD_ID = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:569:4:CVECTOR_ADD_ID:0" {miz|!(x:real^2^N). (x + cvector_zero = x /\ cvector_zero + x = x) by CVECTOR_MAP_PROPERTY
  `!x:complex^N. x + cvector_zero = x /\ cvector_zero + x = x`
  (CONJ COMPLEX_ADD_RID COMPLEX_ADD_LID);
|miz});;

let [CVECTOR_ADD_RID;CVECTOR_ADD_LID] = [(Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:573:5:CVECTOR_ADD_RID:0" {miz|!(x:real^2^N).
    (cvector_add:real^2^N->real^2^N->real^2^N) (x:real^2^N)
    (cvector_zero:real^2^N) =
    (x:real^2^N) [1] by exec_tactic "ACCEPT_TAC (List.nth (GCONJUNCTS CVECTOR_ADD_ID) 0)";
|miz});(Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:573:21:CVECTOR_ADD_LID:0" {miz|!(x:real^2^N).
    (cvector_add:real^2^N->real^2^N->real^2^N) (cvector_zero:real^2^N)
    (x:real^2^N) =
    (x:real^2^N) [1] by exec_tactic "ACCEPT_TAC (List.nth (GCONJUNCTS CVECTOR_ADD_ID) 1)";
|miz})];;

let CVECTOR_ADD_INV = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:575:4:CVECTOR_ADD_INV:0" {miz|!(x:real^2^N). (x + --x = cvector_zero /\ --x + x = cvector_zero) by CVECTOR_MAP_PROPERTY
  `!x:complex^N. x + -- x = cvector_zero /\ --x + x = cvector_zero`
  (CONJ COMPLEX_ADD_RINV COMPLEX_ADD_LINV);
|miz});;

let CVECTOR_MUL_ASSOC = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:579:4:CVECTOR_MUL_ASSOC:0" {miz|!a b (x:real^2^N). (a % b % x = (a * b) % x) by CVECTOR_MAP_PROPERTY
  `!a b x:complex^N. a % (b % x) = (a * b) % x`
  COMPLEX_MUL_ASSOC;
|miz});;

let CVECTOR_SUB_LDISTRIB = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:583:4:CVECTOR_SUB_LDISTRIB:0" {miz|!c (x:real^2^N) y. (c % (x - y) = c % x - c % y) by CVECTOR_MAP_PROPERTY
  `!c x y:complex^N. c % (x - y) = c % x - c % y`
  COMPLEX_SUB_LDISTRIB;
|miz});;

let CVECTOR_SCALAR_RDIST = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:587:4:CVECTOR_SCALAR_RDIST:0" {miz|!a b (x:real^2^N). ((a + b) % x = a % x + b % x) by CVECTOR_MAP_PROPERTY
  `!a b x:complex^N. (a + b) % x = a % x + b % x`
  COMPLEX_ADD_RDISTRIB;
|miz});;

let CVECTOR_MUL_ID = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:591:4:CVECTOR_MUL_ID:0" {miz|!(x:real^2^N). (Cx (&1) % x = x) by CVECTOR_MAP_PROPERTY `!x:complex^N. Cx(&1) % x = x`
  COMPLEX_MUL_LID;
|miz});;

let CVECTOR_SUB_REFL = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:595:4:CVECTOR_SUB_REFL:0" {miz|!(x:real^2^N). (x - x = cvector_zero) by CVECTOR_MAP_PROPERTY `!x:complex^N. x - x = cvector_zero`
  COMPLEX_SUB_REFL;
|miz});;

let CVECTOR_SUB_RADD = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:599:4:CVECTOR_SUB_RADD:0" {miz|!(x:real^2^N) y. (x - (x + y) = --y) by CVECTOR_MAP_PROPERTY `!x y:complex^N. x - (x + y) = --y`
  COMPLEX_ADD_SUB2;
|miz});;

let CVECTOR_NEG_SUB = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:603:4:CVECTOR_NEG_SUB:0" {miz|!(x:real^2^N) y. (--(x - y) = y - x) by CVECTOR_MAP_PROPERTY `!x y:complex^N. --(x - y) = y - x`
  COMPLEX_NEG_SUB;
|miz});;

let CVECTOR_SUB_EQ = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:607:4:CVECTOR_SUB_EQ:0" {miz|!(x:real^2^N) y. (x - y = cvector_zero <=> x = y) by CVECTOR_MAP_PROPERTY
  `!x y:complex^N. (x - y = cvector_zero) <=> (x = y)`
  COMPLEX_SUB_0;
|miz});;

let CVECTOR_MUL_LZERO = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:611:4:CVECTOR_MUL_LZERO:0" {miz|!(x:real^2^?922838). (Cx (&0) % x = cvector_zero) by CVECTOR_MAP_PROPERTY `!x. Cx(&0) % x = cvector_zero`
  COMPLEX_MUL_LZERO;
|miz});;

let CVECTOR_SUB_ADD = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:615:4:CVECTOR_SUB_ADD:0" {miz|!(x:real^2^N) y. (x - y + y = x) by CVECTOR_MAP_PROPERTY `!x y:complex^N. (x - y) + y = x`
  COMPLEX_SUB_ADD;
|miz});;

let CVECTOR_SUB_ADD2 = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:619:4:CVECTOR_SUB_ADD2:0" {miz|!(x:real^2^N) y. (y + x - y = x) by CVECTOR_MAP_PROPERTY `!x y:complex^N. y + (x - y) = x`
  COMPLEX_SUB_ADD2;
|miz});;

let CVECTOR_ADD_LDISTRIB = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:623:4:CVECTOR_ADD_LDISTRIB:0" {miz|!c (x:real^2^N) y. (c % (x + y) = c % x + c % y) by CVECTOR_MAP_PROPERTY
  `!c x y:complex^N. c % (x + y) = c % x + c % y`
  COMPLEX_ADD_LDISTRIB;
|miz});;

let CVECTOR_ADD_RDISTRIB = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:627:4:CVECTOR_ADD_RDISTRIB:0" {miz|!a b (x:real^2^N). ((a + b) % x = a % x + b % x) by CVECTOR_MAP_PROPERTY
  `!a b x:complex^N. (a + b) % x = a % x + b % x`
  COMPLEX_ADD_RDISTRIB;
|miz});;

let CVECTOR_SUB_RDISTRIB = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:631:4:CVECTOR_SUB_RDISTRIB:0" {miz|!a b (x:real^2^N). ((a - b) % x = a % x - b % x) by CVECTOR_MAP_PROPERTY
  `!a b x:complex^N. (a - b) % x = a % x - b % x`
  COMPLEX_SUB_RDISTRIB;
|miz});;

let CVECTOR_ADD_SUB = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:635:4:CVECTOR_ADD_SUB:0" {miz|!(x:real^2^N) y. ((x + y) - x = y) by CVECTOR_MAP_PROPERTY `!x y:complex^N. (x + y:complex^N) - x = y`
  COMPLEX_ADD_SUB;
|miz});;

let CVECTOR_EQ_ADDR = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:639:4:CVECTOR_EQ_ADDR:0" {miz|!(x:real^2^N) y. (x + y = x <=> y = cvector_zero) by CVECTOR_MAP_PROPERTY
  `!x y:complex^N. (x + y = x) <=> (y = cvector_zero)`
  COMPLEX_EQ_ADD_LCANCEL_0;
|miz});;

let CVECTOR_SUB = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:643:4:CVECTOR_SUB:0" {miz|!(x:real^2^N) y. (x - y = x + --y) by CVECTOR_MAP_PROPERTY
  `!x y:complex^N. x - y = x + --(y:complex^N)` complex_sub;
|miz});;

let CVECTOR_SUB_RZERO = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:647:4:CVECTOR_SUB_RZERO:0" {miz|!(x:real^2^N). (x - cvector_zero = x) by CVECTOR_MAP_PROPERTY `!x:complex^N. x - cvector_zero = x`
  COMPLEX_SUB_RZERO;
|miz});;

let CVECTOR_MUL_RZERO = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:651:4:CVECTOR_MUL_RZERO:0" {miz|!c. (c % (cvector_zero :real^2^?923119) = (cvector_zero :real^2^?923119)) by CVECTOR_MAP_PROPERTY
  `!c:complex. c % cvector_zero = cvector_zero`
  COMPLEX_MUL_RZERO;
|miz});;

let CVECTOR_MUL_LZERO = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:655:4:CVECTOR_MUL_LZERO:0" {miz|!(x:real^2^N). (Cx (&0) % x = cvector_zero) by CVECTOR_MAP_PROPERTY `!x:complex^N. Cx(&0) % x = cvector_zero`
  COMPLEX_MUL_LZERO;
|miz});;

let CVECTOR_MUL_EQ_0 = Miz3_inline.prove
  (`!a:complex x:complex^N.
    (a % x = cvector_zero <=> a = Cx(&0) \/ x = cvector_zero)`,
  ("@binding:Multivariate/cvectors.ml:659:4:CVECTOR_MUL_EQ_0:0", {miz|!a (x:real^2^N). (a % x = cvector_zero <=> a = Cx (&0) \/ x = cvector_zero)
proof
  let a be real^2;
  let x be real^2^N;
  a % x = cvector_zero ==> a = Cx (&0) \/ x = cvector_zero [forward]
  proof
    cases;
    suppose a = Cx (&0) [case_hyp];
    qed by ASM_REWRITE_TAC [], case_hyp;
    suppose ~(a = Cx (&0)) [case_hyp2];
      (forall i. 1 <= i /\ i <= dimindex (:N) ==> x$i = Cx (&0))
      ==> x = cvector_zero [sufficient2] by (GEN_REWRITE_TAC ((o) RAND_CONV DEPTH_CONV) [CART_EQ] THEN REWRITE_TAC [CVECTOR_ZERO_COMPONENT]), case_hyp2;
      (forall i.
           1 <= i /\ i <= dimindex (:N)
           ==> (a % x)$i = (cvector_zero :real^2^N)$i)
      ==> a = Cx (&0) \/ x = (cvector_zero :real^2^N) [sufficient] by ASM_REWRITE_TAC
        [CVECTOR_MUL_COMPONENT; CVECTOR_ZERO_COMPONENT; COMPLEX_ENTIRE], case_hyp2, sufficient2;
    qed by GEN_REWRITE_TAC ((o) RATOR_CONV DEPTH_CONV) [CART_EQ], case_hyp2, sufficient;
  end;
  a = Cx (&0) \/ x = cvector_zero ==> a % x = cvector_zero [backward]
  proof
    now [first]
      assume a = Cx (&0) [hyp];
      thus a % x = cvector_zero by ASM_REWRITE_TAC [CVECTOR_MUL_RZERO; CVECTOR_MUL_LZERO], hyp;
    end;
    now [second]
      assume x = cvector_zero [hyp2];
      thus a % x = cvector_zero by ASM_REWRITE_TAC [CVECTOR_MUL_RZERO; CVECTOR_MUL_LZERO], hyp2;
    end;
  qed by REPEAT STRIP_TAC, first, second;
qed by EQ_TAC, forward, backward;
|miz}));;

let CVECTOR_NEG_MINUS1 = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:674:4:CVECTOR_NEG_MINUS1:0" {miz|!(x:real^2^N). (--x = --Cx (&1) % x) by CVECTOR_MAP_PROPERTY `!x:complex^N. --x = (--(Cx(&1))) % x`
  (GSYM COMPLEX_NEG_MINUS1);
|miz});;

let CVECTOR_SUB_LZERO = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:678:4:CVECTOR_SUB_LZERO:0" {miz|!(x:real^2^N). (cvector_zero - x = --x) by CVECTOR_MAP_PROPERTY `!x:complex^N. cvector_zero - x = --x`
  COMPLEX_SUB_LZERO;
|miz});;

let CVECTOR_NEG_NEG = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:682:4:CVECTOR_NEG_NEG:0" {miz|!(x:real^2^N). (-- --x = x) by CVECTOR_MAP_PROPERTY `!x:complex^N. --(--(x:complex^N)) = x`
  COMPLEX_NEG_NEG;
|miz});;

let CVECTOR_MUL_LNEG = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:686:4:CVECTOR_MUL_LNEG:0" {miz|!c (x:real^2^N). (--c % x = --(c % x)) by CVECTOR_MAP_PROPERTY `!c x:complex^N. --c % x = --(c % x)`
  COMPLEX_MUL_LNEG;
|miz});;

let CVECTOR_MUL_RNEG = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:690:4:CVECTOR_MUL_RNEG:0" {miz|!c (x:real^2^N). (c % --x = --(c % x)) by CVECTOR_MAP_PROPERTY `!c x:complex^N. c % --x = --(c % x)`
  COMPLEX_MUL_RNEG;
|miz});;

let CVECTOR_NEG_0 = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:694:4:CVECTOR_NEG_0:0" {miz|--(cvector_zero :real^2^?923314) = (cvector_zero :real^2^?923314) by CVECTOR_MAP_PROPERTY `--cvector_zero = cvector_zero`
  COMPLEX_NEG_0;
|miz});;

let CVECTOR_NEG_EQ_0 = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:698:4:CVECTOR_NEG_EQ_0:0" {miz|!(x:real^2^N). (--x = cvector_zero <=> x = cvector_zero) by CVECTOR_MAP_PROPERTY
  `!x:complex^N. --x = cvector_zero <=> x = cvector_zero`
  COMPLEX_NEG_EQ_0;
|miz});;

let CVECTOR_ADD_AC = Miz3_inline.prove
  (`!x y z:complex^N.
    (x + y = y + x) /\ ((x + y) + z = x + y + z) /\ (x + y + z = y + x + z)`,
  ("@binding:Multivariate/cvectors.ml:702:4:CVECTOR_ADD_AC:0", {miz|!(x:real^2^N) y z. (x + y = y + x /\ (x + y) + z = x + y + z /\ x + y + z = y + x + z) by MESON_TAC [CVECTOR_ADD_SYM; CVECTOR_ADD_ASSOC];
|miz}));;

let CVECTOR_MUL_LCANCEL = Miz3_inline.prove
  (`!a x y:complex^N. a % x = a % y <=> a = Cx(&0) \/ x = y`,
  ("@binding:Multivariate/cvectors.ml:707:4:CVECTOR_MUL_LCANCEL:0", {miz|!a (x:real^2^N) y. (a % x = a % y <=> a = Cx (&0) \/ x = y) by MESON_TAC [CVECTOR_MUL_EQ_0; CVECTOR_SUB_LDISTRIB; CVECTOR_SUB_EQ];
|miz}));;

let CVECTOR_MUL_RCANCEL = Miz3_inline.prove
  (`!a b x:complex^N. a % x = b % x <=> a = b \/ x = cvector_zero`,
  ("@binding:Multivariate/cvectors.ml:711:4:CVECTOR_MUL_RCANCEL:0", {miz|!a b (x:real^2^N). (a % x = b % x <=> a = b \/ x = cvector_zero) by MESON_TAC
  [CVECTOR_MUL_EQ_0; CVECTOR_SUB_RDISTRIB; COMPLEX_SUB_0; CVECTOR_SUB_EQ];
|miz}));;


(* ========================================================================= *)
(* LINEARITY                                                                 *)
(* ========================================================================= *)

let clinear = new_definition
  `clinear (f:complex^M->complex^N)
    <=> (!x y. f(x + y) = f(x) + f(y)) /\ (!c x. f(c % x) = c % f(x))`;;

let COMMON_TAC additional_thms =
  SIMP_TAC[clinear] THEN REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[CART_EQ]
  THEN SIMP_TAC(CVECTOR_ADD_COMPONENT::CVECTOR_MUL_COMPONENT::additional_thms)
  THEN SIMPLE_COMPLEX_ARITH_TAC;;

let CLINEAR_COMPOSE_CMUL = Miz3_inline.prove
 (`!f:complex^M->complex^N c. clinear f ==> clinear (\x. c % f x)`,
 ("@binding:Multivariate/cvectors.ml:729:4:CLINEAR_COMPOSE_CMUL:0", {miz|!(f:real^2^M->real^2^N) c. (clinear f ==> clinear (\x. c % f x)) by COMMON_TAC [];
|miz}));;

let CLINEAR_COMPOSE_NEG = Miz3_inline.prove
 (`!f:complex^M->complex^N. clinear f ==> clinear (\x. --(f x))`,
 ("@binding:Multivariate/cvectors.ml:733:4:CLINEAR_COMPOSE_NEG:0", {miz|!(f:real^2^M->real^2^N). (clinear f ==> clinear (\x. --f x)) by COMMON_TAC [CVECTOR_NEG_COMPONENT];
|miz}));;

let CLINEAR_COMPOSE_ADD = Miz3_inline.prove
 (`!f:complex^M->complex^N g. clinear f /\ clinear g ==> clinear (\x. f x + g x)`,
 ("@binding:Multivariate/cvectors.ml:737:4:CLINEAR_COMPOSE_ADD:0", {miz|!(f:real^2^M->real^2^N) g. (clinear f /\ clinear g ==> clinear (\x. f x + g x)) by COMMON_TAC [];
|miz}));;

let CLINEAR_COMPOSE_SUB = Miz3_inline.prove
 (`!f:complex^M->complex^N g. clinear f /\ clinear g ==> clinear (\x. f x - g x)`,
 ("@binding:Multivariate/cvectors.ml:741:4:CLINEAR_COMPOSE_SUB:0", {miz|!(f:real^2^M->real^2^N) g. (clinear f /\ clinear g ==> clinear (\x. f x - g x)) by COMMON_TAC [CVECTOR_SUB_COMPONENT];
|miz}));;

let CLINEAR_COMPOSE = Miz3_inline.prove
 (`!f:complex^M->complex^N g. clinear f /\ clinear g ==> clinear (g o f)`,
 ("@binding:Multivariate/cvectors.ml:745:4:CLINEAR_COMPOSE:0", {miz|!(f:real^2^M->real^2^N) (g:real^2^N->real^2^?923672). (clinear f /\ clinear g ==> clinear (g o f)) by SIMP_TAC [clinear; o_THM];
|miz}));;

let CLINEAR_ID = Miz3_inline.prove
 (`clinear (\x:complex^N. x)`,
 ("@binding:Multivariate/cvectors.ml:749:4:CLINEAR_ID:0", {miz|clinear (\(x :real^2^N). (x :real^2^N)) by REWRITE_TAC [clinear];
|miz}));;

let CLINEAR_I = Miz3_inline.prove
 (`clinear (I:complex^N->complex^N)`,
  ("@binding:Multivariate/cvectors.ml:753:4:CLINEAR_I:0", {miz|(clinear :(real^2^N->real^2^N)->bool) I by REWRITE_TAC [I_DEF; CLINEAR_ID];
|miz}));;

let CLINEAR_ZERO = Miz3_inline.prove
 (`clinear ((\x. cvector_zero):complex^M->complex^N)`,
 ("@binding:Multivariate/cvectors.ml:757:4:CLINEAR_ZERO:0", {miz|(clinear :(real^2^M->real^2^N)->bool) (\x. cvector_zero) by COMMON_TAC [CVECTOR_ZERO_COMPONENT];
|miz}));;

let CLINEAR_NEGATION = Miz3_inline.prove
 (`clinear ((--):complex^N->complex^N)`,
 ("@binding:Multivariate/cvectors.ml:761:4:CLINEAR_NEGATION:0", {miz|(clinear :(real^2^N->real^2^N)->bool) (--) by COMMON_TAC [CVECTOR_NEG_COMPONENT];
|miz}));;

let CLINEAR_VMUL_COMPONENT = Miz3_inline.prove
 (`!f:complex^M->complex^N v:complex^P k.
     clinear f /\ 1 <= k /\ k <= dimindex(:N) ==> clinear (\x. (f x)$k % v)`,
 ("@binding:Multivariate/cvectors.ml:765:4:CLINEAR_VMUL_COMPONENT:0", {miz|!(f:real^2^M->real^2^N) (v:real^2^P) k. (clinear f /\ 1 <= k /\ k <= dimindex (:N) ==> clinear (\x. f x$k % v)) by COMMON_TAC [];
|miz}));;

let CLINEAR_0 = Miz3_inline.prove
 (`!f:complex^M->complex^N. clinear f ==> (f cvector_zero = cvector_zero)`,
  ("@binding:Multivariate/cvectors.ml:770:4:CLINEAR_0:0", {miz|!(f:real^2^M->real^2^N). (clinear f ==> f cvector_zero = cvector_zero) by MESON_TAC [CVECTOR_MUL_LZERO; clinear];
|miz}));;

let CLINEAR_CMUL = Miz3_inline.prove
 (`!f:complex^M->complex^N c x. clinear f ==> (f (c % x) = c % f x)`,
  ("@binding:Multivariate/cvectors.ml:774:4:CLINEAR_CMUL:0", {miz|!(f:real^2^M->real^2^N) c x. (clinear f ==> f (c % x) = c % f x) by SIMP_TAC [clinear];
|miz}));;

let CLINEAR_NEG = Miz3_inline.prove
 (`!f:complex^M->complex^N x. clinear f ==> (f (--x) = --(f x))`,
  ("@binding:Multivariate/cvectors.ml:778:4:CLINEAR_NEG:0", {miz|!(f:real^2^M->real^2^N) x. (clinear f ==> f (--x) = --f x) by (ONCE_REWRITE_TAC [CVECTOR_NEG_MINUS1] THEN SIMP_TAC [CLINEAR_CMUL]);
|miz}));;

let CLINEAR_ADD = Miz3_inline.prove
 (`!f:complex^M->complex^N x y. clinear f ==> (f (x + y) = f x + f y)`,
  ("@binding:Multivariate/cvectors.ml:782:4:CLINEAR_ADD:0", {miz|!(f:real^2^M->real^2^N) x y. (clinear f ==> f (x + y) = f x + f y) by SIMP_TAC [clinear];
|miz}));;

let CLINEAR_SUB = Miz3_inline.prove
 (`!f:complex^M->complex^N x y. clinear f ==> (f(x - y) = f x - f y)`,
  ("@binding:Multivariate/cvectors.ml:786:4:CLINEAR_SUB:0", {miz|!(f:real^2^M->real^2^N) x y. (clinear f ==> f (x - y) = f x - f y) by SIMP_TAC [CVECTOR_SUB; CLINEAR_ADD; CLINEAR_NEG];
|miz}));;

let CLINEAR_INJECTIVE_0 = Miz3_inline.prove
 (`!f:complex^M->complex^N.
  clinear f
   ==> ((!x y. f x = f y ==> x = y)
    <=> (!x. f x = cvector_zero ==> x = cvector_zero))`,
  ("@binding:Multivariate/cvectors.ml:790:4:CLINEAR_INJECTIVE_0:0", {miz|!(f:real^2^M->real^2^N). (clinear f
==> ((forall x y. f x = f y ==> x = y) <=>
     (forall x. f x = cvector_zero ==> x = cvector_zero)))
proof
  forall (f :real^2^M->real^2^N).
      clinear (f :real^2^M->real^2^N)
      ==> ((forall x y.
                (f :real^2^M->real^2^N) x - (f :real^2^M->real^2^N) y =
                cvector_zero
                ==> x - y = cvector_zero) <=>
           (forall x.
                (f :real^2^M->real^2^N) x - cvector_zero = cvector_zero
                ==> x - cvector_zero = cvector_zero)) [sufficient] by (SIMP_TAC [CVECTOR_SUB_RZERO; GSYM CLINEAR_SUB] THEN MESON_TAC [CVECTOR_SUB_RZERO]);
qed by ONCE_REWRITE_TAC [GSYM CVECTOR_SUB_EQ], sufficient;
|miz}));;



(* ========================================================================= *)
(* PASTING COMPLEX VECTORS                                                   *)
(* ========================================================================= *)

let CLINEAR_FSTCART_SNDCART = Miz3_inline.prove
  (`clinear fstcart /\ clinear sndcart`,
  ("@binding:Multivariate/cvectors.ml:805:4:CLINEAR_FSTCART_SNDCART:0", {miz|(clinear :(real^2^(?924003,?924001)finite_sum->real^2^?924003)->bool)
fstcart /\
(clinear :(real^2^(?924007,?924009)finite_sum->real^2^?924009)->bool)
sndcart by SIMP_TAC
  [clinear;
  fstcart;
  sndcart;
  CART_EQ;
  LAMBDA_BETA;
  CVECTOR_ADD_COMPONENT;
  CVECTOR_MUL_COMPONENT;
  DIMINDEX_FINITE_SUM;
  ARITH_RULE `x <= a ==> x <= a + b:num`;
  ARITH_RULE `x <= b ==> x + a <= a + b:num`];
|miz}));;

let FSTCART_CLINEAR = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:812:4:FSTCART_CLINEAR:0" {miz|(clinear :(real^2^(?924003,?924001)finite_sum->real^2^?924003)->bool)
fstcart by CONJUNCT1 CLINEAR_FSTCART_SNDCART;
|miz});;
let SNDCART_CLINEAR = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:813:4:SNDCART_CLINEAR:0" {miz|(clinear :(real^2^(?924007,?924009)finite_sum->real^2^?924009)->bool)
sndcart by CONJUNCT2 CLINEAR_FSTCART_SNDCART;
|miz});;

let FSTCART_SNDCART_CVECTOR_ZERO = Miz3_inline.prove
  (`fstcart cvector_zero = cvector_zero /\ sndcart cvector_zero = cvector_zero`,
  ("@binding:Multivariate/cvectors.ml:815:4:FSTCART_SNDCART_CVECTOR_ZERO:0", {miz|fstcart (cvector_zero :real^2^(?924072,?924068)finite_sum) =
cvector_zero /\
sndcart (cvector_zero :real^2^(?924077,?924081)finite_sum) =
cvector_zero by SIMP_TAC
  [CVECTOR_ZERO_COMPONENT;
  fstcart;
  sndcart;
  LAMBDA_BETA;
  CART_EQ;
  DIMINDEX_FINITE_SUM;
  ARITH_RULE `x <= a ==> x <= a + b:num`;
  ARITH_RULE `x <= b ==> x + a <= a + b:num`];
|miz}));;

let FSTCART_CVECTOR_ZERO = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:821:4:FSTCART_CVECTOR_ZERO:0" {miz|fstcart (cvector_zero :real^2^(?924072,?924068)finite_sum) =
cvector_zero by CONJUNCT1 FSTCART_SNDCART_CVECTOR_ZERO;
|miz});;
let SNDCART_CVECTOR_ZERO = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:822:4:SNDCART_CVECTOR_ZERO:0" {miz|sndcart (cvector_zero :real^2^(?924077,?924081)finite_sum) =
cvector_zero by CONJUNCT2 FSTCART_SNDCART_CVECTOR_ZERO;
|miz});;

let FSTCART_SNDCART_CVECTOR_ADD = Miz3_inline.prove
 (`!x:complex^(M,N)finite_sum y.
  fstcart(x + y) = fstcart(x) + fstcart(y)
  /\ sndcart(x + y) = sndcart(x) + sndcart(y)`,
  ("@binding:Multivariate/cvectors.ml:824:4:FSTCART_SNDCART_CVECTOR_ADD:0", {miz|!(x:real^2^(M,N)finite_sum) y. (fstcart (x + y) = fstcart x + fstcart y /\
sndcart (x + y) = sndcart x + sndcart y) by REWRITE_TAC [REWRITE_RULE [clinear] CLINEAR_FSTCART_SNDCART];
|miz}));;

let FSTCART_SNDCART_CVECTOR_MUL = Miz3_inline.prove
  (`!x:complex^(M,N)finite_sum c.
  fstcart(c % x) = c % fstcart(x) /\ sndcart(c % x) = c % sndcart(x)`,
  ("@binding:Multivariate/cvectors.ml:830:4:FSTCART_SNDCART_CVECTOR_MUL:0", {miz|!(x:real^2^(M,N)finite_sum) c. (fstcart (c % x) = c % fstcart x /\ sndcart (c % x) = c % sndcart x) by REWRITE_TAC [REWRITE_RULE [clinear] CLINEAR_FSTCART_SNDCART];
|miz}));;

let PASTECART_TAC xs =
  REWRITE_TAC(PASTECART_EQ::FSTCART_PASTECART::SNDCART_PASTECART::xs);;

let PASTECART_CVECTOR_ZERO = Miz3_inline.prove
  (`pastecart (cvector_zero:complex^N) (cvector_zero:complex^M) = cvector_zero`,
  ("@binding:Multivariate/cvectors.ml:838:4:PASTECART_CVECTOR_ZERO:0", {miz|pastecart (cvector_zero :real^2^N) (cvector_zero :real^2^M) =
cvector_zero by PASTECART_TAC [FSTCART_SNDCART_CVECTOR_ZERO];
|miz}));;

let PASTECART_EQ_CVECTOR_ZERO = Miz3_inline.prove
  (`!x:complex^N y:complex^M.
    pastecart x y = cvector_zero <=> x = cvector_zero /\ y = cvector_zero`,
  ("@binding:Multivariate/cvectors.ml:842:4:PASTECART_EQ_CVECTOR_ZERO:0", {miz|!(x:real^2^N) (y:real^2^M). (pastecart x y = cvector_zero <=> x = cvector_zero /\ y = cvector_zero) by PASTECART_TAC [FSTCART_SNDCART_CVECTOR_ZERO];
|miz}));;

let PASTECART_CVECTOR_ADD = Miz3_inline.prove
  (`!x1 y2 x2:complex^N y2:complex^M.
  pastecart x1 y1 + pastecart x2 y2 = pastecart (x1 + x2) (y1 + y2)`,
  ("@binding:Multivariate/cvectors.ml:847:4:PASTECART_CVECTOR_ADD:0", {miz|parameter y1 be real^2^M;
!(x1:real^2^N) (y2:?924250) x2 y2. (pastecart x1 y1 + pastecart x2 y2 = pastecart (x1 + x2) (y1 + y2)) by PASTECART_TAC [FSTCART_SNDCART_CVECTOR_ADD];
|miz}));;

let PASTECART_CVECTOR_MUL = Miz3_inline.prove
  (`!x1 x2 c:complex.
  pastecart (c % x1) (c % y1) = c % pastecart x1 y1`, ("@binding:Multivariate/cvectors.ml:852:4:PASTECART_CVECTOR_MUL:0", {miz|parameter y1 be real^2^?924331;
!(x1:real^2^?924330) (x2:?924300) c. (pastecart (c % x1) (c % y1) = c % pastecart x1 y1) by PASTECART_TAC [FSTCART_SNDCART_CVECTOR_MUL];
|miz}));;


(* ========================================================================= *)
(* REAL AND IMAGINARY VECTORS                                                *)
(* ========================================================================= *)

let cvector_re = new_definition
  `cvector_re :complex^N -> real^N = vector_map Re`;;
let cvector_im = new_definition
  `cvector_im :complex^N -> real^N = vector_map Im`;;
let vector_to_cvector = new_definition
  `vector_to_cvector :real^N -> complex^N = vector_map Cx`;;

let CVECTOR_RE_COMPONENT = Miz3_inline.prove
  (`!x:complex^N i. (cvector_re x)$i = Re (x$i)`,
  ("@binding:Multivariate/cvectors.ml:868:4:CVECTOR_RE_COMPONENT:0", {miz|!(x:real^2^N) i. (cvector_re x$i = Re (x$i)) by REWRITE_TAC [cvector_re; VECTOR_MAP_COMPONENT];
|miz}));;
let CVECTOR_IM_COMPONENT = Miz3_inline.prove
  (`!x:complex^N i. (cvector_im x)$i = Im (x$i)`,
  ("@binding:Multivariate/cvectors.ml:871:4:CVECTOR_IM_COMPONENT:0", {miz|!(x:real^2^N) i. (cvector_im x$i = Im (x$i)) by REWRITE_TAC [cvector_im; VECTOR_MAP_COMPONENT];
|miz}));;
let VECTOR_TO_CVECTOR_COMPONENT = Miz3_inline.prove
  (`!x:real^N i. (vector_to_cvector x)$i = Cx(x$i)`,
  ("@binding:Multivariate/cvectors.ml:874:4:VECTOR_TO_CVECTOR_COMPONENT:0", {miz|!(x:real^N) i. (vector_to_cvector x$i = Cx (x$i)) by REWRITE_TAC [vector_to_cvector; VECTOR_MAP_COMPONENT];
|miz}));;

let VECTOR_TO_CVECTOR_ZERO = Miz3_inline.prove
  (`vector_to_cvector (vec 0) = cvector_zero:complex^N`,
  ("@binding:Multivariate/cvectors.ml:878:4:VECTOR_TO_CVECTOR_ZERO:0", {miz|vector_to_cvector (vec 0) = (cvector_zero :real^2^N) by (ONCE_REWRITE_TAC [CART_EQ] THEN REWRITE_TAC
  [VECTOR_TO_CVECTOR_COMPONENT; CVECTOR_ZERO_COMPONENT; VEC_COMPONENT]);
|miz}));;

let VECTOR_TO_CVECTOR_ZERO_EQ = Miz3_inline.prove
  (`!x:real^N. vector_to_cvector x = cvector_zero <=> x = vec 0`,
  ("@binding:Multivariate/cvectors.ml:884:4:VECTOR_TO_CVECTOR_ZERO_EQ:0", {miz|!(x:real^N). (vector_to_cvector x = cvector_zero <=> x = vec 0)
proof
  let x be real^N;
  vector_to_cvector x = cvector_zero ==> x = vec 0 [forward] by (ONCE_REWRITE_TAC [CART_EQ] THEN SIMP_TAC
    [VECTOR_TO_CVECTOR_COMPONENT;
    CVECTOR_ZERO_COMPONENT;
    VEC_COMPONENT;
    CX_INJ]);
  x = vec 0 ==> vector_to_cvector x = cvector_zero [backward] by SIMP_TAC [VECTOR_TO_CVECTOR_ZERO];
qed by EQ_TAC, forward, backward;
|miz}));;

let CVECTOR_ZERO_VEC0 = Miz3_inline.prove
  (`!x:complex^N. x = cvector_zero <=> cvector_re x = vec 0 /\ cvector_im x = vec 0`,
  ("@binding:Multivariate/cvectors.ml:891:4:CVECTOR_ZERO_VEC0:0", {miz|!(x:real^2^N). (x = cvector_zero <=> cvector_re x = vec 0 /\ cvector_im x = vec 0)
proof
  forall (x :real^2^N).
      (forall i.
           1 <= i /\ i <= dimindex (:N)
           ==> Re ((x :real^2^N)$i) = &0 /\ Im ((x :real^2^N)$i) = &0) <=>
      (forall i.
           1 <= i /\ i <= dimindex (:N) ==> Re ((x :real^2^N)$i) = &0) /\
      (forall i.
           1 <= i /\ i <= dimindex (:N) ==> Im ((x :real^2^N)$i) = &0) [sufficient2] by MESON_TAC [];
  (((!) :(real^2^N->bool)->bool)
   (\(x :real^2^N).
    ((((=) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(i :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((<=) :num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (i :num)))
           ((((<=) :num->num->bool) (i :num))
            ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
         ((((=) :real^2->real^2->bool)
           (((($) :real^2^N->num->real^2) (x :real^2^N)) (i :num)))
          (((($) :real^2^N->num->real^2) (cvector_zero :real^2^N))
           (i :num)))))))
     ((((/\) :bool->bool->bool)
       (((!) :(num->bool)->bool)
        (\(i :num).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((<=) :num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (i :num)))
            ((((<=) :num->num->bool) (i :num))
             ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
          ((((=) :real->real->bool)
            (((($) :real^N->num->real)
              ((cvector_re :real^2^N->real^N) (x :real^2^N))) (i :num)))
           (((($) :real^N->num->real)
             ((vec :num->real^N) ((NUMERAL :num->num) (_0 :num))))
            (i :num)))))))
      (((!) :(num->bool)->bool)
       (\(i :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((<=) :num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (i :num)))
           ((((<=) :num->num->bool) (i :num))
            ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
         ((((=) :real->real->bool)
           (((($) :real^N->num->real)
             ((cvector_im :real^2^N->real^N) (x :real^2^N))) (i :num)))
          (((($) :real^N->num->real)
            ((vec :num->real^N) ((NUMERAL :num->num) (_0 :num))))
           (i :num)))))))))) [sufficient] by REWRITE_TAC
    [CVECTOR_ZERO_COMPONENT;
    CVECTOR_RE_COMPONENT;
    CVECTOR_IM_COMPONENT;
    VEC_COMPONENT;
    COMPLEX_EQ;
    RE_CX;
    IM_CX], sufficient2;
qed by ONCE_REWRITE_TAC [CART_EQ], sufficient;
|miz}));;

let VECTOR_TO_CVECTOR_MUL = Miz3_inline.prove
  (`!a x:real^N. vector_to_cvector (a % x) = Cx a % vector_to_cvector x`,
  ("@binding:Multivariate/cvectors.ml:898:4:VECTOR_TO_CVECTOR_MUL:0", {miz|!a (x:real^N). (vector_to_cvector (a % x) = Cx a % vector_to_cvector x) by (ONCE_REWRITE_TAC [CART_EQ] THEN REWRITE_TAC
  [VECTOR_TO_CVECTOR_COMPONENT;
  CVECTOR_MUL_COMPONENT;
  VECTOR_MUL_COMPONENT;
  CX_MUL]);
|miz}));;

let CVECTOR_EQ = Miz3_inline.prove
  (`!x:complex^N y z.
    x = vector_to_cvector y + ii % vector_to_cvector z
    <=> cvector_re x = y /\ cvector_im x = z`,
  ("@binding:Multivariate/cvectors.ml:902:4:CVECTOR_EQ:0", {miz|!(x:real^2^N) y z. (x = vector_to_cvector y + ii % vector_to_cvector z <=>
cvector_re x = y /\ cvector_im x = z)
proof
  forall (x :real^2^N) (y :real^N) (z :real^N).
      (forall i.
           1 <= i /\ i <= dimindex (:N)
           ==> Re ((x :real^2^N)$i) = (y :real^N)$i /\
               Im ((x :real^2^N)$i) = (z :real^N)$i) <=>
      (forall i.
           1 <= i /\ i <= dimindex (:N)
           ==> Re ((x :real^2^N)$i) = (y :real^N)$i) /\
      (forall i.
           1 <= i /\ i <= dimindex (:N)
           ==> Im ((x :real^2^N)$i) = (z :real^N)$i) [sufficient3] by MESON_TAC [];
  forall (x :real^2^N) (y :real^N) (z :real^N).
      (forall i.
           1 <= i /\ i <= dimindex (:N)
           ==> (x :real^2^N)$i =
               Cx ((y :real^N)$i) + ii * Cx ((z :real^N)$i)) <=>
      (forall i.
           1 <= i /\ i <= dimindex (:N)
           ==> Re ((x :real^2^N)$i) = (y :real^N)$i) /\
      (forall i.
           1 <= i /\ i <= dimindex (:N)
           ==> Im ((x :real^2^N)$i) = (z :real^N)$i) [sufficient2] by REWRITE_TAC
    [COMPLEX_EQ;
    RE_CX;
    IM_CX;
    RE_ADD;
    IM_ADD;
    RE_MUL_II;
    REAL_NEG_0;
    REAL_ADD_RID;
    REAL_ADD_LID;
    IM_MUL_II], sufficient3;
  forall (x :real^2^N) (y :real^N) z.
      (forall i.
           1 <= i /\ i <= dimindex (:N)
           ==> (x :real^2^N)$i =
               (vector_to_cvector (y :real^N) + ii % vector_to_cvector z)$
               i) <=>
      (forall i.
           1 <= i /\ i <= dimindex (:N)
           ==> cvector_re (x :real^2^N)$i = (y :real^N)$i) /\
      (forall i.
           1 <= i /\ i <= dimindex (:N)
           ==> cvector_im (x :real^2^N)$i = z$i) [sufficient] by REWRITE_TAC
    [CVECTOR_ADD_COMPONENT;
    CVECTOR_MUL_COMPONENT;
    CVECTOR_RE_COMPONENT;
    CVECTOR_IM_COMPONENT;
    VECTOR_TO_CVECTOR_COMPONENT], sufficient2;
qed by ONCE_REWRITE_TAC [CART_EQ], sufficient;
|miz}));;

let CVECTOR_RE_VECTOR_TO_CVECTOR = Miz3_inline.prove
  (`!x:real^N. cvector_re (vector_to_cvector x) = x`,
  ("@binding:Multivariate/cvectors.ml:912:4:CVECTOR_RE_VECTOR_TO_CVECTOR:0", {miz|!(x:real^N). (cvector_re (vector_to_cvector x) = x) by (ONCE_REWRITE_TAC [CART_EQ] THEN REWRITE_TAC [CVECTOR_RE_COMPONENT; VECTOR_TO_CVECTOR_COMPONENT; RE_CX]);
|miz}));;

let CVECTOR_IM_VECTOR_TO_CVECTOR = Miz3_inline.prove
  (`!x:real^N. cvector_im (vector_to_cvector x) = vec 0`,
  ("@binding:Multivariate/cvectors.ml:917:4:CVECTOR_IM_VECTOR_TO_CVECTOR:0", {miz|!(x:real^N). (cvector_im (vector_to_cvector x) = vec 0) by (ONCE_REWRITE_TAC [CART_EQ] THEN REWRITE_TAC
  [CVECTOR_IM_COMPONENT; VECTOR_TO_CVECTOR_COMPONENT; IM_CX; VEC_COMPONENT]);
|miz}));;

let CVECTOR_IM_VECTOR_TO_CVECTOR_IM = Miz3_inline.prove
  (`!x:real^N. cvector_im (ii % vector_to_cvector x) = x`,
  ("@binding:Multivariate/cvectors.ml:923:4:CVECTOR_IM_VECTOR_TO_CVECTOR_IM:0", {miz|!(x:real^N). (cvector_im (ii % vector_to_cvector x) = x)
proof
  forall (x :real^N) i.
      1 <= i /\ i <= dimindex (:N)
      ==> cvector_im (ii % vector_to_cvector (x :real^N))$i =
          (x :real^N)$i [sufficient] by REWRITE_TAC
    [CVECTOR_IM_COMPONENT;
    VECTOR_TO_CVECTOR_COMPONENT;
    IM_CX;
    VEC_COMPONENT;
    CVECTOR_MUL_COMPONENT;
    IM_MUL_II;
    RE_CX];
qed by ONCE_REWRITE_TAC [CART_EQ], sufficient;
|miz}));;

let VECTOR_TO_CVECTOR_CVECTOR_RE_IM = Miz3_inline.prove
  (`!x:complex^N.
    vector_to_cvector (cvector_re x) + ii % vector_to_cvector (cvector_im x)
      = x`,
  ("@binding:Multivariate/cvectors.ml:929:4:VECTOR_TO_CVECTOR_CVECTOR_RE_IM:0", {miz|!(x:real^2^N). (vector_to_cvector (cvector_re x) +
ii % vector_to_cvector (cvector_im x) =
x)
proof
  let x be real^2^N;
  x =
  vector_to_cvector (cvector_re x) +
  ii % vector_to_cvector (cvector_im x) [sufficient] by REWRITE_TAC [CVECTOR_EQ];
qed by MATCH_MP_TAC EQ_SYM, sufficient;
|miz}));;

let CVECTOR_IM_VECTOR_TO_CVECTOR_RE_IM = Miz3_inline.prove
  (`!x y:real^N. cvector_im (vector_to_cvector x + ii % vector_to_cvector y) = y`,
  ("@binding:Multivariate/cvectors.ml:935:4:CVECTOR_IM_VECTOR_TO_CVECTOR_RE_IM:0", {miz|!(x:real^N) y. (cvector_im (vector_to_cvector x + ii % vector_to_cvector y) = y)
proof
  forall (x :real^N) y i.
      1 <= i /\ i <= dimindex (:N)
      ==> cvector_im
          (vector_to_cvector (x :real^N) + ii % vector_to_cvector y)$
          i =
          y$i [sufficient] by REWRITE_TAC
    [CVECTOR_IM_COMPONENT;
    CVECTOR_ADD_COMPONENT;
    CVECTOR_MUL_COMPONENT;
    VECTOR_TO_CVECTOR_COMPONENT;
    IM_ADD;
    IM_CX;
    IM_MUL_II;
    RE_CX;
    REAL_ADD_LID];
qed by ONCE_REWRITE_TAC [CART_EQ], sufficient;
|miz}));;

let CVECTOR_RE_VECTOR_TO_CVECTOR_RE_IM = Miz3_inline.prove
  (`!x y:real^N. cvector_re (vector_to_cvector x + ii % vector_to_cvector y)= x`,
  ("@binding:Multivariate/cvectors.ml:942:4:CVECTOR_RE_VECTOR_TO_CVECTOR_RE_IM:0", {miz|!(x:real^N) y. (cvector_re (vector_to_cvector x + ii % vector_to_cvector y) = x)
proof
  forall (x :real^N) y i.
      1 <= i /\ i <= dimindex (:N)
      ==> cvector_re
          (vector_to_cvector (x :real^N) + ii % vector_to_cvector y)$
          i =
          (x :real^N)$i [sufficient] by REWRITE_TAC
    [CVECTOR_RE_COMPONENT;
    CVECTOR_ADD_COMPONENT;
    CVECTOR_MUL_COMPONENT;
    RE_ADD;
    VECTOR_TO_CVECTOR_COMPONENT;
    RE_CX;
    RE_MUL_CX;
    RE_II;
    REAL_MUL_LZERO;
    REAL_ADD_RID];
qed by ONCE_REWRITE_TAC [CART_EQ], sufficient;
|miz}));;

let CVECTOR_RE_ADD = Miz3_inline.prove
  (`!x y:complex^N. cvector_re (x+y) = cvector_re x + cvector_re y`,
  ("@binding:Multivariate/cvectors.ml:949:4:CVECTOR_RE_ADD:0", {miz|!(x:real^2^N) y. (cvector_re (x + y) = cvector_re x + cvector_re y) by (ONCE_REWRITE_TAC [CART_EQ] THEN REWRITE_TAC
  [CVECTOR_RE_COMPONENT; VECTOR_ADD_COMPONENT; CVECTOR_ADD_COMPONENT; RE_ADD]);
|miz}));;

let CVECTOR_IM_ADD = Miz3_inline.prove
  (`!x y:complex^N. cvector_im (x+y) = cvector_im x + cvector_im y`,
  ("@binding:Multivariate/cvectors.ml:954:4:CVECTOR_IM_ADD:0", {miz|!(x:real^2^N) y. (cvector_im (x + y) = cvector_im x + cvector_im y) by (ONCE_REWRITE_TAC [CART_EQ] THEN REWRITE_TAC
  [CVECTOR_IM_COMPONENT; VECTOR_ADD_COMPONENT; CVECTOR_ADD_COMPONENT; IM_ADD]);
|miz}));;

let CVECTOR_RE_MUL = Miz3_inline.prove
  (`!a x:complex^N. cvector_re (Cx a % x) = a % cvector_re x`,
  ("@binding:Multivariate/cvectors.ml:960:4:CVECTOR_RE_MUL:0", {miz|!a (x:real^2^N). (cvector_re (Cx a % x) = a % cvector_re x) by (ONCE_REWRITE_TAC [CART_EQ] THEN REWRITE_TAC
  [CVECTOR_RE_COMPONENT;
  VECTOR_MUL_COMPONENT;
  CVECTOR_MUL_COMPONENT;
  RE_MUL_CX]);
|miz}));;

let CVECTOR_IM_MUL = Miz3_inline.prove
  (`!a x:complex^N. cvector_im (Cx a % x) = a % cvector_im x`,
  ("@binding:Multivariate/cvectors.ml:966:4:CVECTOR_IM_MUL:0", {miz|!a (x:real^2^N). (cvector_im (Cx a % x) = a % cvector_im x) by (ONCE_REWRITE_TAC [CART_EQ] THEN REWRITE_TAC
  [CVECTOR_IM_COMPONENT;
  VECTOR_MUL_COMPONENT;
  CVECTOR_MUL_COMPONENT;
  IM_MUL_CX]);
|miz}));;

let CVECTOR_RE_VECTOR_MAP = Miz3_inline.prove
  (`!f v:A^N. cvector_re (vector_map f v) = vector_map (Re o f) v`,
  ("@binding:Multivariate/cvectors.ml:972:4:CVECTOR_RE_VECTOR_MAP:0", {miz|!f (v:A^N). (cvector_re (vector_map f v) = vector_map (Re o f) v) by REWRITE_TAC [cvector_re; VECTOR_MAP_VECTOR_MAP];
|miz}));;

let CVECTOR_IM_VECTOR_MAP = Miz3_inline.prove
  (`!f v:A^N. cvector_im (vector_map f v) = vector_map (Im o f) v`,
  ("@binding:Multivariate/cvectors.ml:976:4:CVECTOR_IM_VECTOR_MAP:0", {miz|!f (v:A^N). (cvector_im (vector_map f v) = vector_map (Im o f) v) by REWRITE_TAC [cvector_im; VECTOR_MAP_VECTOR_MAP];
|miz}));;

let VECTOR_MAP_CVECTOR_RE = Miz3_inline.prove
  (`!f:real->A v:complex^N.
    vector_map f (cvector_re v) = vector_map (f o Re) v`,
  ("@binding:Multivariate/cvectors.ml:980:4:VECTOR_MAP_CVECTOR_RE:0", {miz|!(f:real->A) (v:real^2^N). (vector_map f (cvector_re v) = vector_map (f o Re) v) by REWRITE_TAC [cvector_re; VECTOR_MAP_VECTOR_MAP];
|miz}));;

let VECTOR_MAP_CVECTOR_IM = Miz3_inline.prove
  (`!f:real->A v:complex^N.
    vector_map f (cvector_im v) = vector_map (f o Im) v`,
  ("@binding:Multivariate/cvectors.ml:985:4:VECTOR_MAP_CVECTOR_IM:0", {miz|!(f:real->A) (v:real^2^N). (vector_map f (cvector_im v) = vector_map (f o Im) v) by REWRITE_TAC [cvector_im; VECTOR_MAP_VECTOR_MAP];
|miz}));;

let CVECTOR_RE_VECTOR_MAP2 = Miz3_inline.prove
  (`!f v1:A^N v2:B^N.
    cvector_re (vector_map2 f v1 v2) = vector_map2 (\x y. Re (f x y)) v1 v2`,
  ("@binding:Multivariate/cvectors.ml:990:4:CVECTOR_RE_VECTOR_MAP2:0", {miz|!(f:A->B->real^2) (v1:A^N) v2. (cvector_re (vector_map2 f v1 v2) = vector_map2 (\x y. Re (f x y)) v1 v2) by REWRITE_TAC [cvector_re; VECTOR_MAP_VECTOR_MAP2];
|miz}));;

let CVECTOR_IM_VECTOR_MAP2 = Miz3_inline.prove
  (`!f v1:A^N v2:B^N.
    cvector_im (vector_map2 f v1 v2) = vector_map2 (\x y. Im (f x y)) v1 v2`,
  ("@binding:Multivariate/cvectors.ml:995:4:CVECTOR_IM_VECTOR_MAP2:0", {miz|!(f:A->B->real^2) (v1:A^N) v2. (cvector_im (vector_map2 f v1 v2) = vector_map2 (\x y. Im (f x y)) v1 v2) by REWRITE_TAC [cvector_im; VECTOR_MAP_VECTOR_MAP2];
|miz}));;


(* ========================================================================= *)
(* FLATTENING COMPLEX VECTORS INTO REAL VECTORS                              *)
(*                                                                           *)
(* Note:                                                                     *)
(* Theoretically, the following could be defined more generally for matrices *)
(* instead of complex vectors, but this would require a "finite_prod" type   *)
(* constructor, which is not available right now, and which, at first sight, *)
(* would probably require dependent types.                                   *)
(* ========================================================================= *)

let cvector_flatten = new_definition
  `cvector_flatten (v:complex^N) :real^(N,N) finite_sum =
    pastecart (cvector_re v) (cvector_im v)`;;

let FLATTEN_RE_IM_COMPONENT = Miz3_inline.prove
  (`!v:complex^N i.
  1 <= i /\ i <= 2 * dimindex(:N)
    ==> (cvector_flatten v)$i =
      if i <= dimindex(:N)
      then (cvector_re v)$i
      else (cvector_im v)$(i-dimindex(:N))`,
  ("@binding:Multivariate/cvectors.ml:1015:4:FLATTEN_RE_IM_COMPONENT:0", {miz|!(v:real^2^N) i. (1 <= i /\ i <= 2 * dimindex (:N)
==> cvector_flatten v$i =
    (if i <= dimindex (:N)
     then cvector_re v$i
     else cvector_im v$(i - dimindex (:N)))) by SIMP_TAC
  [MULT_2; GSYM DIMINDEX_FINITE_SUM; cvector_flatten; pastecart; LAMBDA_BETA];
|miz}));;

let complex_vector = new_definition
  `complex_vector (v1,v2) :complex^N
    = vector_map2 (\x y. Cx x + ii * Cx y) v1 v2`;;

let COMPLEX_VECTOR_TRANSPOSE = Miz3_inline.prove(
  `!v1 v2:real^N.
  complex_vector (v1,v2) = vector_to_cvector v1 + ii % vector_to_cvector v2`,
  ("@binding:Multivariate/cvectors.ml:1029:4:COMPLEX_VECTOR_TRANSPOSE:0", {miz|!(v1:real^N) v2. (complex_vector (v1,v2) =
vector_to_cvector v1 + ii % vector_to_cvector v2)
proof
  forall (v1 :real^N) v2 i.
      1 <= i /\ i <= dimindex (:N)
      ==> complex_vector ((v1 :real^N),v2)$i =
          (vector_to_cvector (v1 :real^N) + ii % vector_to_cvector v2)$i [sufficient] by SIMP_TAC
    [complex_vector;
    CVECTOR_ADD_COMPONENT;
    CVECTOR_MUL_COMPONENT;
    VECTOR_TO_CVECTOR_COMPONENT;
    VECTOR_MAP2_COMPONENT];
qed by ONCE_REWRITE_TAC [CART_EQ], sufficient;
|miz}));;

let cvector_unflatten = new_definition
  `cvector_unflatten (v:real^(N,N) finite_sum) :complex^N
    = complex_vector (fstcart v, sndcart v)`;;

let UNFLATTEN_FLATTEN = Miz3_inline.prove
  (`cvector_unflatten o cvector_flatten = I :complex^N -> complex^N`,
  ("@binding:Multivariate/cvectors.ml:1040:4:UNFLATTEN_FLATTEN:0", {miz|(cvector_unflatten :real^(N,N)finite_sum->real^2^N) o cvector_flatten =
I by REWRITE_TAC
  [FUN_EQ_THM;
  o_DEF;
  I_DEF;
  cvector_flatten;
  cvector_unflatten;
  FSTCART_PASTECART;
  SNDCART_PASTECART;
  COMPLEX_VECTOR_TRANSPOSE;
  VECTOR_TO_CVECTOR_CVECTOR_RE_IM];
|miz}));;

let FLATTEN_UNFLATTEN = Miz3_inline.prove
  (`cvector_flatten o cvector_unflatten =
    I :real^(N,N) finite_sum -> real^(N,N) finite_sum`,
  ("@binding:Multivariate/cvectors.ml:1046:4:FLATTEN_UNFLATTEN:0", {miz|(cvector_flatten :real^2^N->real^(N,N)finite_sum) o cvector_unflatten =
I by REWRITE_TAC
  [FUN_EQ_THM;
  o_DEF;
  I_DEF;
  cvector_flatten;
  cvector_unflatten;
  PASTECART_FST_SND;
  COMPLEX_VECTOR_TRANSPOSE;
  CVECTOR_RE_VECTOR_TO_CVECTOR_RE_IM;
  CVECTOR_IM_VECTOR_TO_CVECTOR_RE_IM];
|miz}));;

let FLATTEN_CLINEAR = Miz3_inline.prove
  (`!f:complex^N->complex^M.
    clinear f ==> linear (cvector_flatten o f o cvector_unflatten)`,
  ("@binding:Multivariate/cvectors.ml:1053:4:FLATTEN_CLINEAR:0", {miz|!(f:real^2^N->real^2^M). (clinear f ==> linear (cvector_flatten o f o cvector_unflatten))
proof
  now [first]
    let x y be real^(N,N)finite_sum;
    let f be real^2^N->real^2^M;
    assume forall x y. f (x + y) = f x + f y [hyp];
    assume forall c x. f (c % x) = c % f x [hyp2];
    thus pastecart
    (cvector_re
    (f
    (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x + fstcart y)
    (sndcart x + sndcart y))))
    (cvector_im
    (f
    (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x + fstcart y)
    (sndcart x + sndcart y)))) =
    pastecart
    (cvector_re
     (f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x))) +
     cvector_re
     (f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart y) (sndcart y))))
    (cvector_im
     (f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x))) +
     cvector_im
     (f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart y) (sndcart y))))
    proof
      cvector_re
      (f
      (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x + fstcart y)
      (sndcart x + sndcart y))) =
      cvector_re
      (f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x))) +
      cvector_re
      (f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart y) (sndcart y))) [first2]
      proof
        forall i.
            1 <= i /\ i <= dimindex (:N)
            ==> (Cx (fstcart x$i) + Cx (fstcart y$i)) +
                ii * (Cx (sndcart x$i) + Cx (sndcart y$i)) =
                (Cx (fstcart x$i) + ii * Cx (sndcart x$i)) +
                Cx (fstcart y$i) +
                ii * Cx (sndcart y$i) [sufficient7] by SIMPLE_COMPLEX_ARITH_TAC, hyp, hyp2;
        forall i.
            1 <= i /\ i <= dimindex (:N)
            ==> vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x + fstcart y)
                (sndcart x + sndcart y)$
                i =
                (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x) +
                 vector_map2 (\x y. Cx x + ii * Cx y) (fstcart y) (sndcart y))$
                i [sufficient6] by SIMP_TAC
          [VECTOR_MAP2_COMPONENT;
          VECTOR_ADD_COMPONENT;
          CVECTOR_ADD_COMPONENT;
          CX_ADD;
          VECTOR_MUL_COMPONENT;
          CVECTOR_MUL_COMPONENT;
          FSTCART_CMUL;
          SNDCART_CMUL;
          CX_MUL], hyp, hyp2, sufficient7;
        vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x + fstcart y)
        (sndcart x + sndcart y) =
        vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x) +
        vector_map2 (\x y. Cx x + ii * Cx y) (fstcart y) (sndcart y) [sufficient5] by ONCE_REWRITE_TAC [CART_EQ], sufficient6;
        f
        (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x + fstcart y)
        (sndcart x + sndcart y)) =
        f
        (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x) +
         vector_map2 (\x y. Cx x + ii * Cx y) (fstcart y) (sndcart y)) [sufficient4] by AP_TERM_TAC, sufficient5;
        f
        (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x + fstcart y)
        (sndcart x + sndcart y)) =
        f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x)) +
        f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart y) (sndcart y)) [sufficient3] by ASSUM_LIST ((o) REWRITE_TAC (map GSYM)), hyp, hyp2, sufficient4;
        cvector_re
        (f
        (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x + fstcart y)
        (sndcart x + sndcart y))) =
        cvector_re
        (f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x)) +
         f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart y) (sndcart y))) [sufficient2] by AP_TERM_TAC, sufficient3;
      qed by REWRITE_TAC
        (map GSYM [CVECTOR_RE_ADD; CVECTOR_IM_ADD; CVECTOR_RE_MUL; CVECTOR_IM_MUL]), sufficient2;
      cvector_im
      (f
      (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x + fstcart y)
      (sndcart x + sndcart y))) =
      cvector_im
      (f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x))) +
      cvector_im
      (f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart y) (sndcart y))) [second]
      proof
        forall i.
            1 <= i /\ i <= dimindex (:N)
            ==> (Cx (fstcart x$i) + Cx (fstcart y$i)) +
                ii * (Cx (sndcart x$i) + Cx (sndcart y$i)) =
                (Cx (fstcart x$i) + ii * Cx (sndcart x$i)) +
                Cx (fstcart y$i) +
                ii * Cx (sndcart y$i) [sufficient13] by SIMPLE_COMPLEX_ARITH_TAC, hyp, hyp2;
        forall i.
            1 <= i /\ i <= dimindex (:N)
            ==> vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x + fstcart y)
                (sndcart x + sndcart y)$
                i =
                (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x) +
                 vector_map2 (\x y. Cx x + ii * Cx y) (fstcart y) (sndcart y))$
                i [sufficient12] by SIMP_TAC
          [VECTOR_MAP2_COMPONENT;
          VECTOR_ADD_COMPONENT;
          CVECTOR_ADD_COMPONENT;
          CX_ADD;
          VECTOR_MUL_COMPONENT;
          CVECTOR_MUL_COMPONENT;
          FSTCART_CMUL;
          SNDCART_CMUL;
          CX_MUL], hyp, hyp2, sufficient13;
        vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x + fstcart y)
        (sndcart x + sndcart y) =
        vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x) +
        vector_map2 (\x y. Cx x + ii * Cx y) (fstcart y) (sndcart y) [sufficient11] by ONCE_REWRITE_TAC [CART_EQ], sufficient12;
        f
        (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x + fstcart y)
        (sndcart x + sndcart y)) =
        f
        (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x) +
         vector_map2 (\x y. Cx x + ii * Cx y) (fstcart y) (sndcart y)) [sufficient10] by AP_TERM_TAC, sufficient11;
        f
        (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x + fstcart y)
        (sndcart x + sndcart y)) =
        f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x)) +
        f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart y) (sndcart y)) [sufficient9] by ASSUM_LIST ((o) REWRITE_TAC (map GSYM)), hyp, hyp2, sufficient10;
        cvector_im
        (f
        (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x + fstcart y)
        (sndcart x + sndcart y))) =
        cvector_im
        (f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x)) +
         f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart y) (sndcart y))) [sufficient8] by AP_TERM_TAC, sufficient9;
      qed by REWRITE_TAC
        (map GSYM [CVECTOR_RE_ADD; CVECTOR_IM_ADD; CVECTOR_RE_MUL; CVECTOR_IM_MUL]), sufficient8;
    qed by REPEAT (orelse_ AP_TERM_TAC MK_COMB_TAC), hyp, hyp2, first2, second;
  end;
  now [second2]
    let c be real;
    let f be real^2^N->real^2^M;
    let x be real^(N,N)finite_sum;
    assume forall x y. f (x + y) = f x + f y [hyp3];
    assume forall c x. f (c % x) = c % f x [hyp4];
    thus pastecart
    (cvector_re
    (f
    (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart (c % x))
    (sndcart (c % x)))))
    (cvector_im
    (f
    (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart (c % x))
    (sndcart (c % x))))) =
    pastecart
    (c %
     cvector_re
     (f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x))))
    (c %
     cvector_im
     (f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x))))
    proof
      cvector_re
      (f
      (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart (c % x))
      (sndcart (c % x)))) =
      c %
      cvector_re
      (f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x))) [first3]
      proof
        forall i.
            1 <= i /\ i <= dimindex (:N)
            ==> Cx c * Cx (fstcart x$i) + ii * Cx c * Cx (sndcart x$i) =
                Cx c * (Cx (fstcart x$i) + ii * Cx (sndcart x$i)) [sufficient19] by SIMPLE_COMPLEX_ARITH_TAC, hyp3, hyp4;
        forall i.
            1 <= i /\ i <= dimindex (:N)
            ==> vector_map2 (\x y. Cx x + ii * Cx y) (fstcart (c % x))
                (sndcart (c % x))$
                i =
                (Cx c %
                 vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x))$
                i [sufficient18] by SIMP_TAC
          [VECTOR_MAP2_COMPONENT;
          VECTOR_ADD_COMPONENT;
          CVECTOR_ADD_COMPONENT;
          CX_ADD;
          VECTOR_MUL_COMPONENT;
          CVECTOR_MUL_COMPONENT;
          FSTCART_CMUL;
          SNDCART_CMUL;
          CX_MUL], hyp3, hyp4, sufficient19;
        vector_map2 (\x y. Cx x + ii * Cx y) (fstcart (c % x))
        (sndcart (c % x)) =
        Cx c % vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x) [sufficient17] by ONCE_REWRITE_TAC [CART_EQ], sufficient18;
        f
        (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart (c % x))
        (sndcart (c % x))) =
        f (Cx c % vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x)) [sufficient16] by AP_TERM_TAC, sufficient17;
        f
        (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart (c % x))
        (sndcart (c % x))) =
        Cx c % f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x)) [sufficient15] by ASSUM_LIST ((o) REWRITE_TAC (map GSYM)), hyp3, hyp4, sufficient16;
        cvector_re
        (f
        (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart (c % x))
        (sndcart (c % x)))) =
        cvector_re
        (Cx c %
         f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x))) [sufficient14] by AP_TERM_TAC, sufficient15;
      qed by REWRITE_TAC
        (map GSYM [CVECTOR_RE_ADD; CVECTOR_IM_ADD; CVECTOR_RE_MUL; CVECTOR_IM_MUL]), sufficient14;
      cvector_im
      (f
      (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart (c % x))
      (sndcart (c % x)))) =
      c %
      cvector_im
      (f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x))) [second3]
      proof
        forall i.
            1 <= i /\ i <= dimindex (:N)
            ==> Cx c * Cx (fstcart x$i) + ii * Cx c * Cx (sndcart x$i) =
                Cx c * (Cx (fstcart x$i) + ii * Cx (sndcart x$i)) [sufficient25] by SIMPLE_COMPLEX_ARITH_TAC, hyp3, hyp4;
        forall i.
            1 <= i /\ i <= dimindex (:N)
            ==> vector_map2 (\x y. Cx x + ii * Cx y) (fstcart (c % x))
                (sndcart (c % x))$
                i =
                (Cx c %
                 vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x))$
                i [sufficient24] by SIMP_TAC
          [VECTOR_MAP2_COMPONENT;
          VECTOR_ADD_COMPONENT;
          CVECTOR_ADD_COMPONENT;
          CX_ADD;
          VECTOR_MUL_COMPONENT;
          CVECTOR_MUL_COMPONENT;
          FSTCART_CMUL;
          SNDCART_CMUL;
          CX_MUL], hyp3, hyp4, sufficient25;
        vector_map2 (\x y. Cx x + ii * Cx y) (fstcart (c % x))
        (sndcart (c % x)) =
        Cx c % vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x) [sufficient23] by ONCE_REWRITE_TAC [CART_EQ], sufficient24;
        f
        (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart (c % x))
        (sndcart (c % x))) =
        f (Cx c % vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x)) [sufficient22] by AP_TERM_TAC, sufficient23;
        f
        (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart (c % x))
        (sndcart (c % x))) =
        Cx c % f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x)) [sufficient21] by ASSUM_LIST ((o) REWRITE_TAC (map GSYM)), hyp3, hyp4, sufficient22;
        cvector_im
        (f
        (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart (c % x))
        (sndcart (c % x)))) =
        cvector_im
        (Cx c %
         f (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x) (sndcart x))) [sufficient20] by AP_TERM_TAC, sufficient21;
      qed by REWRITE_TAC
        (map GSYM [CVECTOR_RE_ADD; CVECTOR_IM_ADD; CVECTOR_RE_MUL; CVECTOR_IM_MUL]), sufficient20;
    qed by REPEAT (orelse_ AP_TERM_TAC MK_COMB_TAC), hyp3, hyp4, first3, second3;
  end;
  forall (f :real^2^N->real^2^M).
      (forall x y.
           (f :real^2^N->real^2^M) (x + y) =
           (f :real^2^N->real^2^M) x + (f :real^2^N->real^2^M) y) /\
      (forall c x.
           (f :real^2^N->real^2^M) (c % x) =
           c % (f :real^2^N->real^2^M) x)
      ==> (forall x y.
               pastecart
               (cvector_re
               ((f :real^2^N->real^2^M)
               (vector_map2 (\x y. Cx x + ii * Cx y)
                (fstcart x + fstcart y)
               (sndcart x + sndcart y))))
               (cvector_im
               ((f :real^2^N->real^2^M)
               (vector_map2 (\x y. Cx x + ii * Cx y)
                (fstcart x + fstcart y)
               (sndcart x + sndcart y)))) =
               pastecart
               (cvector_re
                ((f :real^2^N->real^2^M)
                (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x)
                (sndcart x))) +
                cvector_re
                ((f :real^2^N->real^2^M)
                (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart y)
                (sndcart y))))
               (cvector_im
                ((f :real^2^N->real^2^M)
                (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x)
                (sndcart x))) +
                cvector_im
                ((f :real^2^N->real^2^M)
                (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart y)
                (sndcart y))))) /\
          (forall c x.
               pastecart
               (cvector_re
               ((f :real^2^N->real^2^M)
               (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart (c % x))
               (sndcart (c % x)))))
               (cvector_im
               ((f :real^2^N->real^2^M)
               (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart (c % x))
               (sndcart (c % x))))) =
               pastecart
               (c %
                cvector_re
                ((f :real^2^N->real^2^M)
                (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x)
                (sndcart x))))
               (c %
                cvector_im
                ((f :real^2^N->real^2^M)
                (vector_map2 (\x y. Cx x + ii * Cx y) (fstcart x)
                (sndcart x))))) [sufficient] by REPEAT STRIP_TAC, first, second2;
qed by REWRITE_TAC
  [clinear;
  linear;
  cvector_flatten;
  cvector_unflatten;
  o_DEF;
  FSTCART_ADD;
  SNDCART_ADD;
  PASTECART_ADD;
  complex_vector;
  GSYM PASTECART_CMUL], sufficient;
|miz}));;

let FLATTEN_MAP = Miz3_inline.prove
  (`!f g.
    f = vector_map g
      ==> !x:complex^N.
        cvector_flatten (vector_map f x) = vector_map g (cvector_flatten x)`,
  ("@binding:Multivariate/cvectors.ml:1068:4:FLATTEN_MAP:0", {miz|!f g. (f = vector_map g
==> (forall (x :real^2^N).
         cvector_flatten (vector_map f (x :real^2^N)) =
         vector_map g (cvector_flatten (x :real^2^N)))) by SIMP_TAC
  [cvector_flatten;
  CVECTOR_RE_VECTOR_MAP;
  CVECTOR_IM_VECTOR_MAP;
  GSYM PASTECART_VECTOR_MAP;
  VECTOR_MAP_CVECTOR_RE;
  VECTOR_MAP_CVECTOR_IM;
  o_DEF;
  IM_DEF;
  RE_DEF;
  VECTOR_MAP_COMPONENT];
|miz}));;

let FLATTEN_NEG = Miz3_inline.prove
  (`!x:complex^N. cvector_flatten (--x) = --(cvector_flatten x)`,
  ("@binding:Multivariate/cvectors.ml:1077:4:FLATTEN_NEG:0", {miz|!(x:real^2^N). (cvector_flatten (--x) = --cvector_flatten x) by (REWRITE_TAC [cvector_neg; MATCH_MP FLATTEN_MAP COMPLEX_NEG_IS_A_MAP] THEN REWRITE_TAC [VECTOR_NEG_IS_A_MAP]);
|miz}));;

let CVECTOR_NEG_ALT = Miz3_inline.prove
  (`!x:complex^N. --x = cvector_unflatten (--(cvector_flatten x))`,
  ("@binding:Multivariate/cvectors.ml:1082:4:CVECTOR_NEG_ALT:0", {miz|!(x:real^2^N). (--x = cvector_unflatten (--cvector_flatten x)) by REWRITE_TAC
  [GSYM FLATTEN_NEG;
  REWRITE_RULE [o_DEF; FUN_EQ_THM; I_DEF] UNFLATTEN_FLATTEN];
|miz}));;

let FLATTEN_MAP2 = Miz3_inline.prove(
  `!f g.
    f = vector_map2 g ==>
      !x y:complex^N.
        cvector_flatten (vector_map2 f x y) =
          vector_map2 g (cvector_flatten x) (cvector_flatten y)`,
  ("@binding:Multivariate/cvectors.ml:1087:4:FLATTEN_MAP2:0", {miz|!f g. (f = vector_map2 g
==> (forall (x :real^2^N) y.
         cvector_flatten (vector_map2 f (x :real^2^N) y) =
         vector_map2 g (cvector_flatten (x :real^2^N))
         (cvector_flatten y)))
proof
  forall f g.
      f = (vector_map2 :(real->real->real)->real^2->real^2->real^2) g
      ==> (forall x y.
               (pastecart :real^N->real^N->real^(N,N)finite_sum)
               (vector_map2
                (\x y.
                     Re
                     ((vector_map2 :(real->real->real)->real^2->real^2->real^2)
                      g
                      x
                     y))
                x
               y)
               (vector_map2
                (\x y.
                     Im
                     ((vector_map2 :(real->real->real)->real^2->real^2->real^2)
                      g
                      x
                     y))
                x
               y) =
               (pastecart :real^N->real^N->real^(N,N)finite_sum)
               (vector_map2 (\x y. (g o Re) x (Re y)) x y)
               (vector_map2 (\x y. (g o Im) x (Im y)) x y)) [sufficient2] by REWRITE_TAC [FUN_EQ_THM; IM_DEF; RE_DEF; VECTOR_MAP2_COMPONENT; o_DEF];
  (((!) :((real^2->real^2->real^2)->bool)->bool)
   (\(f :real^2->real^2->real^2).
    (((!) :((real->real->real)->bool)->bool)
     (\(g :real->real->real).
      ((((==>) :bool->bool->bool)
        ((((=) :(real^2->real^2->real^2)->(real^2->real^2->real^2)->bool)
          (f :real^2->real^2->real^2))
         ((vector_map2 :(real->real->real)->real^2->real^2->real^2)
          (g :real->real->real))))
       (((!) :(real^2^N->bool)->bool)
        (\(x :real^2^N).
         (((!) :(real^2^N->bool)->bool)
          (\(y :real^2^N).
           ((((=) :real^(N,N)finite_sum->real^(N,N)finite_sum->bool)
             (((pastecart :real^N->real^N->real^(N,N)finite_sum)
               ((((vector_map2 :(real^2->real^2->real)->real^2^N->real^2^N->real^N)
                  (\(x :real^2).
                   (\(y :real^2).
                    ((Re :real^2->real)
                     ((((vector_map2 :(real->real->real)->real^2->real^2->real^2)
                        (g :real->real->real)) (x :real^2)) (y :real^2))))))
                 (x :real^2^N)) (y :real^2^N)))
              ((((vector_map2 :(real^2->real^2->real)->real^2^N->real^2^N->real^N)
                 (\(x :real^2).
                  (\(y :real^2).
                   ((Im :real^2->real)
                    ((((vector_map2 :(real->real->real)->real^2->real^2->real^2)
                       (g :real->real->real)) (x :real^2)) (y :real^2))))))
                (x :real^2^N)) (y :real^2^N))))
            (((pastecart :real^N->real^N->real^(N,N)finite_sum)
              ((((vector_map2 :(real->real->real)->real^N->real^N->real^N)
                 (g :real->real->real))
                ((cvector_re :real^2^N->real^N) (x :real^2^N)))
               ((cvector_re :real^2^N->real^N) (y :real^2^N))))
             ((((vector_map2 :(real->real->real)->real^N->real^N->real^N)
                (g :real->real->real))
               ((cvector_im :real^2^N->real^N) (x :real^2^N)))
              ((cvector_im :real^2^N->real^N) (y :real^2^N)))))))))))))) [sufficient] by REWRITE_TAC
    [cvector_re; cvector_im; VECTOR_MAP2_LVECTOR_MAP; VECTOR_MAP2_RVECTOR_MAP], sufficient2;
qed by SIMP_TAC
  [cvector_flatten;
  CVECTOR_RE_VECTOR_MAP2;
  CVECTOR_IM_VECTOR_MAP2;
  CVECTOR_RE_VECTOR_MAP2;
  GSYM PASTECART_VECTOR_MAP2], sufficient;
|miz}));;

let FLATTEN_ADD = Miz3_inline.prove
  (`!x y:complex^N.
    cvector_flatten (x+y) = cvector_flatten x + cvector_flatten y`,
  ("@binding:Multivariate/cvectors.ml:1100:4:FLATTEN_ADD:0", {miz|!(x:real^2^N) y. (cvector_flatten (x + y) = cvector_flatten x + cvector_flatten y) by (REWRITE_TAC [cvector_add; MATCH_MP FLATTEN_MAP2 COMPLEX_ADD_IS_A_MAP] THEN REWRITE_TAC [VECTOR_ADD_IS_A_MAP]);
|miz}));;

let CVECTOR_ADD_ALT = Miz3_inline.prove
  (`!x y:complex^N.
    x+y = cvector_unflatten (cvector_flatten x + cvector_flatten y)`,
  ("@binding:Multivariate/cvectors.ml:1106:4:CVECTOR_ADD_ALT:0", {miz|!(x:real^2^N) y. (x + y = cvector_unflatten (cvector_flatten x + cvector_flatten y)) by REWRITE_TAC
  [GSYM FLATTEN_ADD;
  REWRITE_RULE [o_DEF; FUN_EQ_THM; I_DEF] UNFLATTEN_FLATTEN];
|miz}));;

let FLATTEN_SUB = Miz3_inline.prove
  (`!x y:complex^N. cvector_flatten (x-y) = cvector_flatten x - cvector_flatten y`,
  ("@binding:Multivariate/cvectors.ml:1112:4:FLATTEN_SUB:0", {miz|!(x:real^2^N) y. (cvector_flatten (x - y) = cvector_flatten x - cvector_flatten y) by (REWRITE_TAC [cvector_sub; MATCH_MP FLATTEN_MAP2 COMPLEX_SUB_IS_A_MAP] THEN REWRITE_TAC [VECTOR_SUB_IS_A_MAP]);
|miz}));;

let CVECTOR_SUB_ALT = Miz3_inline.prove
  (`!x y:complex^N. x-y = cvector_unflatten (cvector_flatten x - cvector_flatten y)`,
  ("@binding:Multivariate/cvectors.ml:1117:4:CVECTOR_SUB_ALT:0", {miz|!(x:real^2^N) y. (x - y = cvector_unflatten (cvector_flatten x - cvector_flatten y)) by REWRITE_TAC
  [GSYM FLATTEN_SUB;
  REWRITE_RULE [o_DEF; FUN_EQ_THM; I_DEF] UNFLATTEN_FLATTEN];
|miz}));;


(* ========================================================================= *)
(* CONJUGATE VECTOR.                                                         *)
(* ========================================================================= *)

let cvector_cnj = new_definition
  `cvector_cnj : complex^N->complex^N = vector_map cnj`;;

let CVECTOR_MAP_PROPERTY thm =
  VECTOR_MAP_PROPERTY thm [cvector_zero;cvector_add;cvector_sub;cvector_neg;
  cvector_mul;cvector_cnj;cvector_re;cvector_im];;

let CVECTOR_CNJ_ADD = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:1134:4:CVECTOR_CNJ_ADD:0" {miz|!(x:real^2^N) y. (cvector_cnj (x + y) = cvector_cnj x + cvector_cnj y) by CVECTOR_MAP_PROPERTY
  `!x y:complex^N. cvector_cnj (x+y) = cvector_cnj x + cvector_cnj y`
  CNJ_ADD;
|miz});;

let CVECTOR_CNJ_SUB = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:1138:4:CVECTOR_CNJ_SUB:0" {miz|!(x:real^2^N) y. (cvector_cnj (x - y) = cvector_cnj x - cvector_cnj y) by CVECTOR_MAP_PROPERTY
  `!x y:complex^N. cvector_cnj (x-y) = cvector_cnj x - cvector_cnj y`
  CNJ_SUB;
|miz});;

let CVECTOR_CNJ_NEG = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:1142:4:CVECTOR_CNJ_NEG:0" {miz|!(x:real^2^N). (cvector_cnj (--x) = --cvector_cnj x) by CVECTOR_MAP_PROPERTY
  `!x:complex^N. cvector_cnj (--x) = --(cvector_cnj x)` CNJ_NEG;
|miz});;

let CVECTOR_RE_CNJ = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:1146:4:CVECTOR_RE_CNJ:0" {miz|!(x:real^2^N). (cvector_re (cvector_cnj x) = cvector_re x) by CVECTOR_MAP_PROPERTY
  `!x:complex^N. cvector_re (cvector_cnj x) = cvector_re x`
  RE_CNJ;
|miz});;

let CVECTOR_IM_CNJ = Miz3_inline.prove
  (`!x:complex^N. cvector_im (cvector_cnj x) = --(cvector_im x)`,
  ("@binding:Multivariate/cvectors.ml:1150:4:CVECTOR_IM_CNJ:0", {miz|!(x:real^2^N). (cvector_im (cvector_cnj x) = --cvector_im x) by VECTOR_MAP_PROPERTY_TAC [cvector_im; cvector_cnj; VECTOR_NEG_IS_A_MAP] IM_CNJ;
|miz}));;

let CVECTOR_CNJ_CNJ = (Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:1154:4:CVECTOR_CNJ_CNJ:0" {miz|!(x:real^2^N). (cvector_cnj (cvector_cnj x) = x) by CVECTOR_MAP_PROPERTY
  `!x:complex^N. cvector_cnj (cvector_cnj x) = x` CNJ_CNJ;
|miz});;


(* ========================================================================= *)
(* CROSS PRODUCTS IN COMPLEX^3.                                              *)
(* ========================================================================= *)

prioritize_vector();;

parse_as_infix("ccross",(20,"right"));;

let ccross = new_definition
  `((ccross):complex^3 -> complex^3 -> complex^3) x y = vector [
    x$2 * y$3 - x$3 * y$2;
    x$3 * y$1 - x$1 * y$3;
    x$1 * y$2 - x$2 * y$1
  ]`;;

let CCROSS_COMPONENT = Miz3_inline.prove
  (`!x y:complex^3.
  (x ccross y)$1 = x$2 * y$3 - x$3 * y$2
  /\ (x ccross y)$2 = x$3 * y$1 - x$1 * y$3
  /\ (x ccross y)$3 = x$1 * y$2 - x$2 * y$1`,
  ("@binding:Multivariate/cvectors.ml:1174:4:CCROSS_COMPONENT:0", {miz|forall x y.
    (x ccross y)$1 = x$2 * y$3 - x$3 * y$2 /\
    (x ccross y)$2 = x$3 * y$1 - x$1 * y$3 /\
    (x ccross y)$3 = x$1 * y$2 - x$2 * y$1 by REWRITE_TAC [ccross; VECTOR_3];
|miz}));;

(* simple handy instantiation of CART_EQ for dimension 3*)
let CART_EQ3 = Miz3_inline.prove
  (`!x y:complex^3. x = y <=> x$1 = y$1 /\ x$2 = y$2 /\ x$3 = y$3`,
  ("@binding:Multivariate/cvectors.ml:1182:4:CART_EQ3:0", {miz|!(x:real^2^3) y. (x = y <=> x$1 = y$1 /\ x$2 = y$2 /\ x$3 = y$3) by (GEN_REWRITE_TAC (PATH_CONV "rbrblr") [CART_EQ] THEN REWRITE_TAC [DIMINDEX_3; FORALL_3]);
|miz}));;

let CCROSS_TAC lemmas =
  REWRITE_TAC(CART_EQ3::CCROSS_COMPONENT::lemmas)
  THEN SIMPLE_COMPLEX_ARITH_TAC;;

let CCROSS_LZERO = Miz3_inline.prove
  (`!x:complex^3. cvector_zero ccross x = cvector_zero`,
  ("@binding:Multivariate/cvectors.ml:1191:4:CCROSS_LZERO:0", {miz|forall x. cvector_zero ccross x = cvector_zero by CCROSS_TAC [CVECTOR_ZERO_COMPONENT];
|miz}));;

let CCROSS_RZERO = Miz3_inline.prove
  (`!x:complex^3. x ccross cvector_zero = cvector_zero`,
  ("@binding:Multivariate/cvectors.ml:1195:4:CCROSS_RZERO:0", {miz|forall x. x ccross cvector_zero = cvector_zero by CCROSS_TAC [CVECTOR_ZERO_COMPONENT];
|miz}));;

let CCROSS_SKEW = Miz3_inline.prove
  (`!x y:complex^3. (x ccross y) = --(y ccross x)`,
  ("@binding:Multivariate/cvectors.ml:1199:4:CCROSS_SKEW:0", {miz|forall x y. x ccross y = --(y ccross x) by CCROSS_TAC [CVECTOR_NEG_COMPONENT];
|miz}));;

let CCROSS_REFL = Miz3_inline.prove
  (`!x:complex^3. x ccross x = cvector_zero`,
  ("@binding:Multivariate/cvectors.ml:1203:4:CCROSS_REFL:0", {miz|forall x. x ccross x = cvector_zero by CCROSS_TAC [CVECTOR_ZERO_COMPONENT];
|miz}));;

let CCROSS_LADD = Miz3_inline.prove
  (`!x y z:complex^3. (x + y) ccross z = (x ccross z) + (y ccross z)`,
  ("@binding:Multivariate/cvectors.ml:1207:4:CCROSS_LADD:0", {miz|forall x y z. (x + y) ccross z = x ccross z + y ccross z by CCROSS_TAC [CVECTOR_ADD_COMPONENT];
|miz}));;

let CCROSS_RADD = Miz3_inline.prove
  (`!x y z:complex^3. x ccross(y + z) = (x ccross y) + (x ccross z)`,
  ("@binding:Multivariate/cvectors.ml:1211:4:CCROSS_RADD:0", {miz|forall x y z. x ccross (y + z) = x ccross y + x ccross z by CCROSS_TAC [CVECTOR_ADD_COMPONENT];
|miz}));;

let CCROSS_LMUL = Miz3_inline.prove
  (`!c x y:complex^3. (c % x) ccross y = c % (x ccross y)`,
  ("@binding:Multivariate/cvectors.ml:1215:4:CCROSS_LMUL:0", {miz|forall c x y. c % x ccross y = c % (x ccross y) by CCROSS_TAC [CVECTOR_MUL_COMPONENT];
|miz}));;

let CCROSS_RMUL = Miz3_inline.prove
  (`!c x y:complex^3. x ccross (c % y) = c % (x ccross y)`,
  ("@binding:Multivariate/cvectors.ml:1219:4:CCROSS_RMUL:0", {miz|forall c x y. x ccross c % y = c % (x ccross y) by CCROSS_TAC [CVECTOR_MUL_COMPONENT];
|miz}));;

let CCROSS_LNEG = Miz3_inline.prove
  (`!x y:complex^3. (--x) ccross y = --(x ccross y)`,
  ("@binding:Multivariate/cvectors.ml:1223:4:CCROSS_LNEG:0", {miz|forall x y. --x ccross y = --(x ccross y) by CCROSS_TAC [CVECTOR_NEG_COMPONENT];
|miz}));;

let CCROSS_RNEG = Miz3_inline.prove
  (`!x y:complex^3. x ccross (--y) = --(x ccross y)`,
  ("@binding:Multivariate/cvectors.ml:1227:4:CCROSS_RNEG:0", {miz|forall x y. x ccross --y = --(x ccross y) by CCROSS_TAC [CVECTOR_NEG_COMPONENT];
|miz}));;

let CCROSS_JACOBI = Miz3_inline.prove
 (`!(x:complex^3) y z.
    x ccross (y ccross z) + y ccross (z ccross x) + z ccross (x ccross y) =
      cvector_zero`,
  ("@binding:Multivariate/cvectors.ml:1231:4:CCROSS_JACOBI:0", {miz|forall x y z.
    x ccross y ccross z + y ccross z ccross x + z ccross x ccross y =
    cvector_zero
proof
  forall x y z.
      (x ccross y ccross z + y ccross z ccross x + z ccross x ccross y)$1 =
      (cvector_zero :real^2^3)$1 /\
      (x ccross y ccross z + y ccross z ccross x + z ccross x ccross y)$2 =
      (cvector_zero :real^2^3)$2 /\
      (x ccross y ccross z + y ccross z ccross x + z ccross x ccross y)$3 =
      (cvector_zero :real^2^3)$3 [sufficient] by (REWRITE_TAC [CVECTOR_ADD_COMPONENT; CCROSS_COMPONENT; CVECTOR_ZERO_COMPONENT] THEN SIMPLE_COMPLEX_ARITH_TAC);
qed by REWRITE_TAC [CART_EQ3], sufficient;
|miz}));;


(* ========================================================================= *)
(* DOT PRODUCTS IN COMPLEX^N                                                 *)
(*                                                                           *)
(* Only difference with the real case:                                       *)
(* we take the conjugate of the 2nd argument                                 *)
(* ========================================================================= *)

prioritize_complex();;

parse_as_infix("cdot",(20,"right"));;

let cdot = new_definition
  `(cdot) (x:complex^N) (y:complex^N) =
    vsum (1..dimindex(:N)) (\i. x$i * cnj(y$i))`;;

(* The dot product is symmetric MODULO the conjugate *)
let CDOT_SYM = Miz3_inline.prove
  (`!x:complex^N y. x cdot y = cnj (y cdot x)`,
  ("@binding:Multivariate/cvectors.ml:1256:4:CDOT_SYM:0", {miz|!(x:real^2^N) y. (x cdot y = cnj (y cdot x))
proof
  forall (x :real^2^N) (y :real^2^N).
      vsum (1..dimindex (:N))
      (\i. (x :real^2^N)$i * cnj ((y :real^2^N)$i)) =
      cnj
      (vsum (1..dimindex (:N))
      (\i. (y :real^2^N)$i * cnj ((x :real^2^N)$i))) [sufficient] by REWRITE_TAC [MATCH_MP (SPEC_ALL CNJ_VSUM)
    (SPEC `dimindex (:N)`
       (GEN_ALL
          (CONJUNCT1 (SPEC_ALL (REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_1))))); CNJ_MUL; CNJ_CNJ; COMPLEX_MUL_SYM];
qed by REWRITE_TAC [cdot], sufficient;
|miz}));;

let REAL_CDOT_SELF = Miz3_inline.prove
  (`!x:complex^N. real(x cdot x)`,
  ("@binding:Multivariate/cvectors.ml:1263:4:REAL_CDOT_SELF:0", {miz|!(x:real^2^N). (real (x cdot x)) by REWRITE_TAC [REAL_CNJ; GSYM CDOT_SYM];
|miz}));;

(* The following theorems are usual axioms of the hermitian dot product, they are proved later on.
 * let CDOT_SELF_POS = prove(`!x:complex^N. &0 <= real_of_complex (x cdot x)`, ...
 * let CDOT_EQ_0 = prove(`!x:complex^N. x cdot x = Cx(&0) <=> x = cvector_zero`
 *)

let CDOT_LADD = Miz3_inline.prove
  (`!x:complex^N y z. (x + y) cdot z = (x cdot z) + (y cdot z)`,
  ("@binding:Multivariate/cvectors.ml:1272:4:CDOT_LADD:0", {miz|!(x:real^2^N) y z. ((x + y) cdot z = x cdot z + y cdot z)
proof
  forall (x :real^2^N) y (z :real^2^N).
      vsum (1..dimindex (:N))
      (\i. ((x :real^2^N) + y)$i * cnj ((z :real^2^N)$i)) =
      vsum (1..dimindex (:N))
      (\x'.
           (x :real^2^N)$x' * cnj ((z :real^2^N)$x') +
           y$x' * cnj ((z :real^2^N)$x')) [sufficient2]
  proof
    let x y z be real^2^N;
    now [sufficient4]
      let x' be num;
      thus x' IN 1..dimindex (:N)
      ==> (\i. (x + y)$i * cnj (z$i)) x' =
          (\x'. x$x' * cnj (z$x') + y$x' * cnj (z$x')) x'
      proof
        assume x' IN 1..dimindex (:N) [hyp];
        (x + y)$x' * cnj (z$x') = x$x' * cnj (z$x') + y$x' * cnj (z$x') [sufficient5] by REWRITE_TAC [SPECL
          [`(x:real^2^N)$(x':num)`;
          `(y:real^2^N)$(x':num)`;
          `cnj ((z:real^2^N)$(x':num))`] (GSYM COMPLEX_ADD_RDISTRIB); CVECTOR_ADD_COMPONENT];
      qed by REWRITE_TAC [FUN_EQ_THM], sufficient5;
    end;
    forall x'.
        x' IN 1..dimindex (:N)
        ==> (\i. (x + y)$i * cnj (z$i)) x' =
            (\x'. x$x' * cnj (z$x') + y$x' * cnj (z$x')) x' [sufficient3] by GEN_TAC, sufficient4;
  qed by MATCH_MP_TAC VSUM_EQ, sufficient3;
  forall (x :real^2^N) y (z :real^2^N).
      vsum (1..dimindex (:N))
      (\i. ((x :real^2^N) + y)$i * cnj ((z :real^2^N)$i)) =
      vsum (1..dimindex (:N))
      (\i. (x :real^2^N)$i * cnj ((z :real^2^N)$i)) +
      vsum (1..dimindex (:N)) (\i. y$i * cnj ((z :real^2^N)$i)) [sufficient] by REWRITE_TAC
    [MATCH_MP (GSYM VSUM_ADD)
       (SPEC `dimindex (:N)`
          (GEN_ALL
             (CONJUNCT1 (SPEC_ALL (REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_1)))))], sufficient2;
qed by REWRITE_TAC [cdot], sufficient;
|miz}));;

let CDOT_RADD = Miz3_inline.prove
  (`!x:complex^N y z. x cdot (y + z) = (x cdot y) + (x cdot z)`,
  ("@binding:Multivariate/cvectors.ml:1283:4:CDOT_RADD:0", {miz|!(x:real^2^N) y z. (x cdot (y + z) = x cdot y + x cdot z)
proof
  forall (x :real^2^N) (y :real^2^N) z.
      vsum (1..dimindex (:N))
      (\i. (x :real^2^N)$i * cnj (((y :real^2^N) + z)$i)) =
      vsum (1..dimindex (:N))
      (\x'.
           (x :real^2^N)$x' * cnj ((y :real^2^N)$x') +
           (x :real^2^N)$x' * cnj (z$x')) [sufficient2]
  proof
    let x y z be real^2^N;
    now [sufficient4]
      let x' be num;
      thus x' IN 1..dimindex (:N)
      ==> (\i. x$i * cnj ((y + z)$i)) x' =
          (\x'. x$x' * cnj (y$x') + x$x' * cnj (z$x')) x'
      proof
        assume x' IN 1..dimindex (:N) [hyp];
        x$x' * cnj ((y + z)$x') = x$x' * cnj (y$x') + x$x' * cnj (z$x') [sufficient5] by REWRITE_TAC [SPECL
          [`(x:real^2^N)$(x':num)`;
          `cnj((y:real^2^N)$(x':num))`;
          `cnj ((z:real^2^N)$(x':num))`] (GSYM COMPLEX_ADD_LDISTRIB); CNJ_ADD; CVECTOR_ADD_COMPONENT];
      qed by REWRITE_TAC [FUN_EQ_THM], sufficient5;
    end;
    forall x'.
        x' IN 1..dimindex (:N)
        ==> (\i. x$i * cnj ((y + z)$i)) x' =
            (\x'. x$x' * cnj (y$x') + x$x' * cnj (z$x')) x' [sufficient3] by GEN_TAC, sufficient4;
  qed by MATCH_MP_TAC VSUM_EQ, sufficient3;
  forall (x :real^2^N) (y :real^2^N) z.
      vsum (1..dimindex (:N))
      (\i. (x :real^2^N)$i * cnj (((y :real^2^N) + z)$i)) =
      vsum (1..dimindex (:N))
      (\i. (x :real^2^N)$i * cnj ((y :real^2^N)$i)) +
      vsum (1..dimindex (:N)) (\i. (x :real^2^N)$i * cnj (z$i)) [sufficient] by REWRITE_TAC
    [MATCH_MP (GSYM VSUM_ADD)
       (SPEC `dimindex (:N)`
          (GEN_ALL
             (CONJUNCT1 (SPEC_ALL (REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_1)))))], sufficient2;
qed by REWRITE_TAC [cdot], sufficient;
|miz}));;

let CDOT_LSUB = Miz3_inline.prove
  (`!x:complex^N y z. (x - y) cdot z = (x cdot z) - (y cdot z)`,
  ("@binding:Multivariate/cvectors.ml:1294:4:CDOT_LSUB:0", {miz|!(x:real^2^N) y z. ((x - y) cdot z = x cdot z - y cdot z)
proof
  forall (x :real^2^N) y (z :real^2^N).
      vsum (1..dimindex (:N))
      (\i. ((x :real^2^N) - y)$i * cnj ((z :real^2^N)$i)) =
      vsum (1..dimindex (:N))
      (\x'.
           (x :real^2^N)$x' * cnj ((z :real^2^N)$x') -
           y$x' * cnj ((z :real^2^N)$x')) [sufficient2]
  proof
    let x y z be real^2^N;
    now [sufficient4]
      let x' be num;
      thus x' IN 1..dimindex (:N)
      ==> (\i. (x - y)$i * cnj (z$i)) x' =
          (\x'. x$x' * cnj (z$x') - y$x' * cnj (z$x')) x'
      proof
        assume x' IN 1..dimindex (:N) [hyp];
        (x - y)$x' * cnj (z$x') = x$x' * cnj (z$x') - y$x' * cnj (z$x') [sufficient5] by REWRITE_TAC [SPECL
          [`(x:real^2^N)$(x':num)`;
          `(y:real^2^N)$(x':num)`;
          `cnj ((z:real^2^N)$(x':num))`] (GSYM COMPLEX_SUB_RDISTRIB); CVECTOR_SUB_COMPONENT];
      qed by REWRITE_TAC [FUN_EQ_THM], sufficient5;
    end;
    forall x'.
        x' IN 1..dimindex (:N)
        ==> (\i. (x - y)$i * cnj (z$i)) x' =
            (\x'. x$x' * cnj (z$x') - y$x' * cnj (z$x')) x' [sufficient3] by GEN_TAC, sufficient4;
  qed by MATCH_MP_TAC VSUM_EQ, sufficient3;
  forall (x :real^2^N) y (z :real^2^N).
      vsum (1..dimindex (:N))
      (\i. ((x :real^2^N) - y)$i * cnj ((z :real^2^N)$i)) =
      vsum (1..dimindex (:N))
      (\i. (x :real^2^N)$i * cnj ((z :real^2^N)$i)) -
      vsum (1..dimindex (:N)) (\i. y$i * cnj ((z :real^2^N)$i)) [sufficient] by REWRITE_TAC
    [MATCH_MP (GSYM VSUM_SUB)
       (SPEC `dimindex (:N)`
          (GEN_ALL
             (CONJUNCT1 (SPEC_ALL (REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_1)))))], sufficient2;
qed by REWRITE_TAC [cdot], sufficient;
|miz}));;

let CDOT_RSUB = Miz3_inline.prove
  (`!x:complex^N y z. x cdot (y - z) = (x cdot y) - (x cdot z)`,
  ("@binding:Multivariate/cvectors.ml:1305:4:CDOT_RSUB:0", {miz|!(x:real^2^N) y z. (x cdot (y - z) = x cdot y - x cdot z)
proof
  forall (x :real^2^N) (y :real^2^N) z.
      vsum (1..dimindex (:N))
      (\i. (x :real^2^N)$i * cnj (((y :real^2^N) - z)$i)) =
      vsum (1..dimindex (:N))
      (\x'.
           (x :real^2^N)$x' * cnj ((y :real^2^N)$x') -
           (x :real^2^N)$x' * cnj (z$x')) [sufficient2]
  proof
    let x y z be real^2^N;
    now [sufficient4]
      let x' be num;
      thus x' IN 1..dimindex (:N)
      ==> (\i. x$i * cnj ((y - z)$i)) x' =
          (\x'. x$x' * cnj (y$x') - x$x' * cnj (z$x')) x'
      proof
        assume x' IN 1..dimindex (:N) [hyp];
        x$x' * cnj ((y - z)$x') = x$x' * cnj (y$x') - x$x' * cnj (z$x') [sufficient5] by REWRITE_TAC [SPECL
          [`(x:real^2^N)$(x':num)`;
          `cnj((y:real^2^N)$(x':num))`;
          `cnj ((z:real^2^N)$(x':num))`] (GSYM COMPLEX_SUB_LDISTRIB); CNJ_SUB; CVECTOR_SUB_COMPONENT];
      qed by REWRITE_TAC [FUN_EQ_THM], sufficient5;
    end;
    forall x'.
        x' IN 1..dimindex (:N)
        ==> (\i. x$i * cnj ((y - z)$i)) x' =
            (\x'. x$x' * cnj (y$x') - x$x' * cnj (z$x')) x' [sufficient3] by GEN_TAC, sufficient4;
  qed by MATCH_MP_TAC VSUM_EQ, sufficient3;
  forall (x :real^2^N) (y :real^2^N) z.
      vsum (1..dimindex (:N))
      (\i. (x :real^2^N)$i * cnj (((y :real^2^N) - z)$i)) =
      vsum (1..dimindex (:N))
      (\i. (x :real^2^N)$i * cnj ((y :real^2^N)$i)) -
      vsum (1..dimindex (:N)) (\i. (x :real^2^N)$i * cnj (z$i)) [sufficient] by REWRITE_TAC
    [MATCH_MP (GSYM VSUM_SUB)
       (SPEC `dimindex (:N)`
          (GEN_ALL
             (CONJUNCT1 (SPEC_ALL (REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_1)))))], sufficient2;
qed by REWRITE_TAC [cdot], sufficient;
|miz}));;

let CDOT_LMUL = Miz3_inline.prove
  (`!c:complex x:complex^N y. (c % x) cdot y = c * (x cdot y)`,
  ("@binding:Multivariate/cvectors.ml:1316:4:CDOT_LMUL:0", {miz|!c (x:real^2^N) y. (c % x cdot y = c * (x cdot y))
proof
  forall c (x :real^2^N) (y :real^2^N).
      vsum (1..dimindex (:N))
      (\i. (c % (x :real^2^N))$i * cnj ((y :real^2^N)$i)) =
      c *
      vsum (1..dimindex (:N))
      (\i. (x :real^2^N)$i * cnj ((y :real^2^N)$i)) [sufficient] by REWRITE_TAC [MATCH_MP (GSYM VSUM_COMPLEX_LMUL)
    (SPEC `dimindex (:N)`
       (GEN_ALL
          (CONJUNCT1 (SPEC_ALL (REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_1))))); CVECTOR_MUL_COMPONENT; GSYM COMPLEX_MUL_ASSOC];
qed by REWRITE_TAC [cdot], sufficient;
|miz}));;

let CDOT_RMUL = Miz3_inline.prove
  (`!c:complex x:complex^N x y. x cdot (c % y) = cnj c * (x cdot y)`,
  ("@binding:Multivariate/cvectors.ml:1324:4:CDOT_RMUL:0", {miz|!c (x:real^2^N) (x:real^2^?926545) y. (x cdot c % y = cnj c * (x cdot y))
proof
  forall c (x :real^2^?926545) (y :real^2^?926545).
      vsum (1..dimindex (:?926545))
      (\i. (x :real^2^?926545)$i * cnj ((c % (y :real^2^?926545))$i)) =
      cnj c *
      vsum (1..dimindex (:?926545))
      (\i. (x :real^2^?926545)$i * cnj ((y :real^2^?926545)$i)) [sufficient] by REWRITE_TAC [MATCH_MP (GSYM VSUM_COMPLEX_LMUL)
    (SPEC `dimindex (:N)`
       (GEN_ALL
          (CONJUNCT1 (SPEC_ALL (REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_1))))); CVECTOR_MUL_COMPONENT; CNJ_MUL; COMPLEX_MUL_AC];
qed by REWRITE_TAC [cdot], sufficient;
|miz}));;

let CDOT_LNEG = Miz3_inline.prove
  (`!x:complex^N y. (--x) cdot y = --(x cdot y)`,
  ("@binding:Multivariate/cvectors.ml:1332:4:CDOT_LNEG:0", {miz|!(x:real^2^N) y. (--x cdot y = --(x cdot y))
proof
  forall (x :real^2^N) (y :real^2^N).
      vsum (1..dimindex (:N))
      (\i. --((x :real^2^N)$i) * cnj ((y :real^2^N)$i)) =
      vsum (1..dimindex (:N))
      (\x'. --Cx (&1) * (x :real^2^N)$x' * cnj ((y :real^2^N)$x')) [sufficient4] by (ONCE_REWRITE_TAC [GSYM COMPLEX_NEG_MINUS1] THEN REWRITE_TAC [COMPLEX_NEG_LMUL]);
  forall (x :real^2^N) (y :real^2^N).
      vsum (1..dimindex (:N))
      (\i. --(x :real^2^N)$i * cnj ((y :real^2^N)$i)) =
      vsum (1..dimindex (:N))
      (\x'. --Cx (&1) * (x :real^2^N)$x' * cnj ((y :real^2^N)$x')) [sufficient3] by REWRITE_TAC [CVECTOR_NEG_COMPONENT], sufficient4;
  forall (x :real^2^N) (y :real^2^N).
      vsum (1..dimindex (:N))
      (\i. --(x :real^2^N)$i * cnj ((y :real^2^N)$i)) =
      --Cx (&1) *
      vsum (1..dimindex (:N))
      (\i. (x :real^2^N)$i * cnj ((y :real^2^N)$i)) [sufficient2] by REWRITE_TAC
    [MATCH_MP (GSYM VSUM_COMPLEX_LMUL)
       (SPEC `dimindex (:N)`
          (GEN_ALL
             (CONJUNCT1 (SPEC_ALL (REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_1)))))], sufficient3;
  forall (x :real^2^N) (y :real^2^N).
      vsum (1..dimindex (:N))
      (\i. --(x :real^2^N)$i * cnj ((y :real^2^N)$i)) =
      --vsum (1..dimindex (:N))
        (\i. (x :real^2^N)$i * cnj ((y :real^2^N)$i)) [sufficient] by ONCE_REWRITE_TAC [COMPLEX_NEG_MINUS1], sufficient2;
qed by REWRITE_TAC [cdot], sufficient;
|miz}));;

let CDOT_RNEG = Miz3_inline.prove
  (`!x:complex^N y. x cdot (--y) = --(x cdot y)`,
  ("@binding:Multivariate/cvectors.ml:1341:4:CDOT_RNEG:0", {miz|!(x:real^2^N) y. (x cdot --y = --(x cdot y))
proof
  forall (x :real^2^N) (y :real^2^N).
      vsum (1..dimindex (:N))
      (\i. (x :real^2^N)$i * cnj (--(y :real^2^N)$i)) =
      vsum (1..dimindex (:N))
      (\x'. --Cx (&1) * (x :real^2^N)$x' * cnj ((y :real^2^N)$x')) [sufficient3] by (ONCE_REWRITE_TAC [GSYM COMPLEX_NEG_MINUS1] THEN REWRITE_TAC [CVECTOR_NEG_COMPONENT; CNJ_NEG; COMPLEX_NEG_RMUL]);
  forall (x :real^2^N) (y :real^2^N).
      vsum (1..dimindex (:N))
      (\i. (x :real^2^N)$i * cnj (--(y :real^2^N)$i)) =
      --Cx (&1) *
      vsum (1..dimindex (:N))
      (\i. (x :real^2^N)$i * cnj ((y :real^2^N)$i)) [sufficient2] by REWRITE_TAC
    [MATCH_MP (GSYM VSUM_COMPLEX_LMUL)
       (SPEC `dimindex (:N)`
          (GEN_ALL
             (CONJUNCT1 (SPEC_ALL (REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_1)))))], sufficient3;
  forall (x :real^2^N) (y :real^2^N).
      vsum (1..dimindex (:N))
      (\i. (x :real^2^N)$i * cnj (--(y :real^2^N)$i)) =
      --vsum (1..dimindex (:N))
        (\i. (x :real^2^N)$i * cnj ((y :real^2^N)$i)) [sufficient] by ONCE_REWRITE_TAC [COMPLEX_NEG_MINUS1], sufficient2;
qed by REWRITE_TAC [cdot], sufficient;
|miz}));;

let CDOT_LZERO = Miz3_inline.prove
  (`!x:complex^N. cvector_zero cdot x = Cx (&0)`,
  ("@binding:Multivariate/cvectors.ml:1350:4:CDOT_LZERO:0", {miz|!(x:real^2^N). (cvector_zero cdot x = Cx (&0))
proof
  forall (x :real^2^N).
      vsum (1..dimindex (:N))
      (\i. (cvector_zero :real^2^N)$i * cnj ((x :real^2^N)$i)) =
      Cx (&0) [sufficient] by (REWRITE_TAC [CVECTOR_ZERO_COMPONENT] THEN REWRITE_TAC [COMPLEX_MUL_LZERO; GSYM COMPLEX_VEC_0; VSUM_0]);
qed by REWRITE_TAC [cdot], sufficient;
|miz}));;

let CNJ_ZERO = Miz3_inline.prove(
  `cnj (Cx(&0)) = Cx(&0)`,
  ("@binding:Multivariate/cvectors.ml:1355:4:CNJ_ZERO:0", {miz|cnj (Cx (&0)) = Cx (&0) by REWRITE_TAC [cnj; RE_CX; IM_CX; CX_DEF; REAL_NEG_0];
|miz}));;

let CDOT_RZERO = Miz3_inline.prove(
  `!x:complex^N. x cdot cvector_zero = Cx (&0)`,
  ("@binding:Multivariate/cvectors.ml:1359:4:CDOT_RZERO:0", {miz|!(x:real^2^N). (x cdot cvector_zero = Cx (&0))
proof
  forall (x :real^2^N).
      vsum (1..dimindex (:N)) (\i. (x :real^2^N)$i * cnj (Cx (&0))) =
      Cx (&0) [sufficient2] by (REWRITE_TAC [CNJ_ZERO] THEN REWRITE_TAC [COMPLEX_MUL_RZERO; GSYM COMPLEX_VEC_0; VSUM_0]);
  forall (x :real^2^N).
      vsum (1..dimindex (:N))
      (\i. (x :real^2^N)$i * cnj ((cvector_zero :real^2^N)$i)) =
      Cx (&0) [sufficient] by REWRITE_TAC [CVECTOR_ZERO_COMPONENT], sufficient2;
qed by REWRITE_TAC [cdot], sufficient;
|miz}));;

(* Cauchy Schwarz inequality: proved later on
 * let CDOT_CAUCHY_SCHWARZ = prove (`!x y:complex^N. norm (x cdot y) pow 2 <= cnorm2 x * cnorm2 y`,
 * let CDOT_CAUCHY_SCHWARZ_EQUAL = prove(`!x y:complex^N. norm (x cdot y) pow 2 = cnorm2 x * cnorm2 y <=> collinear_cvectors x y`,
*)

let CDOT3 = Miz3_inline.prove
  (`!x y:complex^3.
    x cdot y = (x$1 * cnj (y$1) + x$2 * cnj (y$2) + x$3 * cnj (y$3))`,
  ("@binding:Multivariate/cvectors.ml:1370:4:CDOT3:0", {miz|!(x:real^2^3) y. (x cdot y = x$1 * cnj (y$1) + x$2 * cnj (y$2) + x$3 * cnj (y$3))
proof
  (((!) :(real^2^3->bool)->bool)
   (\(x :real^2^3).
    (((!) :(real^2^3->bool)->bool)
     (\(y :real^2^3).
      ((((=) :real^2->real^2->bool)
        (((vsum :(num->bool)->(num->real^2)->real^2)
          ((((..) :num->num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((dimindex :(3->bool)->num) (UNIV :3->bool))))
         (\(i :num).
          (((complex_mul :real^2->real^2->real^2)
            (((($) :real^2^3->num->real^2) (x :real^2^3)) (i :num)))
           ((cnj :real^2->real^2)
            (((($) :real^2^3->num->real^2) (y :real^2^3)) (i :num)))))))
       (((vector_add :real^2->real^2->real^2)
         (((complex_mul :real^2->real^2->real^2)
           (((($) :real^2^3->num->real^2) (x :real^2^3))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((cnj :real^2->real^2)
           (((($) :real^2^3->num->real^2) (y :real^2^3))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
        (((vector_add :real^2->real^2->real^2)
          (((complex_mul :real^2->real^2->real^2)
            (((($) :real^2^3->num->real^2) (x :real^2^3))
             ((NUMERAL :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((cnj :real^2->real^2)
            (((($) :real^2^3->num->real^2) (y :real^2^3))
             ((NUMERAL :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
         (((complex_mul :real^2->real^2->real^2)
           (((($) :real^2^3->num->real^2) (x :real^2^3))
            ((NUMERAL :num->num)
             ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((cnj :real^2->real^2)
           (((($) :real^2^3->num->real^2) (y :real^2^3))
            ((NUMERAL :num->num)
             ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))) [sufficient] by (SIMP_TAC [DIMINDEX_3] THEN REWRITE_TAC [VSUM_3]);
qed by REWRITE_TAC [cdot], sufficient;
|miz}));;

let ADD_CDOT_SYM = Miz3_inline.prove(
  `!x y:complex^N. x cdot y + y cdot x = Cx(&2 * Re(x cdot y))`,
  ("@binding:Multivariate/cvectors.ml:1375:4:ADD_CDOT_SYM:0", {miz|!(x:real^2^N) y. (x cdot y + y cdot x = Cx (&2 * Re (x cdot y))) by MESON_TAC [CDOT_SYM; COMPLEX_ADD_CNJ];
|miz}));;


(* ========================================================================= *)
(* RELATION WITH REAL DOT AND CROSS PRODUCTS                                 *)
(* ========================================================================= *)

let CCROSS_LREAL = Miz3_inline.prove
  (`!r c.
    (vector_to_cvector r) ccross c =
      vector_to_cvector (r cross (cvector_re c))
      + ii % (vector_to_cvector (r cross (cvector_im c)))`,
  ("@binding:Multivariate/cvectors.ml:1384:4:CCROSS_LREAL:0", {miz|forall r c.
    vector_to_cvector r ccross c =
    vector_to_cvector (r cross cvector_re c) +
    ii % vector_to_cvector (r cross cvector_im c)
proof
  now [branch]
    let c be real^2^3;
    let r be real^3;
    thus complex
    (r$2 * Re (c$3) - &0 * Im (c$3) + --(r$3 * Re (c$2) - &0 * Im (c$2)),
     (r$2 * Im (c$3) + &0 * Re (c$3)) + --(r$3 * Im (c$2) + &0 * Re (c$2))) =
    complex
    (r$2 * Re (c$3) - Re (c$2) * r$3 +
     &0 * (r$2 * Im (c$3) - Im (c$2) * r$3) - &1 * &0,
     &0 + &0 * &0 + &1 * (r$2 * Im (c$3) - Im (c$2) * r$3))
    proof
      r$2 * Re (c$3) - &0 * Im (c$3) + --(r$3 * Re (c$2) - &0 * Im (c$2)),
      (r$2 * Im (c$3) + &0 * Re (c$3)) + --(r$3 * Im (c$2) + &0 * Re (c$2)) =
      r$2 * Re (c$3) - Re (c$2) * r$3 +
      &0 * (r$2 * Im (c$3) - Im (c$2) * r$3) - &1 * &0,
      &0 + &0 * &0 + &1 * (r$2 * Im (c$3) - Im (c$2) * r$3) [sufficient2] by (REWRITE_TAC [PAIR_EQ] THEN ARITH_TAC);
    qed by AP_TERM_TAC, sufficient2;
  end;
  now [branch2]
    let c be real^2^3;
    let r be real^3;
    thus complex
    (r$3 * Re (c$1) - &0 * Im (c$1) + --(r$1 * Re (c$3) - &0 * Im (c$3)),
     (r$3 * Im (c$1) + &0 * Re (c$1)) + --(r$1 * Im (c$3) + &0 * Re (c$3))) =
    complex
    (r$3 * Re (c$1) - Re (c$3) * r$1 +
     &0 * (r$3 * Im (c$1) - Im (c$3) * r$1) - &1 * &0,
     &0 + &0 * &0 + &1 * (r$3 * Im (c$1) - Im (c$3) * r$1))
    proof
      r$3 * Re (c$1) - &0 * Im (c$1) + --(r$1 * Re (c$3) - &0 * Im (c$3)),
      (r$3 * Im (c$1) + &0 * Re (c$1)) + --(r$1 * Im (c$3) + &0 * Re (c$3)) =
      r$3 * Re (c$1) - Re (c$3) * r$1 +
      &0 * (r$3 * Im (c$1) - Im (c$3) * r$1) - &1 * &0,
      &0 + &0 * &0 + &1 * (r$3 * Im (c$1) - Im (c$3) * r$1) [sufficient3] by (REWRITE_TAC [PAIR_EQ] THEN ARITH_TAC);
    qed by AP_TERM_TAC, sufficient3;
  end;
  now [branch3]
    let c be real^2^3;
    let r be real^3;
    thus complex
    (r$1 * Re (c$2) - &0 * Im (c$2) + --(r$2 * Re (c$1) - &0 * Im (c$1)),
     (r$1 * Im (c$2) + &0 * Re (c$2)) + --(r$2 * Im (c$1) + &0 * Re (c$1))) =
    complex
    (r$1 * Re (c$2) - Re (c$1) * r$2 +
     &0 * (r$1 * Im (c$2) - Im (c$1) * r$2) - &1 * &0,
     &0 + &0 * &0 + &1 * (r$1 * Im (c$2) - Im (c$1) * r$2))
    proof
      r$1 * Re (c$2) - &0 * Im (c$2) + --(r$2 * Re (c$1) - &0 * Im (c$1)),
      (r$1 * Im (c$2) + &0 * Re (c$2)) + --(r$2 * Im (c$1) + &0 * Re (c$1)) =
      r$1 * Re (c$2) - Re (c$1) * r$2 +
      &0 * (r$1 * Im (c$2) - Im (c$1) * r$2) - &1 * &0,
      &0 + &0 * &0 + &1 * (r$1 * Im (c$2) - Im (c$1) * r$2) [sufficient4] by (REWRITE_TAC [PAIR_EQ] THEN ARITH_TAC);
    qed by AP_TERM_TAC, sufficient4;
  end;
  (((!) :(real^3->bool)->bool)
   (\(r :real^3).
    (((!) :(real^2^3->bool)->bool)
     (\(c :real^2^3).
      ((((/\) :bool->bool->bool)
        ((((=) :real^2->real^2->bool)
          ((complex :real#real->real^2)
           ((((,) :real->real->real#real)
             (((real_add :real->real->real)
               (((real_sub :real->real->real)
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real) (r :real^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((Re :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                (((real_mul :real->real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num))))
                 ((Im :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
              ((real_neg :real->real)
               (((real_sub :real->real->real)
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real) (r :real^3))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((Re :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                (((real_mul :real->real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num))))
                 ((Im :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
            (((real_add :real->real->real)
              (((real_add :real->real->real)
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real) (r :real^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((Im :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
               (((real_mul :real->real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num))))
                ((Re :real^2->real)
                 (((($) :real^2^3->num->real^2) (c :real^2^3))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
             ((real_neg :real->real)
              (((real_add :real->real->real)
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real) (r :real^3))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((Im :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
               (((real_mul :real->real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num))))
                ((Re :real^2->real)
                 (((($) :real^2^3->num->real^2) (c :real^2^3))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))
         ((complex :real#real->real^2)
          ((((,) :real->real->real#real)
            (((real_add :real->real->real)
              (((real_sub :real->real->real)
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real) (r :real^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((Re :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
               (((real_mul :real->real->real)
                 ((Re :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                (((($) :real^3->num->real) (r :real^3))
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
             (((real_sub :real->real->real)
               (((real_mul :real->real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num))))
                (((real_sub :real->real->real)
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real) (r :real^3))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((Im :real^2->real)
                    (((($) :real^2^3->num->real^2) (c :real^2^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                 (((real_mul :real->real->real)
                   ((Im :real^2->real)
                    (((($) :real^2^3->num->real^2) (c :real^2^3))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  (((($) :real^3->num->real) (r :real^3))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
              (((real_mul :real->real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))
           (((real_add :real->real->real)
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
            (((real_add :real->real->real)
              (((real_mul :real->real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) (_0 :num))))
               ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
             (((real_mul :real->real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (((real_sub :real->real->real)
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real) (r :real^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((Im :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
               (((real_mul :real->real->real)
                 ((Im :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                (((($) :real^3->num->real) (r :real^3))
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))))
       ((((/\) :bool->bool->bool)
         ((((=) :real^2->real^2->bool)
           ((complex :real#real->real^2)
            ((((,) :real->real->real#real)
              (((real_add :real->real->real)
                (((real_sub :real->real->real)
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real) (r :real^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((Re :real^2->real)
                    (((($) :real^2^3->num->real^2) (c :real^2^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((real_mul :real->real->real)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) (_0 :num))))
                  ((Im :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
               ((real_neg :real->real)
                (((real_sub :real->real->real)
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real) (r :real^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   ((Re :real^2->real)
                    (((($) :real^2^3->num->real^2) (c :real^2^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                 (((real_mul :real->real->real)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) (_0 :num))))
                  ((Im :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
             (((real_add :real->real->real)
               (((real_add :real->real->real)
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real) (r :real^3))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((Im :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                (((real_mul :real->real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num))))
                 ((Re :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
              ((real_neg :real->real)
               (((real_add :real->real->real)
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real) (r :real^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  ((Im :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                (((real_mul :real->real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num))))
                 ((Re :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))
          ((complex :real#real->real^2)
           ((((,) :real->real->real#real)
             (((real_add :real->real->real)
               (((real_sub :real->real->real)
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real) (r :real^3))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((Re :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                (((real_mul :real->real->real)
                  ((Re :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((($) :real^3->num->real) (r :real^3))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
              (((real_sub :real->real->real)
                (((real_mul :real->real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num))))
                 (((real_sub :real->real->real)
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real) (r :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((Im :real^2->real)
                     (((($) :real^2^3->num->real^2) (c :real^2^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  (((real_mul :real->real->real)
                    ((Im :real^2->real)
                     (((($) :real^2^3->num->real^2) (c :real^2^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   (((($) :real^3->num->real) (r :real^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
               (((real_mul :real->real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) (_0 :num)))))))
            (((real_add :real->real->real)
              ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
             (((real_add :real->real->real)
               (((real_mul :real->real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num))))
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) (_0 :num)))))
              (((real_mul :real->real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((real_sub :real->real->real)
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real) (r :real^3))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((Im :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                (((real_mul :real->real->real)
                  ((Im :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((($) :real^3->num->real) (r :real^3))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))
        ((((=) :real^2->real^2->bool)
          ((complex :real#real->real^2)
           ((((,) :real->real->real#real)
             (((real_add :real->real->real)
               (((real_sub :real->real->real)
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real) (r :real^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  ((Re :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                (((real_mul :real->real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num))))
                 ((Im :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
              ((real_neg :real->real)
               (((real_sub :real->real->real)
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real) (r :real^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((Re :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                (((real_mul :real->real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num))))
                 ((Im :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
            (((real_add :real->real->real)
              (((real_add :real->real->real)
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real) (r :real^3))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 ((Im :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
               (((real_mul :real->real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num))))
                ((Re :real^2->real)
                 (((($) :real^2^3->num->real^2) (c :real^2^3))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
             ((real_neg :real->real)
              (((real_add :real->real->real)
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real) (r :real^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((Im :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (((real_mul :real->real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num))))
                ((Re :real^2->real)
                 (((($) :real^2^3->num->real^2) (c :real^2^3))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
         ((complex :real#real->real^2)
          ((((,) :real->real->real#real)
            (((real_add :real->real->real)
              (((real_sub :real->real->real)
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real) (r :real^3))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 ((Re :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
               (((real_mul :real->real->real)
                 ((Re :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((($) :real^3->num->real) (r :real^3))
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
             (((real_sub :real->real->real)
               (((real_mul :real->real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num))))
                (((real_sub :real->real->real)
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real) (r :real^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   ((Im :real^2->real)
                    (((($) :real^2^3->num->real^2) (c :real^2^3))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                 (((real_mul :real->real->real)
                   ((Im :real^2->real)
                    (((($) :real^2^3->num->real^2) (c :real^2^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((($) :real^3->num->real) (r :real^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
              (((real_mul :real->real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))
           (((real_add :real->real->real)
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
            (((real_add :real->real->real)
              (((real_mul :real->real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) (_0 :num))))
               ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
             (((real_mul :real->real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (((real_sub :real->real->real)
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real) (r :real^3))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 ((Im :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
               (((real_mul :real->real->real)
                 ((Im :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((($) :real^3->num->real) (r :real^3))
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))))))))) [sufficient] by REPEAT STRIP_TAC, branch, branch2, branch3;
qed by REWRITE_TAC
  [CART_EQ3;
  CVECTOR_ADD_COMPONENT;
  CVECTOR_MUL_COMPONENT;
  VECTOR_TO_CVECTOR_COMPONENT;
  CCROSS_COMPONENT;
  CROSS_COMPONENTS;
  CVECTOR_RE_COMPONENT;
  CVECTOR_IM_COMPONENT;
  complex_mul;
  RE_CX;
  IM_CX;
  CX_DEF;
  complex_sub;
  complex_neg;
  complex_add;
  RE;
  IM;
  RE_II;
  IM_II], sufficient;
|miz}));;

let CCROSS_RREAL = Miz3_inline.prove
  (`!r c.
    c ccross (vector_to_cvector r) =
      vector_to_cvector ((cvector_re c) cross r)
      + ii % (vector_to_cvector ((cvector_im c) cross r))`,
  ("@binding:Multivariate/cvectors.ml:1396:4:CCROSS_RREAL:0", {miz|forall r c.
    c ccross vector_to_cvector r =
    vector_to_cvector (cvector_re c cross r) +
    ii % vector_to_cvector (cvector_im c cross r)
proof
  now [branch]
    let r be real^3;
    let c be real^2^3;
    thus complex
    (Re (c$2) * r$3 - Im (c$2) * &0 + --(Re (c$3) * r$2 - Im (c$3) * &0),
     (Re (c$2) * &0 + Im (c$2) * r$3) + --(Re (c$3) * &0 + Im (c$3) * r$2)) =
    complex
    (Re (c$2) * r$3 - r$2 * Re (c$3) +
     &0 * (Im (c$2) * r$3 - r$2 * Im (c$3)) - &1 * &0,
     &0 + &0 * &0 + &1 * (Im (c$2) * r$3 - r$2 * Im (c$3)))
    proof
      Re (c$2) * r$3 - Im (c$2) * &0 + --(Re (c$3) * r$2 - Im (c$3) * &0),
      (Re (c$2) * &0 + Im (c$2) * r$3) + --(Re (c$3) * &0 + Im (c$3) * r$2) =
      Re (c$2) * r$3 - r$2 * Re (c$3) +
      &0 * (Im (c$2) * r$3 - r$2 * Im (c$3)) - &1 * &0,
      &0 + &0 * &0 + &1 * (Im (c$2) * r$3 - r$2 * Im (c$3)) [sufficient2] by (REWRITE_TAC [PAIR_EQ] THEN ARITH_TAC);
    qed by AP_TERM_TAC, sufficient2;
  end;
  now [branch2]
    let r be real^3;
    let c be real^2^3;
    thus complex
    (Re (c$3) * r$1 - Im (c$3) * &0 + --(Re (c$1) * r$3 - Im (c$1) * &0),
     (Re (c$3) * &0 + Im (c$3) * r$1) + --(Re (c$1) * &0 + Im (c$1) * r$3)) =
    complex
    (Re (c$3) * r$1 - r$3 * Re (c$1) +
     &0 * (Im (c$3) * r$1 - r$3 * Im (c$1)) - &1 * &0,
     &0 + &0 * &0 + &1 * (Im (c$3) * r$1 - r$3 * Im (c$1)))
    proof
      Re (c$3) * r$1 - Im (c$3) * &0 + --(Re (c$1) * r$3 - Im (c$1) * &0),
      (Re (c$3) * &0 + Im (c$3) * r$1) + --(Re (c$1) * &0 + Im (c$1) * r$3) =
      Re (c$3) * r$1 - r$3 * Re (c$1) +
      &0 * (Im (c$3) * r$1 - r$3 * Im (c$1)) - &1 * &0,
      &0 + &0 * &0 + &1 * (Im (c$3) * r$1 - r$3 * Im (c$1)) [sufficient3] by (REWRITE_TAC [PAIR_EQ] THEN ARITH_TAC);
    qed by AP_TERM_TAC, sufficient3;
  end;
  now [branch3]
    let r be real^3;
    let c be real^2^3;
    thus complex
    (Re (c$1) * r$2 - Im (c$1) * &0 + --(Re (c$2) * r$1 - Im (c$2) * &0),
     (Re (c$1) * &0 + Im (c$1) * r$2) + --(Re (c$2) * &0 + Im (c$2) * r$1)) =
    complex
    (Re (c$1) * r$2 - r$1 * Re (c$2) +
     &0 * (Im (c$1) * r$2 - r$1 * Im (c$2)) - &1 * &0,
     &0 + &0 * &0 + &1 * (Im (c$1) * r$2 - r$1 * Im (c$2)))
    proof
      Re (c$1) * r$2 - Im (c$1) * &0 + --(Re (c$2) * r$1 - Im (c$2) * &0),
      (Re (c$1) * &0 + Im (c$1) * r$2) + --(Re (c$2) * &0 + Im (c$2) * r$1) =
      Re (c$1) * r$2 - r$1 * Re (c$2) +
      &0 * (Im (c$1) * r$2 - r$1 * Im (c$2)) - &1 * &0,
      &0 + &0 * &0 + &1 * (Im (c$1) * r$2 - r$1 * Im (c$2)) [sufficient4] by (REWRITE_TAC [PAIR_EQ] THEN ARITH_TAC);
    qed by AP_TERM_TAC, sufficient4;
  end;
  (((!) :(real^3->bool)->bool)
   (\(r :real^3).
    (((!) :(real^2^3->bool)->bool)
     (\(c :real^2^3).
      ((((/\) :bool->bool->bool)
        ((((=) :real^2->real^2->bool)
          ((complex :real#real->real^2)
           ((((,) :real->real->real#real)
             (((real_add :real->real->real)
               (((real_sub :real->real->real)
                 (((real_mul :real->real->real)
                   ((Re :real^2->real)
                    (((($) :real^2^3->num->real^2) (c :real^2^3))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  (((($) :real^3->num->real) (r :real^3))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                (((real_mul :real->real->real)
                  ((Im :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num))))))
              ((real_neg :real->real)
               (((real_sub :real->real->real)
                 (((real_mul :real->real->real)
                   ((Re :real^2->real)
                    (((($) :real^2^3->num->real^2) (c :real^2^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  (((($) :real^3->num->real) (r :real^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                (((real_mul :real->real->real)
                  ((Im :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num))))))))
            (((real_add :real->real->real)
              (((real_add :real->real->real)
                (((real_mul :real->real->real)
                  ((Re :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num)))))
               (((real_mul :real->real->real)
                 ((Im :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                (((($) :real^3->num->real) (r :real^3))
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
             ((real_neg :real->real)
              (((real_add :real->real->real)
                (((real_mul :real->real->real)
                  ((Re :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num)))))
               (((real_mul :real->real->real)
                 ((Im :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                (((($) :real^3->num->real) (r :real^3))
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
         ((complex :real#real->real^2)
          ((((,) :real->real->real#real)
            (((real_add :real->real->real)
              (((real_sub :real->real->real)
                (((real_mul :real->real->real)
                  ((Re :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((($) :real^3->num->real) (r :real^3))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real) (r :real^3))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((Re :real^2->real)
                 (((($) :real^2^3->num->real^2) (c :real^2^3))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
             (((real_sub :real->real->real)
               (((real_mul :real->real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num))))
                (((real_sub :real->real->real)
                  (((real_mul :real->real->real)
                    ((Im :real^2->real)
                     (((($) :real^2^3->num->real^2) (c :real^2^3))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   (((($) :real^3->num->real) (r :real^3))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real) (r :real^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((Im :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
              (((real_mul :real->real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))
           (((real_add :real->real->real)
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
            (((real_add :real->real->real)
              (((real_mul :real->real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) (_0 :num))))
               ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
             (((real_mul :real->real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (((real_sub :real->real->real)
                (((real_mul :real->real->real)
                  ((Im :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((($) :real^3->num->real) (r :real^3))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real) (r :real^3))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((Im :real^2->real)
                 (((($) :real^2^3->num->real^2) (c :real^2^3))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))))
       ((((/\) :bool->bool->bool)
         ((((=) :real^2->real^2->bool)
           ((complex :real#real->real^2)
            ((((,) :real->real->real#real)
              (((real_add :real->real->real)
                (((real_sub :real->real->real)
                  (((real_mul :real->real->real)
                    ((Re :real^2->real)
                     (((($) :real^2^3->num->real^2) (c :real^2^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   (((($) :real^3->num->real) (r :real^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((real_mul :real->real->real)
                   ((Im :real^2->real)
                    (((($) :real^2^3->num->real^2) (c :real^2^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num))))))
               ((real_neg :real->real)
                (((real_sub :real->real->real)
                  (((real_mul :real->real->real)
                    ((Re :real^2->real)
                     (((($) :real^2^3->num->real^2) (c :real^2^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((($) :real^3->num->real) (r :real^3))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((real_mul :real->real->real)
                   ((Im :real^2->real)
                    (((($) :real^2^3->num->real^2) (c :real^2^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num))))))))
             (((real_add :real->real->real)
               (((real_add :real->real->real)
                 (((real_mul :real->real->real)
                   ((Re :real^2->real)
                    (((($) :real^2^3->num->real^2) (c :real^2^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num)))))
                (((real_mul :real->real->real)
                  ((Im :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((($) :real^3->num->real) (r :real^3))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
              ((real_neg :real->real)
               (((real_add :real->real->real)
                 (((real_mul :real->real->real)
                   ((Re :real^2->real)
                    (((($) :real^2^3->num->real^2) (c :real^2^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num)))))
                (((real_mul :real->real->real)
                  ((Im :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((($) :real^3->num->real) (r :real^3))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
          ((complex :real#real->real^2)
           ((((,) :real->real->real#real)
             (((real_add :real->real->real)
               (((real_sub :real->real->real)
                 (((real_mul :real->real->real)
                   ((Re :real^2->real)
                    (((($) :real^2^3->num->real^2) (c :real^2^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  (((($) :real^3->num->real) (r :real^3))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real) (r :real^3))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((Re :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
              (((real_sub :real->real->real)
                (((real_mul :real->real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num))))
                 (((real_sub :real->real->real)
                   (((real_mul :real->real->real)
                     ((Im :real^2->real)
                      (((($) :real^2^3->num->real^2) (c :real^2^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    (((($) :real^3->num->real) (r :real^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real) (r :real^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((Im :real^2->real)
                    (((($) :real^2^3->num->real^2) (c :real^2^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
               (((real_mul :real->real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) (_0 :num)))))))
            (((real_add :real->real->real)
              ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
             (((real_add :real->real->real)
               (((real_mul :real->real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num))))
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) (_0 :num)))))
              (((real_mul :real->real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((real_sub :real->real->real)
                 (((real_mul :real->real->real)
                   ((Im :real^2->real)
                    (((($) :real^2^3->num->real^2) (c :real^2^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  (((($) :real^3->num->real) (r :real^3))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real) (r :real^3))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((Im :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))))
        ((((=) :real^2->real^2->bool)
          ((complex :real#real->real^2)
           ((((,) :real->real->real#real)
             (((real_add :real->real->real)
               (((real_sub :real->real->real)
                 (((real_mul :real->real->real)
                   ((Re :real^2->real)
                    (((($) :real^2^3->num->real^2) (c :real^2^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((($) :real^3->num->real) (r :real^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                (((real_mul :real->real->real)
                  ((Im :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num))))))
              ((real_neg :real->real)
               (((real_sub :real->real->real)
                 (((real_mul :real->real->real)
                   ((Re :real^2->real)
                    (((($) :real^2^3->num->real^2) (c :real^2^3))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  (((($) :real^3->num->real) (r :real^3))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((real_mul :real->real->real)
                  ((Im :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num))))))))
            (((real_add :real->real->real)
              (((real_add :real->real->real)
                (((real_mul :real->real->real)
                  ((Re :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num)))))
               (((real_mul :real->real->real)
                 ((Im :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((($) :real^3->num->real) (r :real^3))
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
             ((real_neg :real->real)
              (((real_add :real->real->real)
                (((real_mul :real->real->real)
                  ((Re :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num)))))
               (((real_mul :real->real->real)
                 ((Im :real^2->real)
                  (((($) :real^2^3->num->real^2) (c :real^2^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                (((($) :real^3->num->real) (r :real^3))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
         ((complex :real#real->real^2)
          ((((,) :real->real->real#real)
            (((real_add :real->real->real)
              (((real_sub :real->real->real)
                (((real_mul :real->real->real)
                  ((Re :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((($) :real^3->num->real) (r :real^3))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real) (r :real^3))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                ((Re :real^2->real)
                 (((($) :real^2^3->num->real^2) (c :real^2^3))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
             (((real_sub :real->real->real)
               (((real_mul :real->real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num))))
                (((real_sub :real->real->real)
                  (((real_mul :real->real->real)
                    ((Im :real^2->real)
                     (((($) :real^2^3->num->real^2) (c :real^2^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((($) :real^3->num->real) (r :real^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real) (r :real^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  ((Im :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
              (((real_mul :real->real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))
           (((real_add :real->real->real)
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
            (((real_add :real->real->real)
              (((real_mul :real->real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) (_0 :num))))
               ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
             (((real_mul :real->real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (((real_sub :real->real->real)
                (((real_mul :real->real->real)
                  ((Im :real^2->real)
                   (((($) :real^2^3->num->real^2) (c :real^2^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((($) :real^3->num->real) (r :real^3))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real) (r :real^3))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                ((Im :real^2->real)
                 (((($) :real^2^3->num->real^2) (c :real^2^3))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))))))))) [sufficient] by REPEAT STRIP_TAC, branch, branch2, branch3;
qed by REWRITE_TAC
  [CART_EQ3;
  CVECTOR_ADD_COMPONENT;
  CVECTOR_MUL_COMPONENT;
  VECTOR_TO_CVECTOR_COMPONENT;
  CCROSS_COMPONENT;
  CROSS_COMPONENTS;
  CVECTOR_RE_COMPONENT;
  CVECTOR_IM_COMPONENT;
  complex_mul;
  RE_CX;
  IM_CX;
  CX_DEF;
  complex_sub;
  complex_neg;
  complex_add;
  RE;
  IM;
  RE_II;
  IM_II], sufficient;
|miz}));;

let CDOT_LREAL = Miz3_inline.prove
  (`!r c.
    (vector_to_cvector r) cdot c =
      Cx (r dot (cvector_re c)) - ii * Cx (r dot (cvector_im c))`,
  ("@binding:Multivariate/cvectors.ml:1408:4:CDOT_LREAL:0", {miz|!(r:real^?926865) c. (vector_to_cvector r cdot c =
Cx (r dot cvector_re c) - ii * Cx (r dot cvector_im c))
proof
  forall (r :real^?926865) (c :real^2^?926865).
      vsum (1..dimindex (:?926865))
      (\i. Cx ((r :real^?926865)$i) * cnj ((c :real^2^?926865)$i)) =
      Cx
      (sum (1..dimindex (:?926865))
      (\i. (r :real^?926865)$i * Re ((c :real^2^?926865)$i))) -
      ii *
      Cx
      (sum (1..dimindex (:?926865))
      (\i. (r :real^?926865)$i * Im ((c :real^2^?926865)$i))) [sufficient]
  proof
    let r be real^?926865;
    let c be real^2^?926865;
    Cx (sum (1..dimindex (:?926865)) (\x. r$x * Re (c$x))) +
    Cx (sum (1..dimindex (:?926865)) (\x. r$x * --Im (c$x))) * ii =
    Cx (sum (1..dimindex (:?926865)) (\i. r$i * Re (c$i))) +
    Cx (-- &1 * sum (1..dimindex (:?926865)) (\i. r$i * Im (c$i))) * ii [sufficient9] by (REWRITE_TAC [GSYM SUM_LMUL] THEN REWRITE_TAC [GSYM REAL_NEG_MINUS1; GSYM REAL_MUL_RNEG]);
    Cx (sum (1..dimindex (:?926865)) (\x. r$x * Re (c$x))) +
    Cx (sum (1..dimindex (:?926865)) (\x. r$x * --Im (c$x))) * ii =
    Cx (sum (1..dimindex (:?926865)) (\i. r$i * Re (c$i))) +
    (Cx (-- &1) * Cx (sum (1..dimindex (:?926865)) (\i. r$i * Im (c$i)))) *
    ii [sufficient8] by REWRITE_TAC [GSYM CX_MUL], sufficient9;
    Cx (sum (1..dimindex (:?926865)) (\x. r$x * Re (c$x))) +
    Cx (sum (1..dimindex (:?926865)) (\x. r$x * --Im (c$x))) * ii =
    Cx (sum (1..dimindex (:?926865)) (\i. r$i * Re (c$i))) +
    Cx (-- &1) *
    Cx (sum (1..dimindex (:?926865)) (\i. r$i * Im (c$i))) *
    ii [sufficient7] by REWRITE_TAC [COMPLEX_MUL_ASSOC], sufficient8;
    Cx (sum (1..dimindex (:?926865)) (\x. r$x * Re (c$x))) +
    ii * Cx (sum (1..dimindex (:?926865)) (\x. r$x * --Im (c$x))) =
    Cx (sum (1..dimindex (:?926865)) (\i. r$i * Re (c$i))) +
    Cx (-- &1) *
    ii *
    Cx (sum (1..dimindex (:?926865)) (\i. r$i * Im (c$i))) [sufficient6] by REWRITE_TAC [COMPLEX_MUL_AC], sufficient7;
    Cx (sum (1..dimindex (:?926865)) (\x. r$x * Re (c$x))) +
    ii * Cx (sum (1..dimindex (:?926865)) (\x. r$x * --Im (c$x))) =
    Cx (sum (1..dimindex (:?926865)) (\i. r$i * Re (c$i))) -
    ii * Cx (sum (1..dimindex (:?926865)) (\i. r$i * Im (c$i))) [sufficient5] by REWRITE_TAC [COMPLEX_POLY_NEG_CLAUSES], sufficient6;
    Cx (sum (1..dimindex (:?926865)) (\x. Re (Cx (r$x) * cnj (c$x)))) +
    ii * Cx (sum (1..dimindex (:?926865)) (\x. Im (Cx (r$x) * cnj (c$x)))) =
    Cx (sum (1..dimindex (:?926865)) (\i. r$i * Re (c$i))) -
    ii * Cx (sum (1..dimindex (:?926865)) (\i. r$i * Im (c$i))) [sufficient4] by REWRITE_TAC [RE_MUL_CX; RE_CNJ; IM_MUL_CX; IM_CNJ], sufficient5;
    Cx (sum (1..dimindex (:?926865)) (\x. Re (Cx (r$x) * cnj (c$x)))) +
    ii * Cx (Im (vsum (1..dimindex (:?926865)) (\i. Cx (r$i) * cnj (c$i)))) =
    Cx (sum (1..dimindex (:?926865)) (\i. r$i * Re (c$i))) -
    ii * Cx (sum (1..dimindex (:?926865)) (\i. r$i * Im (c$i))) [sufficient3] by REWRITE_TAC
      [MATCH_MP IM_VSUM
         (SPEC `dimindex (:N)`
            (GEN_ALL
               (CONJUNCT1 (SPEC_ALL (REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_1)))))], sufficient4;
    Cx (Re (vsum (1..dimindex (:?926865)) (\i. Cx (r$i) * cnj (c$i)))) +
    ii * Cx (Im (vsum (1..dimindex (:?926865)) (\i. Cx (r$i) * cnj (c$i)))) =
    Cx (sum (1..dimindex (:?926865)) (\i. r$i * Re (c$i))) -
    ii * Cx (sum (1..dimindex (:?926865)) (\i. r$i * Im (c$i))) [sufficient2] by REWRITE_TAC
      [MATCH_MP RE_VSUM
         (SPEC `dimindex (:N)`
            (GEN_ALL
               (CONJUNCT1 (SPEC_ALL (REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_1)))))], sufficient3;
  qed by GEN_REWRITE_TAC ((o) RATOR_CONV ONCE_DEPTH_CONV) [COMPLEX_EXPAND], sufficient2;
qed by REWRITE_TAC
  [cdot;
  dot;
  VECTOR_TO_CVECTOR_COMPONENT;
  CVECTOR_RE_COMPONENT;
  CVECTOR_IM_COMPONENT], sufficient;
|miz}));;

let CDOT_RREAL = Miz3_inline.prove
  (`!r c.
    c cdot (vector_to_cvector r) =
      Cx ((cvector_re c) dot r) + ii * Cx ((cvector_im c) dot r)`,
  ("@binding:Multivariate/cvectors.ml:1426:4:CDOT_RREAL:0", {miz|!(r:real^?926890) c. (c cdot vector_to_cvector r =
Cx (cvector_re c dot r) + ii * Cx (cvector_im c dot r))
proof
  forall (r :real^?926890) (c :real^2^?926890).
      vsum (1..dimindex (:?926890))
      (\i. (c :real^2^?926890)$i * cnj (Cx ((r :real^?926890)$i))) =
      Cx
      (sum (1..dimindex (:?926890))
      (\i. Re ((c :real^2^?926890)$i) * (r :real^?926890)$i)) +
      ii *
      Cx
      (sum (1..dimindex (:?926890))
      (\i. Im ((c :real^2^?926890)$i) * (r :real^?926890)$i)) [sufficient]
  proof
    let r be real^?926890;
    let c be real^2^?926890;
    Cx (sum (1..dimindex (:?926890)) (\x. Re (c$x * cnj (Cx (r$x))))) +
    ii * Cx (sum (1..dimindex (:?926890)) (\x. Im (c$x * cnj (Cx (r$x))))) =
    Cx (sum (1..dimindex (:?926890)) (\i. Re (c$i) * r$i)) +
    ii * Cx (sum (1..dimindex (:?926890)) (\i. Im (c$i) * r$i)) [sufficient4] by REWRITE_TAC [CNJ_CX; RE_MUL_CX; RE_CNJ; IM_MUL_CX; IM_CNJ];
    Cx (sum (1..dimindex (:?926890)) (\x. Re (c$x * cnj (Cx (r$x))))) +
    ii * Cx (Im (vsum (1..dimindex (:?926890)) (\i. c$i * cnj (Cx (r$i))))) =
    Cx (sum (1..dimindex (:?926890)) (\i. Re (c$i) * r$i)) +
    ii * Cx (sum (1..dimindex (:?926890)) (\i. Im (c$i) * r$i)) [sufficient3] by REWRITE_TAC
      [MATCH_MP IM_VSUM
         (SPEC `dimindex (:N)`
            (GEN_ALL
               (CONJUNCT1 (SPEC_ALL (REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_1)))))], sufficient4;
    Cx (Re (vsum (1..dimindex (:?926890)) (\i. c$i * cnj (Cx (r$i))))) +
    ii * Cx (Im (vsum (1..dimindex (:?926890)) (\i. c$i * cnj (Cx (r$i))))) =
    Cx (sum (1..dimindex (:?926890)) (\i. Re (c$i) * r$i)) +
    ii * Cx (sum (1..dimindex (:?926890)) (\i. Im (c$i) * r$i)) [sufficient2] by REWRITE_TAC
      [MATCH_MP RE_VSUM
         (SPEC `dimindex (:N)`
            (GEN_ALL
               (CONJUNCT1 (SPEC_ALL (REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_1)))))], sufficient3;
  qed by GEN_REWRITE_TAC ((o) RATOR_CONV ONCE_DEPTH_CONV) [COMPLEX_EXPAND], sufficient2;
qed by REWRITE_TAC
  [cdot;
  dot;
  VECTOR_TO_CVECTOR_COMPONENT;
  CVECTOR_RE_COMPONENT;
  CVECTOR_IM_COMPONENT], sufficient;
|miz}));;


(* ========================================================================= *)
(* NORM, UNIT VECTORS.                                                       *)
(* ========================================================================= *)

let cnorm2 = new_definition
  `cnorm2 (v:complex^N) = real_of_complex (v cdot v)`;;

let CX_CNORM2 = Miz3_inline.prove
  (`!v:complex^N. Cx(cnorm2 v) = v cdot v`,
  ("@binding:Multivariate/cvectors.ml:1449:4:CX_CNORM2:0", {miz|!(v:real^2^N). (Cx (cnorm2 v) = v cdot v) by SIMP_TAC [cnorm2; REAL_CDOT_SELF; REAL_OF_COMPLEX];
|miz}));;

let CNORM2_CVECTOR_ZERO = Miz3_inline.prove
  (`cnorm2 (cvector_zero:complex^N) = &0`,
  ("@binding:Multivariate/cvectors.ml:1453:4:CNORM2_CVECTOR_ZERO:0", {miz|cnorm2 (cvector_zero :real^2^N) = &0 by REWRITE_TAC [cnorm2; CDOT_RZERO; REAL_OF_COMPLEX_CX];
|miz}));;

let CNORM2_MODULUS = Miz3_inline.prove
  (`!x:complex^N. cnorm2 x = (vector_map norm x) dot (vector_map norm x)`,
  ("@binding:Multivariate/cvectors.ml:1457:4:CNORM2_MODULUS:0", {miz|!(x:real^2^N). (cnorm2 x = vector_map norm x dot vector_map norm x) by REWRITE_TAC
  [cnorm2;
  cdot;
  COMPLEX_MUL_CNJ;
  COMPLEX_POW_2;
  GSYM CX_MUL;
  VSUM_CX_NUMSEG;
  dot;
  VECTOR_MAP_COMPONENT;
  REAL_OF_COMPLEX_CX];
|miz}));;

let CNORM2_EQ_0 = Miz3_inline.prove
  (`!x:complex^N. cnorm2 x = &0 <=> x = cvector_zero`,
  ("@binding:Multivariate/cvectors.ml:1462:4:CNORM2_EQ_0:0", {miz|!(x:real^2^N). (cnorm2 x = &0 <=> x = cvector_zero)
proof
  forall (x :real^2^N).
      vector_map norm (x :real^2^N) = vec 0 <=>
      (x :real^2^N) = cvector_zero [sufficient]
  proof
    let x be real^2^N;
    (forall i. 1 <= i /\ i <= dimindex (:N) ==> x$i = Cx (&0)) <=>
    x = cvector_zero [sufficient3] by (GEN_REWRITE_TAC ((o) RAND_CONV DEPTH_CONV) [CART_EQ] THEN REWRITE_TAC [CVECTOR_ZERO_COMPONENT]);
    (forall i.
         1 <= i /\ i <= dimindex (:N)
         ==> vector_map norm x$i = (vec :num->real^N) 0$i) <=>
    x = cvector_zero [sufficient2] by REWRITE_TAC [VEC_COMPONENT; VECTOR_MAP_COMPONENT; COMPLEX_NORM_ZERO], sufficient3;
  qed by GEN_REWRITE_TAC ((o) RATOR_CONV DEPTH_CONV) [CART_EQ], sufficient2;
qed by REWRITE_TAC [CNORM2_MODULUS; CX_INJ; DOT_EQ_0], sufficient;
|miz}));;

let CDOT_EQ_0 = Miz3_inline.prove
  (`!x:complex^N. x cdot x = Cx(&0) <=> x = cvector_zero`,
  ("@binding:Multivariate/cvectors.ml:1470:4:CDOT_EQ_0:0", {miz|!(x:real^2^N). (x cdot x = Cx (&0) <=> x = cvector_zero)
proof
  forall (x :real^2^N).
      (x :real^2^N) cdot (x :real^2^N) = Cx (&0)
      ==> (x :real^2^N) = cvector_zero [sufficient]
  proof
    let x be real^2^N;
    real_of_complex (x cdot x) = &0 ==> x = cvector_zero [sufficient2] by REWRITE_TAC [GSYM cnorm2; CNORM2_EQ_0];
  qed by DISCH_THEN
    ((o) MP_TAC
       (MATCH_MP
          (MESON [REAL_OF_COMPLEX_CX]
             `x = Cx y ==> real_of_complex x = y`))), sufficient2;
qed by SIMP_TAC [TAUT `(p<=>q) <=> ((p==>q) /\ (q==>p))`; CDOT_LZERO], sufficient;
|miz}));;

let CNORM2_POS = Miz3_inline.prove
  (`!x:complex^N. &0 <= cnorm2 x`, ("@binding:Multivariate/cvectors.ml:1477:4:CNORM2_POS:0", {miz|!(x:real^2^N). (&0 <= cnorm2 x) by REWRITE_TAC [CNORM2_MODULUS; DOT_POS_LE];
|miz}));;

let CDOT_SELF_POS = Miz3_inline.prove
  (`!x:complex^N. &0 <= real_of_complex (x cdot x)`,
  ("@binding:Multivariate/cvectors.ml:1480:4:CDOT_SELF_POS:0", {miz|!(x:real^2^N). (&0 <= real_of_complex (x cdot x)) by REWRITE_TAC [GSYM cnorm2; CNORM2_POS];
|miz}));;

let CNORM2_MUL = Miz3_inline.prove
  (`!a x:complex^N. cnorm2 (a % x) = (norm a) pow 2 * cnorm2 x`,
  ("@binding:Multivariate/cvectors.ml:1484:4:CNORM2_MUL:0", {miz|!a (x:real^2^N). (cnorm2 (a % x) = norm a pow 2 * cnorm2 x) by SIMP_TAC
  [cnorm2;
  CDOT_LMUL;
  CDOT_RMUL;
  SIMPLE_COMPLEX_ARITH `x * cnj x * y = (x * cnj x) * y`;
  COMPLEX_MUL_CNJ;
  REAL_OF_COMPLEX_CX;
  REAL_OF_COMPLEX_MUL;
  REAL_CX;
  REAL_CDOT_SELF;
  GSYM CX_POW];
|miz}));;

let CNORM2_NORM2_2 = Miz3_inline.prove
  (`!x y:real^N.
    cnorm2 (vector_to_cvector x + ii % vector_to_cvector y) =
      norm x pow 2 + norm y pow 2`,
  ("@binding:Multivariate/cvectors.ml:1491:4:CNORM2_NORM2_2:0", {miz|!(x:real^N) y. (cnorm2 (vector_to_cvector x + ii % vector_to_cvector y) =
norm x pow 2 + norm y pow 2)
proof
  forall (x :real^N) (y :real^N).
      real_of_complex
      (Cx ((x :real^N) dot (x :real^N)) +
       Cx ((y :real^N) dot (y :real^N))) =
      sqrt ((x :real^N) dot (x :real^N)) *
      sqrt ((x :real^N) dot (x :real^N)) +
      sqrt ((y :real^N) dot (y :real^N)) *
      sqrt ((y :real^N) dot (y :real^N)) [sufficient3] by SIMP_TAC
    [GSYM CX_ADD; REAL_OF_COMPLEX_CX; GSYM REAL_POW_2; DOT_POS_LE; SQRT_POW_2];
  forall (x :real^N) (y :real^N).
      real_of_complex
      (vsum (1..dimindex (:N))
      (\i. Cx ((x :real^N)$i) pow 2 + Cx ((y :real^N)$i) pow 2)) =
      sqrt ((x :real^N) dot (x :real^N)) pow 2 +
      sqrt ((y :real^N) dot (y :real^N)) pow 2 [sufficient2] by SIMP_TAC
    [MESON [CARD_NUMSEG_1; HAS_SIZE_NUMSEG_1; FINITE_HAS_SIZE]
       `FINITE (1..dimindex(:N))`;
    VSUM_ADD;
    GSYM CX_POW;
    VSUM_CX;
    GSYM dot;
    REAL_POW_2;
    GSYM dot], sufficient3;
  forall (x :real^N) (y :real^N).
      real_of_complex
      (vsum (1..dimindex (:N))
      (\i.
           Cx ((x :real^N)$i) * Cx ((x :real^N)$i) -
           (ii * ii) * Cx ((y :real^N)$i) * Cx ((y :real^N)$i))) =
      sqrt ((x :real^N) dot (x :real^N)) pow 2 +
      sqrt ((y :real^N) dot (y :real^N)) pow 2 [sufficient] by REWRITE_TAC
    [GSYM COMPLEX_POW_2;
    COMPLEX_POW_II_2;
    SIMPLE_COMPLEX_ARITH `x-(--Cx(&1))*y = x+y`], sufficient2;
qed by REWRITE_TAC
  [cnorm2;
  vector_norm;
  cdot;
  CVECTOR_ADD_COMPONENT;
  CVECTOR_MUL_COMPONENT;
  VECTOR_TO_CVECTOR_COMPONENT;
  CNJ_ADD;
  CNJ_CX;
  CNJ_MUL;
  CNJ_II;
  COMPLEX_ADD_RDISTRIB;
  COMPLEX_ADD_LDISTRIB;
  SIMPLE_COMPLEX_ARITH
    `(x*x+x*(--ii)*y)+(ii*y)*x+(ii*y)*(--ii)*y = x*x-(ii*ii)*y*y`], sufficient;
|miz}));;

let CNORM2_NORM2 = Miz3_inline.prove
  (`!v:complex^N.
    cnorm2 v = norm (cvector_re v) pow 2 + norm (cvector_im v) pow 2`,
  ("@binding:Multivariate/cvectors.ml:1508:4:CNORM2_NORM2:0", {miz|!(v:real^2^N). (cnorm2 v = norm (cvector_re v) pow 2 + norm (cvector_im v) pow 2)
proof
  let v be real^2^N;
qed by (GEN_REWRITE_TAC ((o) RATOR_CONV ONCE_DEPTH_CONV)
  [GSYM VECTOR_TO_CVECTOR_CVECTOR_RE_IM] THEN REWRITE_TAC [CNORM2_NORM2_2]);
|miz}));;

let CNORM2_ALT = Miz3_inline.prove
  (`!x:complex^N. cnorm2 x = norm (x cdot x)`,
  ("@binding:Multivariate/cvectors.ml:1514:4:CNORM2_ALT:0", {miz|!(x:real^2^N). (cnorm2 x = norm (x cdot x)) by SIMP_TAC
  [cnorm2;
  REAL_OF_COMPLEX_NORM;
  REAL_CDOT_SELF;
  EQ_SYM_EQ;
  REAL_ABS_REFL;
  REWRITE_RULE [cnorm2] CNORM2_POS];
|miz}));;

let CNORM2_SUB = Miz3_inline.prove
  (`!x y:complex^N. cnorm2 (x-y) = cnorm2 (y-x)`,
  ("@binding:Multivariate/cvectors.ml:1519:4:CNORM2_SUB:0", {miz|!(x:real^2^N) y. (cnorm2 (x - y) = cnorm2 (y - x))
proof
  forall (x :real^2^N) y.
      real_of_complex
      ((x :real^2^N) cdot (x :real^2^N) -
       (x :real^2^N) cdot y -
       (y cdot (x :real^2^N) - y cdot y)) =
      real_of_complex
      (y cdot y -
       y cdot (x :real^2^N) -
       ((x :real^2^N) cdot y - (x :real^2^N) cdot (x :real^2^N))) [sufficient]
  proof
    let x y be real^2^N;
  qed by (AP_TERM_TAC THEN SIMPLE_COMPLEX_ARITH_TAC);
qed by REWRITE_TAC [cnorm2; CDOT_LSUB; CDOT_RSUB], sufficient;
|miz}));;

let CNORM2_VECTOR_TO_CVECTOR = Miz3_inline.prove
  (`!x:real^N. cnorm2 (vector_to_cvector x) = norm x pow 2`,
  ("@binding:Multivariate/cvectors.ml:1524:4:CNORM2_VECTOR_TO_CVECTOR:0", {miz|!(x:real^N). (cnorm2 (vector_to_cvector x) = norm x pow 2) by REWRITE_TAC
  [CNORM2_ALT;
  CDOT_RREAL;
  CVECTOR_RE_VECTOR_TO_CVECTOR;
  CVECTOR_IM_VECTOR_TO_CVECTOR;
  DOT_LZERO;
  COMPLEX_MUL_RZERO;
  COMPLEX_ADD_RID;
  DOT_SQUARE_NORM;
  CX_POW;
  COMPLEX_NORM_POW;
  COMPLEX_NORM_CX;
  REAL_POW2_ABS];
|miz}));;

let cnorm = new_definition
  `cnorm :complex^N->real = sqrt o cnorm2`;;

overload_interface ("norm",`cnorm:complex^N->real`);;

let CNORM_CVECTOR_ZERO = Miz3_inline.prove
  (`norm (cvector_zero:complex^N) = &0`,
  ("@binding:Multivariate/cvectors.ml:1535:4:CNORM_CVECTOR_ZERO:0", {miz|norm (cvector_zero :real^2^N) = &0 by REWRITE_TAC [cnorm; CNORM2_CVECTOR_ZERO; o_DEF; SQRT_0];
|miz}));;

let CNORM_POW_2 = Miz3_inline.prove
  (`!x:complex^N. norm x pow 2 = cnorm2 x`,
  ("@binding:Multivariate/cvectors.ml:1539:4:CNORM_POW_2:0", {miz|!(x:real^2^N). (norm x pow 2 = cnorm2 x) by SIMP_TAC [cnorm; o_DEF; SQRT_POW_2; CNORM2_POS];
|miz}));;

let CNORM_NORM_2 = Miz3_inline.prove
  (`!x y:real^N.
    norm (vector_to_cvector x + ii % vector_to_cvector y) =
      sqrt(norm x pow 2 + norm y pow 2)`,
  ("@binding:Multivariate/cvectors.ml:1543:4:CNORM_NORM_2:0", {miz|!(x:real^N) y. (norm (vector_to_cvector x + ii % vector_to_cvector y) =
sqrt (norm x pow 2 + norm y pow 2)) by REWRITE_TAC [cnorm; o_DEF; CNORM2_NORM2_2];
|miz}));;

let CNORM_NORM = Miz3_inline.prove(
  `!v:complex^N.
    norm v = sqrt(norm (cvector_re v) pow 2 + norm (cvector_im v) pow 2)`,
  ("@binding:Multivariate/cvectors.ml:1549:4:CNORM_NORM:0", {miz|!(v:real^2^N). (norm v = sqrt (norm (cvector_re v) pow 2 + norm (cvector_im v) pow 2))
proof
  let v be real^2^N;
qed by (GEN_REWRITE_TAC ((o) RATOR_CONV ONCE_DEPTH_CONV)
  [GSYM VECTOR_TO_CVECTOR_CVECTOR_RE_IM] THEN REWRITE_TAC [CNORM_NORM_2]);
|miz}));;

let CNORM_MUL = Miz3_inline.prove
  (`!a x:complex^N. norm (a % x) = norm a * norm x`,
  ("@binding:Multivariate/cvectors.ml:1555:4:CNORM_MUL:0", {miz|!a (x:real^2^N). (norm (a % x) = norm a * norm x) by SIMP_TAC
  [cnorm;
  o_DEF;
  CNORM2_MUL;
  REAL_LE_POW_2;
  SQRT_MUL;
  CNORM2_POS;
  NORM_POS_LE;
  POW_2_SQRT];
|miz}));;

let CNORM_EQ_0 = Miz3_inline.prove
  (`!x:complex^N. norm x = &0 <=> x = cvector_zero`,
  ("@binding:Multivariate/cvectors.ml:1560:4:CNORM_EQ_0:0", {miz|!(x:real^2^N). (norm x = &0 <=> x = cvector_zero) by SIMP_TAC [cnorm; o_DEF; SQRT_EQ_0; CNORM2_POS; CNORM2_EQ_0];
|miz}));;

let CNORM_POS = Miz3_inline.prove
  (`!x:complex^N. &0 <= norm x`,
  ("@binding:Multivariate/cvectors.ml:1564:4:CNORM_POS:0", {miz|!(x:real^2^N). (&0 <= norm x) by SIMP_TAC [cnorm; o_DEF; SQRT_POS_LE; CNORM2_POS];
|miz}));;

let CNORM_SUB = Miz3_inline.prove
  (`!x y:complex^N. norm (x-y) = norm (y-x)`,
  ("@binding:Multivariate/cvectors.ml:1568:4:CNORM_SUB:0", {miz|!(x:real^2^N) y. (norm (x - y) = norm (y - x)) by REWRITE_TAC [cnorm; o_DEF; CNORM2_SUB];
|miz}));;

let CNORM_VECTOR_TO_CVECTOR = Miz3_inline.prove
  (`!x:real^N. norm (vector_to_cvector x) = norm x`,
  ("@binding:Multivariate/cvectors.ml:1572:4:CNORM_VECTOR_TO_CVECTOR:0", {miz|!(x:real^N). (norm (vector_to_cvector x) = norm x) by SIMP_TAC [cnorm; o_DEF; CNORM2_VECTOR_TO_CVECTOR; POW_2_SQRT; NORM_POS_LE];
|miz}));;

let CNORM_BASIS = Miz3_inline.prove
  (`!k. 1 <= k /\ k <= dimindex(:N)
    ==> norm (vector_to_cvector (basis k :real^N)) = &1`,
  ("@binding:Multivariate/cvectors.ml:1576:4:CNORM_BASIS:0", {miz|!k. (1 <= k /\ k <= dimindex (:N)
==> (norm :real^2^N->real) (vector_to_cvector (basis k)) = &1) by SIMP_TAC [NORM_BASIS; CNORM_VECTOR_TO_CVECTOR];
|miz}));;

let CNORM_BASIS_1 = Miz3_inline.prove
 (`norm(basis 1:real^N) = &1`,
  ("@binding:Multivariate/cvectors.ml:1581:4:CNORM_BASIS_1:0", {miz|(norm :real^N->real) (basis 1) = &1 by SIMP_TAC [NORM_BASIS_1; CNORM_VECTOR_TO_CVECTOR];
|miz}));;

let CVECTOR_CHOOSE_SIZE = Miz3_inline.prove
  (`!c. &0 <= c ==> ?x:complex^N. norm(x) = c`,
  ("@binding:Multivariate/cvectors.ml:1585:4:CVECTOR_CHOOSE_SIZE:0", {miz|!c. (&0 <= c ==> (exists (x :real^2^N). norm (x :real^2^N) = c)) by MESON_TAC [VECTOR_CHOOSE_SIZE; CNORM_VECTOR_TO_CVECTOR];
|miz}));;

(* Triangle inequality. Proved later on using Cauchy Schwarz inequality.
 * let CNORM_TRIANGLE = prove(`!x y:complex^N. norm (x+y) <= norm x + norm y`, ...
 *)

let cunit = new_definition
  `cunit (X:complex^N) = inv(Cx(norm X))% X`;;

let CUNIT_CVECTOR_ZERO = Miz3_inline.prove
  (`cunit cvector_zero = cvector_zero:complex^N`,
  ("@binding:Multivariate/cvectors.ml:1596:4:CUNIT_CVECTOR_ZERO:0", {miz|cunit (cvector_zero :real^2^N) = (cvector_zero :real^2^N) by REWRITE_TAC [cunit; CNORM_CVECTOR_ZERO; COMPLEX_INV_0; CVECTOR_MUL_LZERO];
|miz}));;

let CDOT_CUNIT_MUL_CUNIT = Miz3_inline.prove
  (`!x:complex^N. (cunit x cdot x) % cunit x = x`,
  ("@binding:Multivariate/cvectors.ml:1600:4:CDOT_CUNIT_MUL_CUNIT:0", {miz|!(x:real^2^N). ((cunit x cdot x) % cunit x = x)
proof
  let x be real^2^N;
  cases;
  suppose x = cvector_zero [case_hyp];
  qed by ASM_REWRITE_TAC [CUNIT_CVECTOR_ZERO; CDOT_LZERO; CVECTOR_MUL_LZERO], case_hyp;
  suppose ~(x = cvector_zero) [case_hyp2];
    (inv (Cx (cnorm2 x)) * (x cdot x)) % x = x [sufficient] by ASM_SIMP_TAC
      [cnorm2;
      REAL_OF_COMPLEX;
      REAL_CDOT_SELF;
      CDOT_EQ_0;
      CNORM2_CVECTOR_ZERO;
      CVECTOR_MUL_RZERO;
      CNORM2_EQ_0;
      COMPLEX_MUL_LINV;
      CVECTOR_MUL_ID], case_hyp2;
  qed by SIMP_TAC
    [cunit;
    CVECTOR_MUL_ASSOC;
    CDOT_LMUL;
    SIMPLE_COMPLEX_ARITH `(x*y)*x=(x*x)*y`;
    GSYM COMPLEX_INV_MUL;
    GSYM CX_MUL;
    GSYM REAL_POW_2;
    cnorm;
    o_DEF;
    CNORM2_POS;
    SQRT_POW_2], case_hyp2, sufficient;
end;
|miz}));;


(* ========================================================================= *)
(* COLLINEARITY                                                              *)
(* ========================================================================= *)

(* Definition of collinearity between complex vectors.
 * Note: This is different from collinearity between points (which is the one defined in HOL-Light library)
 *)
let collinear_cvectors = new_definition
  `collinear_cvectors x (y:complex^N) <=> ?a. y = a % x \/ x = a % y`;;

let COLLINEAR_CVECTORS_SYM = Miz3_inline.prove
  (`!x y:complex^N. collinear_cvectors x y <=> collinear_cvectors y x`,
  ("@binding:Multivariate/cvectors.ml:1622:4:COLLINEAR_CVECTORS_SYM:0", {miz|!(x:real^2^N) y. (collinear_cvectors x y <=> collinear_cvectors y x) by (REWRITE_TAC [collinear_cvectors] THEN MESON_TAC []);
|miz}));;

let COLLINEAR_CVECTORS_0 = Miz3_inline.prove
  (`!x:complex^N. collinear_cvectors x cvector_zero`,
  ("@binding:Multivariate/cvectors.ml:1626:4:COLLINEAR_CVECTORS_0:0", {miz|!(x:real^2^N). (collinear_cvectors x cvector_zero)
proof
  forall (x :real^2^N).
      exists a.
          cvector_zero = a % (x :real^2^N) \/
          (x :real^2^N) = a % cvector_zero [sufficient]
  proof
    let x be real^2^N;
    take Cx (&0);
  qed by REWRITE_TAC [CVECTOR_MUL_LZERO];
qed by REWRITE_TAC [collinear_cvectors], sufficient;
|miz}));;

let NON_NULL_COLLINEARS = Miz3_inline.prove
  (`!x y:complex^N.
    collinear_cvectors x y /\ ~(x=cvector_zero) /\ ~(y=cvector_zero)
      ==> ?a. ~(a=Cx(&0)) /\ y = a % x`,
  ("@binding:Multivariate/cvectors.ml:1631:4:NON_NULL_COLLINEARS:0", {miz|!(x:real^2^N) y. (collinear_cvectors x y /\ ~(x = cvector_zero) /\ ~(y = cvector_zero)
==> (exists a. ~(a = Cx (&0)) /\ y = a % x))
proof
  now [first]
    let a be real^2;
    let y x be real^2^N;
    assume y = a % x [hyp];
    assume ~(x = cvector_zero) [hyp2];
    assume ~(y = cvector_zero) [hyp3];
    thus exists a. ~(a = Cx (&0)) /\ y = a % x by ASM_MESON_TAC [CVECTOR_MUL_LZERO], hyp, hyp2, hyp3;
  end;
  now [second]
    let a be real^2;
    let y x be real^2^N;
    assume x = a % y [hyp4];
    assume ~(x = cvector_zero) [hyp5];
    assume ~(y = cvector_zero) [hyp6];
    thus exists a. ~(a = Cx (&0)) /\ y = a % x
    proof
      ~(a = Cx (&0)) [fact] by ASM_MESON_TAC [CVECTOR_MUL_LZERO], hyp4, hyp5, hyp6;
      take inv a;
    qed by (ASM_REWRITE_TAC [COMPLEX_INV_EQ_0; CVECTOR_MUL_ASSOC] THEN ASM_SIMP_TAC [COMPLEX_MUL_LINV; CVECTOR_MUL_ID]), hyp4, hyp5, hyp6, fact;
  end;
  forall x (y :real^2^N).
      (exists a. (y :real^2^N) = a % x \/ x = a % (y :real^2^N)) /\
      ~(x = cvector_zero) /\
      ~((y :real^2^N) = cvector_zero)
      ==> (exists a. ~(a = Cx (&0)) /\ (y :real^2^N) = a % x) [sufficient] by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [collinear_cvectors], sufficient;
|miz}));;

let COLLINEAR_LNONNULL = Miz3_inline.prove(
  `!x y:complex^N.
    collinear_cvectors x y /\ ~(x=cvector_zero) ==> ?a. y = a % x`,
  ("@binding:Multivariate/cvectors.ml:1643:4:COLLINEAR_LNONNULL:0", {miz|!(x:real^2^N) y. (collinear_cvectors x y /\ ~(x = cvector_zero) ==> (exists a. y = a % x))
proof
  let x y be real^2^N;
  assume collinear_cvectors x y /\ ~(x = cvector_zero) [hyp];
  cases;
  suppose y = cvector_zero [case_hyp];
    exists a. cvector_zero = a % x [sufficient]
    proof
      take Cx (&0);
    qed by ASM_MESON_TAC [CVECTOR_MUL_LZERO], hyp, case_hyp;
  qed by ASM_REWRITE_TAC [], hyp, case_hyp, sufficient;
  suppose ~(y = cvector_zero) [case_hyp2];
  qed by ASM_MESON_TAC [NON_NULL_COLLINEARS], hyp, case_hyp2;
end;
|miz}));;

let COLLINEAR_RNONNULL = Miz3_inline.prove(
  `!x y:complex^N.
    collinear_cvectors x y /\ ~(y=cvector_zero) ==> ?a. x = a % y`,
  ("@binding:Multivariate/cvectors.ml:1651:4:COLLINEAR_RNONNULL:0", {miz|!(x:real^2^N) y. (collinear_cvectors x y /\ ~(y = cvector_zero) ==> (exists a. x = a % y)) by MESON_TAC [COLLINEAR_LNONNULL; COLLINEAR_CVECTORS_SYM];
|miz}));;

let COLLINEAR_RUNITREAL = Miz3_inline.prove(
  `!x y:real^N.
    collinear_cvectors x (vector_to_cvector y) /\ norm y = &1
      ==> x = (x cdot (vector_to_cvector y)) % vector_to_cvector y`,
  ("@binding:Multivariate/cvectors.ml:1656:4:COLLINEAR_RUNITREAL:0", {miz|!(x:real^2^N) (y:real^N).
    (collinear_cvectors:real^2^N->real^2^N->bool) (x:real^2^N)
    ((vector_to_cvector:real^N->real^2^N) (y:real^N)) /\
    (vector_norm:real^N->real) (y:real^N) = (real_of_num:num->real)1
    ==> (x:real^2^N) =
        (cvector_mul:real^2->real^2^N->real^2^N)
        ((x:real^2^N) cdot
         (vector_to_cvector:real^N->real^2^N) (y:real^N))
        ((vector_to_cvector:real^N->real^2^N) (y:real^N)) [1]
proof
  !(x:real^2^N) (y:real^N).
      (vector_norm:real^N->real) (y:real^N) = (real_of_num:num->real)1
      ==> (collinear_cvectors:real^2^N->real^2^N->bool) (x:real^2^N)
          ((vector_to_cvector:real^N->real^2^N) (y:real^N))
      ==> (x:real^2^N) =
          (cvector_mul:real^2->real^2^N->real^2^N)
          ((x:real^2^N) cdot
           (vector_to_cvector:real^N->real^2^N) (y:real^N))
          ((vector_to_cvector:real^N->real^2^N) (y:real^N)) [2]
  proof
    let x be real^2^N;
    let y be real^N;
    assume (vector_norm:real^N->real) (y:real^N) =
           (real_of_num:num->real)1 [3];
    assume (collinear_cvectors:real^2^N->real^2^N->bool) (x:real^2^N)
           ((vector_to_cvector:real^N->real^2^N) (y:real^N)) [4];
    ~((vector_to_cvector:real^N->real^2^N) (y:real^N) = (cvector_zero:real^2^N))
    ==> (x:real^2^N) =
    (cvector_mul:real^2->real^2^N->real^2^N)
    ((x:real^2^N) cdot (vector_to_cvector:real^N->real^2^N) (y:real^N))
    ((vector_to_cvector:real^N->real^2^N) (y:real^N)) [5]
    proof
      assume ~((vector_to_cvector:real^N->real^2^N) (y:real^N) =
               (cvector_zero:real^2^N)) [6];
      !(a:real^2).
          (cvector_mul:real^2->real^2^N->real^2^N) (a:real^2)
          ((vector_to_cvector:real^N->real^2^N) (y:real^N)) =
          (cvector_mul:real^2->real^2^N->real^2^N)
          ((cvector_mul:real^2->real^2^N->real^2^N) (a:real^2)
           ((vector_to_cvector:real^N->real^2^N) (y:real^N)) cdot
           (vector_to_cvector:real^N->real^2^N) (y:real^N))
          ((vector_to_cvector:real^N->real^2^N) (y:real^N)) [7]
      proof
        let a be real^2;
        (cvector_mul:real^2->real^2^N->real^2^N) (a:real^2)
        ((vector_to_cvector:real^N->real^2^N) (y:real^N)) =
        (cvector_mul:real^2->real^2^N->real^2^N)
        ((complex_mul:real^2->real^2->real^2) (a:real^2)
        ((Cx:real->real^2) ((y:real^N) dot (y:real^N))))
        ((vector_to_cvector:real^N->real^2^N) (y:real^N)) [8]
          by MIZ3_HOL_CONTEXT [""] (POP_ASSUM
  ((o) (fun x -> REWRITE_TAC [x; COMPLEX_MUL_RID]) (REWRITE_RULE [NORM_EQ_1]))),3;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [CDOT_LMUL;
  CDOT_LREAL;
  CVECTOR_RE_VECTOR_TO_CVECTOR;
  CVECTOR_IM_VECTOR_TO_CVECTOR;
  DOT_RZERO;
  COMPLEX_MUL_RZERO;
  COMPLEX_SUB_RZERO]),3,8;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM
  (fun x ->
     FIRST_X_ASSUM
       (fun y ->
          CHOOSE_THEN (SINGLE ONCE_REWRITE_TAC)
            (MATCH_MP COLLINEAR_RNONNULL (CONJ y x))))),4,3,6,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM
  (DISTRIB
     [ASSUME_TAC;
     (o)
       ((o) ASSUME_TAC
          (REWRITE_RULE [NORM_EQ_0; GSYM VECTOR_TO_CVECTOR_ZERO_EQ]))
       (MATCH_MP (REAL_ARITH (parse_term "!x. x= &1 ==> ~(x= &0)")))])),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let CCROSS_COLLINEAR_CVECTORS = Miz3_inline.prove
  (`!x y:complex^3. x ccross y = cvector_zero <=> collinear_cvectors x y`,
  ("@binding:Multivariate/cvectors.ml:1672:4:CCROSS_COLLINEAR_CVECTORS:0", {miz|forall x y. x ccross y = cvector_zero <=> collinear_cvectors x y
proof
  (((!) :(real^2^3->bool)->bool)
   (\(x :real^2^3).
    (((!) :(real^2^3->bool)->bool)
     (\(y :real^2^3).
      ((((=) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((=) :real^2->real^2->bool)
            (((complex_mul :real^2->real^2->real^2)
              (((($) :real^2^3->num->real^2) (x :real^2^3))
               ((NUMERAL :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
             (((($) :real^2^3->num->real^2) (y :real^2^3))
              ((NUMERAL :num->num)
               ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
           (((complex_mul :real^2->real^2->real^2)
             (((($) :real^2^3->num->real^2) (x :real^2^3))
              ((NUMERAL :num->num)
               ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
            (((($) :real^2^3->num->real^2) (y :real^2^3))
             ((NUMERAL :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
         ((((/\) :bool->bool->bool)
           ((((=) :real^2->real^2->bool)
             (((complex_mul :real^2->real^2->real^2)
               (((($) :real^2^3->num->real^2) (x :real^2^3))
                ((NUMERAL :num->num)
                 ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((($) :real^2^3->num->real^2) (y :real^2^3))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            (((complex_mul :real^2->real^2->real^2)
              (((($) :real^2^3->num->real^2) (x :real^2^3))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             (((($) :real^2^3->num->real^2) (y :real^2^3))
              ((NUMERAL :num->num)
               ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
          ((((=) :real^2->real^2->bool)
            (((complex_mul :real^2->real^2->real^2)
              (((($) :real^2^3->num->real^2) (x :real^2^3))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             (((($) :real^2^3->num->real^2) (y :real^2^3))
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
           (((complex_mul :real^2->real^2->real^2)
             (((($) :real^2^3->num->real^2) (x :real^2^3))
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
            (((($) :real^2^3->num->real^2) (y :real^2^3))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
       (((?) :(real^2->bool)->bool)
        (\(a :real^2).
         ((((\/) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((=) :real^2->real^2->bool)
               (((($) :real^2^3->num->real^2) (y :real^2^3))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (((complex_mul :real^2->real^2->real^2) (a :real^2))
               (((($) :real^2^3->num->real^2) (x :real^2^3))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
            ((((/\) :bool->bool->bool)
              ((((=) :real^2->real^2->bool)
                (((($) :real^2^3->num->real^2) (y :real^2^3))
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((complex_mul :real^2->real^2->real^2) (a :real^2))
                (((($) :real^2^3->num->real^2) (x :real^2^3))
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
             ((((=) :real^2->real^2->bool)
               (((($) :real^2^3->num->real^2) (y :real^2^3))
                ((NUMERAL :num->num)
                 ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((complex_mul :real^2->real^2->real^2) (a :real^2))
               (((($) :real^2^3->num->real^2) (x :real^2^3))
                ((NUMERAL :num->num)
                 ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
          ((((/\) :bool->bool->bool)
            ((((=) :real^2->real^2->bool)
              (((($) :real^2^3->num->real^2) (x :real^2^3))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             (((complex_mul :real^2->real^2->real^2) (a :real^2))
              (((($) :real^2^3->num->real^2) (y :real^2^3))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
           ((((/\) :bool->bool->bool)
             ((((=) :real^2->real^2->bool)
               (((($) :real^2^3->num->real^2) (x :real^2^3))
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((complex_mul :real^2->real^2->real^2) (a :real^2))
               (((($) :real^2^3->num->real^2) (y :real^2^3))
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
            ((((=) :real^2->real^2->bool)
              (((($) :real^2^3->num->real^2) (x :real^2^3))
               ((NUMERAL :num->num)
                ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
             (((complex_mul :real^2->real^2->real^2) (a :real^2))
              (((($) :real^2^3->num->real^2) (y :real^2^3))
               ((NUMERAL :num->num)
                ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))))))) [sufficient]
  proof
    let x y be real^2^3;
    x$2 * y$3 = x$3 * y$2 /\ x$3 * y$1 = x$1 * y$3 /\ x$1 * y$2 = x$2 * y$1
    ==> (exists a.
             y$1 = a * x$1 /\ y$2 = a * x$2 /\ y$3 = a * x$3 \/
             x$1 = a * y$1 /\ x$2 = a * y$2 /\ x$3 = a * y$3) [forward]
    proof
      cases;
      suppose x$1 = Cx (&0) [case_hyp];
        cases;
        suppose x$2 = Cx (&0) [case_hyp2];
          cases;
          suppose x$3 = Cx (&0) [case_hyp3];
            assume x$2 * y$3 = x$3 * y$2 /\ x$3 * y$1 = x$1 * y$3 /\ x$1 * y$2 = x$2 * y$1 [hyp];
            take Cx (&0);
          qed by ASM_REWRITE_TAC [COMPLEX_POLY_CLAUSES], case_hyp, case_hyp2, case_hyp3;
          suppose ~(x$3 = Cx (&0)) [case_hyp4];
            assume x$2 * y$3 = x$3 * y$2 /\ x$3 * y$1 = x$1 * y$3 /\ x$1 * y$2 = x$2 * y$1 [hyp2];
            take y$3 / x$3;
          qed by (ASM_SIMP_TAC [COMPLEX_BALANCE_DIV_MUL] THEN ASM_MESON_TAC [COMPLEX_MUL_AC]), case_hyp, case_hyp2, case_hyp4, hyp2;
        end;
        suppose ~(x$2 = Cx (&0)) [case_hyp5];
          assume x$2 * y$3 = x$3 * y$2 /\ x$3 * y$1 = x$1 * y$3 /\ x$1 * y$2 = x$2 * y$1 [hyp3];
          take y$2 / x$2;
        qed by (ASM_SIMP_TAC [COMPLEX_BALANCE_DIV_MUL] THEN ASM_MESON_TAC [COMPLEX_MUL_AC]), case_hyp, case_hyp5, hyp3;
      end;
      suppose ~(x$1 = Cx (&0)) [case_hyp6];
        assume x$2 * y$3 = x$3 * y$2 /\ x$3 * y$1 = x$1 * y$3 /\ x$1 * y$2 = x$2 * y$1 [hyp4];
        take y$1 / x$1;
      qed by (ASM_SIMP_TAC [COMPLEX_BALANCE_DIV_MUL] THEN ASM_MESON_TAC [COMPLEX_MUL_AC]), case_hyp6, hyp4;
    end;
    (exists a.
         y$1 = a * x$1 /\ y$2 = a * x$2 /\ y$3 = a * x$3 \/
         x$1 = a * y$1 /\ x$2 = a * y$2 /\ x$3 = a * y$3)
    ==> x$2 * y$3 = x$3 * y$2 /\
        x$3 * y$1 = x$1 * y$3 /\
        x$1 * y$2 = x$2 * y$1 [backward] by SIMPLE_COMPLEX_ARITH_TAC;
  qed by EQ_TAC, forward, backward;
qed by REWRITE_TAC
  [ccross;
  collinear_cvectors;
  CART_EQ3;
  VECTOR_3;
  CVECTOR_ZERO_COMPONENT;
  COMPLEX_SUB_0;
  CVECTOR_MUL_COMPONENT], sufficient;
|miz}));;

let CVECTOR_MUL_INV = Miz3_inline.prove
  (`!a x y:complex^N. ~(a = Cx(&0)) /\ x = a % y ==> y = inv a % x`,
  ("@binding:Multivariate/cvectors.ml:1695:4:CVECTOR_MUL_INV:0", {miz|!a (x:real^2^N) y. (~(a = Cx (&0)) /\ x = a % y ==> y = inv a % x)
proof
  let a be real^2;
  let x y be real^2^N;
  assume ~(a = Cx (&0)) /\ x = a % y [hyp];
qed by ASM_SIMP_TAC
  [CVECTOR_MUL_ASSOC;
  MESON [] `(p\/q) <=> (~p ==> q)`;
  COMPLEX_MUL_LINV;
  CVECTOR_MUL_ID], hyp;
|miz}));;

let CVECTOR_MUL_INV2 = Miz3_inline.prove
  (`!a x y:complex^N. ~(x = cvector_zero) /\ x = a % y ==> y = inv a % x`,
  ("@binding:Multivariate/cvectors.ml:1700:4:CVECTOR_MUL_INV2:0", {miz|!a (x:real^2^N) y. (~(x = cvector_zero) /\ x = a % y ==> y = inv a % x)
proof
  let a be real^2;
  let x y be real^2^N;
  assume ~(x = cvector_zero) /\ x = a % y [hyp];
  cases;
  suppose a = Cx (&0) [case_hyp];
  qed by ASM_MESON_TAC [CVECTOR_MUL_LZERO; CVECTOR_MUL_INV], hyp, case_hyp;
  suppose ~(a = Cx (&0)) [case_hyp2];
  qed by ASM_MESON_TAC [CVECTOR_MUL_LZERO; CVECTOR_MUL_INV], hyp, case_hyp2;
end;
|miz}));;



let COLLINEAR_CVECTORS_VECTOR_TO_CVECTOR = Miz3_inline.prove(
  `!x y:real^N.
    collinear_cvectors (vector_to_cvector x) (vector_to_cvector y)
      <=> collinear {vec 0,x,y}`,
  ("@binding:Multivariate/cvectors.ml:1707:4:COLLINEAR_CVECTORS_VECTOR_TO_CVECTOR:0", {miz|!(x:real^N) y. (collinear_cvectors (vector_to_cvector x) (vector_to_cvector y) <=>
collinear {vec 0, x, y})
proof
  now [branch]
    let a be real^2;
    let y x be real^N;
    assume vector_to_cvector y = a % vector_to_cvector x [hyp];
    thus x = vec 0 \/ (exists c. y = c % x)
    proof
      (forall i.
           1 <= i /\ i <= dimindex (:N)
           ==> y$i = Re a * x$i /\ Im (Cx (y$i)) = Im (a * Cx (x$i)))
      ==> (forall i.
               1 <= i /\ i <= dimindex (:N) ==> x$i = (vec :num->real^N) 0$i) \/
          (exists c.
               forall i. 1 <= i /\ i <= dimindex (:N) ==> y$i = c * x$i) [sufficient4]
      proof
        assume forall i.
            1 <= i /\ i <= dimindex (:N)
            ==> y$i = Re a * x$i /\ Im (Cx (y$i)) = Im (a * Cx (x$i)) [hyp2];
        exists c. forall i. 1 <= i /\ i <= dimindex (:N) ==> y$i = c * x$i [sufficient5]
        proof
          take Re a;
        qed by ASM_SIMP_TAC [], hyp2;
      qed by DISJ2_TAC, hyp2, sufficient5;
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(i :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((<=) :num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (i :num)))
             ((((<=) :num->num->bool) (i :num))
              ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
           ((((=) :real^2->real^2->bool)
             (((($) :real^2^N->num->real^2)
               ((vector_to_cvector :real^N->real^2^N) (y :real^N))) (i :num)))
            (((($) :real^2^N->num->real^2)
              (((cvector_mul :real^2->real^2^N->real^2^N) (a :real^2))
               ((vector_to_cvector :real^N->real^2^N) (x :real^N))))
             (i :num)))))))
       ((((\/) :bool->bool->bool)
         (((!) :(num->bool)->bool)
          (\(i :num).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((<=) :num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                (i :num)))
              ((((<=) :num->num->bool) (i :num))
               ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
            ((((=) :real->real->bool)
              (((($) :real^N->num->real) (x :real^N)) (i :num)))
             (((($) :real^N->num->real)
               ((vec :num->real^N) ((NUMERAL :num->num) (_0 :num))))
              (i :num)))))))
        (((?) :(real->bool)->bool)
         (\(c :real).
          (((!) :(num->bool)->bool)
           (\(i :num).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((<=) :num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (i :num)))
               ((((<=) :num->num->bool) (i :num))
                ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
             ((((=) :real->real->bool)
               (((($) :real^N->num->real) (y :real^N)) (i :num)))
              (((($) :real^N->num->real)
                ((((%) :real->real^N->real^N) (c :real)) (x :real^N)))
               (i :num)))))))))) [sufficient3] by REWRITE_TAC
        [CVECTOR_MUL_COMPONENT;
        VECTOR_TO_CVECTOR_COMPONENT;
        VECTOR_MUL_COMPONENT;
        COMPLEX_EQ;
        RE_CX;
        RE_MUL_CX], sufficient4;
      vector_to_cvector y = a % vector_to_cvector x
      ==> x = vec 0 \/ (exists c. y = c % x) [sufficient2] by ONCE_REWRITE_TAC [CART_EQ], sufficient3;
    qed by MATCH_MP_TAC, sufficient2, hyp;
  end;
  now [branch2]
    let a be real^2;
    let y x be real^N;
    assume vector_to_cvector x = a % vector_to_cvector y [hyp3];
    thus x = vec 0 \/ (exists c. y = c % x)
    proof
      ~(vector_to_cvector x = cvector_zero) ==> (exists c. y = c % x) [sufficient7]
      proof
        assume ~(vector_to_cvector x = cvector_zero) [hyp4];
        vector_to_cvector y = inv a % vector_to_cvector x [fact] by (SUBGOAL_TAC ""
          `vector_to_cvector (y:real^N) =
              inv a % vector_to_cvector x`
          [ASM_MESON_TAC [CVECTOR_MUL_INV2]] THEN FIRST_ASSUM ACCEPT_TAC), hyp3, hyp4;
        (forall i.
             1 <= i /\ i <= dimindex (:N)
             ==> y$i = Re (inv a) * x$i /\
                 Im (Cx (y$i)) = Im (inv a * Cx (x$i)))
        ==> (exists c.
                 forall i. 1 <= i /\ i <= dimindex (:N) ==> y$i = c * x$i) [sufficient10]
        proof
          assume forall i.
              1 <= i /\ i <= dimindex (:N)
              ==> y$i = Re (inv a) * x$i /\ Im (Cx (y$i)) = Im (inv a * Cx (x$i)) [hyp5];
          take Re (inv a);
        qed by ASM_SIMP_TAC [], hyp5;
        (forall i.
             1 <= i /\ i <= dimindex (:N)
             ==> vector_to_cvector y$i = (inv a % vector_to_cvector x)$i)
        ==> (exists c.
                 forall i. 1 <= i /\ i <= dimindex (:N) ==> y$i = (c % x)$i) [sufficient9] by REWRITE_TAC
          [CVECTOR_MUL_COMPONENT;
          VECTOR_TO_CVECTOR_COMPONENT;
          VECTOR_MUL_COMPONENT;
          COMPLEX_EQ;
          RE_CX;
          RE_MUL_CX], sufficient10;
        vector_to_cvector y = inv a % vector_to_cvector x
        ==> (exists c. y = c % x) [sufficient8] by ONCE_REWRITE_TAC [CART_EQ], sufficient9;
      qed by MATCH_MP_TAC, sufficient8, fact;
      ~(x = vec 0) ==> (exists c. y = c % x) [sufficient6] by REWRITE_TAC [GSYM VECTOR_TO_CVECTOR_ZERO_EQ], sufficient7;
    qed by REWRITE_TAC [MESON [] `(p\/q) <=> (~p ==> q)`], sufficient6;
  end;
  now [branch3]
    let x y be real^N;
    assume x = vec 0 [hyp6];
    thus exists a.
        vector_to_cvector y = a % vector_to_cvector x \/
        vector_to_cvector x = a % vector_to_cvector y
    proof
      take Cx (&0);
    qed by ASM_REWRITE_TAC [VECTOR_TO_CVECTOR_ZERO; CVECTOR_MUL_LZERO], hyp6;
  end;
  now [branch4]
    let c be real;
    let x y be real^N;
    assume y = c % x [hyp7];
    thus exists a.
        vector_to_cvector y = a % vector_to_cvector x \/
        vector_to_cvector x = a % vector_to_cvector y
    proof
      exists a.
          Cx c % vector_to_cvector x = a % vector_to_cvector x \/
          vector_to_cvector x = a % Cx c % vector_to_cvector x [sufficient11]
      proof
        take Cx c;
      qed by REWRITE_TAC [];
    qed by ASM_REWRITE_TAC [VECTOR_TO_CVECTOR_MUL], hyp7, sufficient11;
  end;
  forall x (y :real^N).
      (exists a.
           vector_to_cvector (y :real^N) = a % vector_to_cvector x \/
           vector_to_cvector x = a % vector_to_cvector (y :real^N)) <=>
      x = vec 0 \/ (exists c. (y :real^N) = c % x) [sufficient] by REPEAT (orelse_ STRIP_TAC EQ_TAC), branch, branch2, branch3, branch4;
qed by REWRITE_TAC [COLLINEAR_LEMMA_ALT; collinear_cvectors], sufficient;
|miz}));;


(* ========================================================================= *)
(* ORTHOGONALITY                                                             *)
(* ========================================================================= *)

let corthogonal = new_definition
  `corthogonal (x:complex^N) y <=> x cdot y = Cx(&0)`;;

let CORTHOGONAL_SYM = Miz3_inline.prove(
  `!x y:complex^N. corthogonal x y <=> corthogonal y x`,
  ("@binding:Multivariate/cvectors.ml:1741:4:CORTHOGONAL_SYM:0", {miz|!(x:real^2^N) y. (corthogonal x y <=> corthogonal y x) by MESON_TAC [corthogonal; CDOT_SYM; CNJ_ZERO];
|miz}));;

let CORTHOGONAL_0 = Miz3_inline.prove(
  `!x:complex^N. corthogonal cvector_zero x /\ corthogonal x cvector_zero`,
  ("@binding:Multivariate/cvectors.ml:1745:4:CORTHOGONAL_0:0", {miz|!(x:real^2^N). (corthogonal cvector_zero x /\ corthogonal x cvector_zero) by REWRITE_TAC [corthogonal; CDOT_LZERO; CDOT_RZERO];
|miz}));;

let [CORTHOGONAL_LZERO;CORTHOGONAL_RZERO] = [(Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:1749:5:CORTHOGONAL_LZERO:0" {miz|!(x:real^2^N).
    (corthogonal:real^2^N->real^2^N->bool) (cvector_zero:real^2^N)
    (x:real^2^N) [1] by exec_tactic "ACCEPT_TAC (List.nth (GCONJUNCTS CORTHOGONAL_0) 0)";
|miz});(Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:1749:23:CORTHOGONAL_RZERO:0" {miz|!(x:real^2^N).
    (corthogonal:real^2^N->real^2^N->bool) (x:real^2^N)
    (cvector_zero:real^2^N) [1] by exec_tactic "ACCEPT_TAC (List.nth (GCONJUNCTS CORTHOGONAL_0) 1)";
|miz})];;

let CORTHOGONAL_COLLINEAR_CVECTORS = Miz3_inline.prove
  (`!x y:complex^N.
    collinear_cvectors x y /\ ~(x=cvector_zero) /\ ~(y=cvector_zero)
      ==> ~(corthogonal x y)`,
  ("@binding:Multivariate/cvectors.ml:1751:4:CORTHOGONAL_COLLINEAR_CVECTORS:0", {miz|!(x:real^2^N) (y:real^2^N).
    (collinear_cvectors:real^2^N->real^2^N->bool) (x:real^2^N)
    (y:real^2^N) /\
    ~((x:real^2^N) = (cvector_zero:real^2^N)) /\
    ~((y:real^2^N) = (cvector_zero:real^2^N))
    ==> ~(corthogonal:real^2^N->real^2^N->bool) (x:real^2^N)
         (y:real^2^N) [1]
proof
  !(y:real^2^N) (x:real^2^N) (a:real^2).
      (x:real^2^N) cdot (y:real^2^N) =
      (Cx:real->real^2) ((real_of_num:num->real)0)
      ==> ~((y:real^2^N) = (cvector_zero:real^2^N))
      ==> ~((x:real^2^N) = (cvector_zero:real^2^N))
      ==> (y:real^2^N) =
          (cvector_mul:real^2->real^2^N->real^2^N) (a:real^2)
          (x:real^2^N)
      ==> (F:bool) [2]
  proof
    let y x be real^2^N;
    let a be real^2;
    assume (x:real^2^N) cdot (y:real^2^N) =
           (Cx:real->real^2) ((real_of_num:num->real)0) [3];
    assume ~((y:real^2^N) = (cvector_zero:real^2^N)) [4];
    assume ~((x:real^2^N) = (cvector_zero:real^2^N)) [5];
    assume (y:real^2^N) =
           (cvector_mul:real^2->real^2^N->real^2^N) (a:real^2)
           (x:real^2^N) [6];
    ~((a:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0)) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [CVECTOR_MUL_LZERO]),6,5,4;
    (x:real^2^N) cdot (y:real^2^N) = (Cx:real->real^2) ((real_of_num:num->real)0)
    ==> (F:bool) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC
  [CDOT_RMUL; CDOT_LMUL; COMPLEX_ENTIRE; GSYM cnorm2; CDOT_EQ_0; CNJ_EQ_0]),6,5,4,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,8;
  !(x:real^2^N) (y:real^2^N) (a:real^2).
      (x:real^2^N) cdot (y:real^2^N) =
      (Cx:real->real^2) ((real_of_num:num->real)0)
      ==> ~((y:real^2^N) = (cvector_zero:real^2^N))
      ==> ~((x:real^2^N) = (cvector_zero:real^2^N))
      ==> (x:real^2^N) =
          (cvector_mul:real^2->real^2^N->real^2^N) (a:real^2)
          (y:real^2^N)
      ==> (F:bool) [9]
  proof
    let x y be real^2^N;
    let a be real^2;
    assume (x:real^2^N) cdot (y:real^2^N) =
           (Cx:real->real^2) ((real_of_num:num->real)0) [10];
    assume ~((y:real^2^N) = (cvector_zero:real^2^N)) [11];
    assume ~((x:real^2^N) = (cvector_zero:real^2^N)) [12];
    assume (x:real^2^N) =
           (cvector_mul:real^2->real^2^N->real^2^N) (a:real^2)
           (y:real^2^N) [13];
    ~((a:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0)) [14]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [CVECTOR_MUL_LZERO]),13,12,11;
    (x:real^2^N) cdot (y:real^2^N) = (Cx:real->real^2) ((real_of_num:num->real)0)
    ==> (F:bool) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC
  [CDOT_RMUL; CDOT_LMUL; COMPLEX_ENTIRE; GSYM cnorm2; CDOT_EQ_0; CNJ_EQ_0]),13,12,11,14;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),13,12,11,10,15;
  !(x:real^2^N) (y:real^2^N).
      (?(a:real^2).
           (y:real^2^N) =
           (cvector_mul:real^2->real^2^N->real^2^N) (a:real^2)
           (x:real^2^N) \/
           (x:real^2^N) =
           (cvector_mul:real^2->real^2^N->real^2^N) (a:real^2)
           (y:real^2^N)) /\
      ~((x:real^2^N) = (cvector_zero:real^2^N)) /\
      ~((y:real^2^N) = (cvector_zero:real^2^N))
      ==> ~((x:real^2^N) cdot (y:real^2^N) =
            (Cx:real->real^2) ((real_of_num:num->real)0)) [16]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,9;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [collinear_cvectors; corthogonal]),16;
|miz}));;

let CORTHOGONAL_MUL_CLAUSES = Miz3_inline.prove
  (`!x y a.
    (corthogonal x y ==> corthogonal x (a%y))
    /\ (corthogonal x y \/ a = Cx(&0) <=> corthogonal x (a%y))
    /\ (corthogonal x y ==> corthogonal (a%x) y)
    /\ (corthogonal x y \/ a = Cx(&0) <=> corthogonal (a%x) y)`,
  ("@binding:Multivariate/cvectors.ml:1761:4:CORTHOGONAL_MUL_CLAUSES:0", {miz|!(x:real^2^?928465) y a. ((corthogonal x y ==> corthogonal x (a % y)) /\
(corthogonal x y \/ a = Cx (&0) <=> corthogonal x (a % y)) /\
(corthogonal x y ==> corthogonal (a % x) y) /\
(corthogonal x y \/ a = Cx (&0) <=> corthogonal (a % x) y)) by (SIMP_TAC [corthogonal; CDOT_RMUL; CDOT_LMUL; COMPLEX_ENTIRE; CNJ_EQ_0] THEN MESON_TAC []);
|miz}));;

let [CORTHOGONAL_RMUL;CORTHOGONAL_RMUL_EQ;CORTHOGONAL_LMUL;
  CORTHOGONAL_LMUL_EQ] = [(Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:1770:5:CORTHOGONAL_RMUL:0" {miz|!(x:real^2^?928465) (a:real^2) (y:real^2^?928465).
    (corthogonal:real^2^?928465->real^2^?928465->bool)
    (x:real^2^?928465)
    (y:real^2^?928465)
    ==> (corthogonal:real^2^?928465->real^2^?928465->bool)
        (x:real^2^?928465)
        ((cvector_mul:real^2->real^2^?928465->real^2^?928465)
         (a:real^2)
        (y:real^2^?928465)) [1] by exec_tactic "MIZ3_HOL_RULE (List.nth (GCONJUNCTS CORTHOGONAL_MUL_CLAUSES) 0)";
|miz});(Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:1770:22:CORTHOGONAL_RMUL_EQ:0" {miz|!(x:real^2^?928465) (a:real^2) (y:real^2^?928465).
    ((corthogonal:real^2^?928465->real^2^?928465->bool)
     (x:real^2^?928465)
     (y:real^2^?928465) \/
     (a:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0)) =
    (corthogonal:real^2^?928465->real^2^?928465->bool)
    (x:real^2^?928465)
    ((cvector_mul:real^2->real^2^?928465->real^2^?928465) (a:real^2)
    (y:real^2^?928465)) [1] by exec_tactic "MIZ3_HOL_RULE (List.nth (GCONJUNCTS CORTHOGONAL_MUL_CLAUSES) 1)";
|miz});(Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:1770:42:CORTHOGONAL_LMUL:0" {miz|!(a:real^2) (x:real^2^?928465) (y:real^2^?928465).
    (corthogonal:real^2^?928465->real^2^?928465->bool)
    (x:real^2^?928465)
    (y:real^2^?928465)
    ==> (corthogonal:real^2^?928465->real^2^?928465->bool)
        ((cvector_mul:real^2->real^2^?928465->real^2^?928465)
         (a:real^2)
        (x:real^2^?928465))
        (y:real^2^?928465) [1] by exec_tactic "MIZ3_HOL_RULE (List.nth (GCONJUNCTS CORTHOGONAL_MUL_CLAUSES) 2)";
|miz});(Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:1771:2:CORTHOGONAL_LMUL_EQ:0" {miz|!(a:real^2) (x:real^2^?928465) (y:real^2^?928465).
    ((corthogonal:real^2^?928465->real^2^?928465->bool)
     (x:real^2^?928465)
     (y:real^2^?928465) \/
     (a:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0)) =
    (corthogonal:real^2^?928465->real^2^?928465->bool)
    ((cvector_mul:real^2->real^2^?928465->real^2^?928465) (a:real^2)
    (x:real^2^?928465))
    (y:real^2^?928465) [1] by exec_tactic "MIZ3_HOL_RULE (List.nth (GCONJUNCTS CORTHOGONAL_MUL_CLAUSES) 3)";
|miz})];;

let CORTHOGONAL_LRMUL_CLAUSES = Miz3_inline.prove
  (`!x y a b.
    (corthogonal x y ==> corthogonal (a%x) (b%y))
    /\ (corthogonal x y \/ a = Cx(&0) \/ b = Cx(&0)
      <=> corthogonal (a%x) (b%y))`,
  ("@binding:Multivariate/cvectors.ml:1773:4:CORTHOGONAL_LRMUL_CLAUSES:0", {miz|!(x:real^2^?928548) y a b. ((corthogonal x y ==> corthogonal (a % x) (b % y)) /\
(corthogonal x y \/ a = Cx (&0) \/ b = Cx (&0) <=>
 corthogonal (a % x) (b % y))) by MESON_TAC [CORTHOGONAL_MUL_CLAUSES];
|miz}));;

let [CORTHOGONAL_LRMUL;CORTHOGONAL_LRMUL_EQ] =
  [(Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:1780:5:CORTHOGONAL_LRMUL:0" {miz|!(a:real^2) (x:real^2^?928548) (b:real^2) (y:real^2^?928548).
    (corthogonal:real^2^?928548->real^2^?928548->bool)
    (x:real^2^?928548)
    (y:real^2^?928548)
    ==> (corthogonal:real^2^?928548->real^2^?928548->bool)
        ((cvector_mul:real^2->real^2^?928548->real^2^?928548)
         (a:real^2)
        (x:real^2^?928548))
        ((cvector_mul:real^2->real^2^?928548->real^2^?928548)
         (b:real^2)
        (y:real^2^?928548)) [1] by exec_tactic "MIZ3_HOL_RULE (List.nth (GCONJUNCTS CORTHOGONAL_LRMUL_CLAUSES) 0)";
|miz});(Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:1780:23:CORTHOGONAL_LRMUL_EQ:0" {miz|!(a:real^2) (x:real^2^?928548) (b:real^2) (y:real^2^?928548).
    ((corthogonal:real^2^?928548->real^2^?928548->bool)
     (x:real^2^?928548)
     (y:real^2^?928548) \/
     (a:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0) \/
     (b:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0)) =
    (corthogonal:real^2^?928548->real^2^?928548->bool)
    ((cvector_mul:real^2->real^2^?928548->real^2^?928548) (a:real^2)
    (x:real^2^?928548))
    ((cvector_mul:real^2->real^2^?928548->real^2^?928548) (b:real^2)
    (y:real^2^?928548)) [1] by exec_tactic "MIZ3_HOL_RULE (List.nth (GCONJUNCTS CORTHOGONAL_LRMUL_CLAUSES) 1)";
|miz})];;

let CORTHOGONAL_REAL_CLAUSES = Miz3_inline.prove
  (`!r c.
    (corthogonal c (vector_to_cvector r)
      <=> orthogonal (cvector_re c) r /\ orthogonal (cvector_im c) r)
    /\ (corthogonal (vector_to_cvector r) c
      <=> orthogonal r (cvector_re c) /\ orthogonal r (cvector_im c))`,
  ("@binding:Multivariate/cvectors.ml:1783:4:CORTHOGONAL_REAL_CLAUSES:0", {miz|!(r:real^?928605) c. ((corthogonal c (vector_to_cvector r) <=>
 orthogonal (cvector_re c) r /\ orthogonal (cvector_im c) r) /\
(corthogonal (vector_to_cvector r) c <=>
 orthogonal r (cvector_re c) /\ orthogonal r (cvector_im c)))
proof
  forall r (c :real^2^?928605).
      (cvector_re (c :real^2^?928605) dot r +
       Re (ii * Cx (cvector_im (c :real^2^?928605) dot r)) =
       &0 /\
       &0 + Im (ii * Cx (cvector_im (c :real^2^?928605) dot r)) = &0 <=>
       cvector_re (c :real^2^?928605) dot r = &0 /\
       cvector_im (c :real^2^?928605) dot r = &0) /\
      (r dot cvector_re (c :real^2^?928605) -
       Re (ii * Cx (r dot cvector_im (c :real^2^?928605))) =
       &0 /\
       &0 - Im (ii * Cx (r dot cvector_im (c :real^2^?928605))) = &0 <=>
       r dot cvector_re (c :real^2^?928605) = &0 /\
       r dot cvector_im (c :real^2^?928605) = &0) [sufficient] by (REWRITE_TAC [RE_DEF; CX_DEF; IM_DEF; complex; complex_mul; VECTOR_2; ii] THEN CONV_TAC REAL_FIELD);
qed by REWRITE_TAC
  [corthogonal;
  orthogonal;
  CDOT_LREAL;
  CDOT_RREAL;
  COMPLEX_SUB_0;
  COMPLEX_EQ;
  RE_CX;
  IM_CX;
  RE_SUB;
  IM_SUB;
  RE_ADD;
  IM_ADD], sufficient;
|miz}));;

let [CORTHOGONAL_RREAL;CORTHOGONAL_LREAL] =
  [(Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:1794:5:CORTHOGONAL_RREAL:0" {miz|!(c:real^2^?928605) (r:real^?928605).
    (corthogonal:real^2^?928605->real^2^?928605->bool)
    (c:real^2^?928605)
    ((vector_to_cvector:real^?928605->real^2^?928605) (r:real^?928605)) =
    ((orthogonal:real^?928605->real^?928605->bool)
     ((cvector_re:real^2^?928605->real^?928605) (c:real^2^?928605))
     (r:real^?928605) /\
     (orthogonal:real^?928605->real^?928605->bool)
     ((cvector_im:real^2^?928605->real^?928605) (c:real^2^?928605))
     (r:real^?928605)) [1] by exec_tactic "MIZ3_HOL_RULE (List.nth (GCONJUNCTS CORTHOGONAL_REAL_CLAUSES) 0)";
|miz});(Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:1794:23:CORTHOGONAL_LREAL:0" {miz|!(r:real^?928605) (c:real^2^?928605).
    (corthogonal:real^2^?928605->real^2^?928605->bool)
    ((vector_to_cvector:real^?928605->real^2^?928605) (r:real^?928605))
    (c:real^2^?928605) =
    ((orthogonal:real^?928605->real^?928605->bool) (r:real^?928605)
     ((cvector_re:real^2^?928605->real^?928605) (c:real^2^?928605)) /\
     (orthogonal:real^?928605->real^?928605->bool) (r:real^?928605)
     ((cvector_im:real^2^?928605->real^?928605) (c:real^2^?928605))) [1] by exec_tactic "MIZ3_HOL_RULE (List.nth (GCONJUNCTS CORTHOGONAL_REAL_CLAUSES) 1)";
|miz})];;

let CORTHOGONAL_UNIT = Miz3_inline.prove
  (`!x y:complex^N.
    (corthogonal x (cunit y) <=> corthogonal x y)
    /\ (corthogonal (cunit x) y <=> corthogonal x y)`,
  ("@binding:Multivariate/cvectors.ml:1797:4:CORTHOGONAL_UNIT:0", {miz|!(x:real^2^N) y. ((corthogonal x (cunit y) <=> corthogonal x y) /\
(corthogonal (cunit x) y <=> corthogonal x y)) by (REWRITE_TAC
  [cunit; GSYM CORTHOGONAL_MUL_CLAUSES; COMPLEX_INV_EQ_0; CX_INJ; CNORM_EQ_0] THEN MESON_TAC [CORTHOGONAL_0]);
|miz}));;

let [CORTHOGONAL_RUNIT;CORTHOGONAL_LUNIT] = [(Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:1805:5:CORTHOGONAL_RUNIT:0" {miz|!(x:real^2^N) (y:real^2^N).
    (corthogonal:real^2^N->real^2^N->bool) (x:real^2^N)
    ((cunit:real^2^N->real^2^N) (y:real^2^N)) =
    (corthogonal:real^2^N->real^2^N->bool) (x:real^2^N) (y:real^2^N) [1] by exec_tactic "ACCEPT_TAC (List.nth (GCONJUNCTS CORTHOGONAL_UNIT) 0)";
|miz});(Miz3_inline.theorem "@binding:Multivariate/cvectors.ml:1805:23:CORTHOGONAL_LUNIT:0" {miz|!(x:real^2^N) (y:real^2^N).
    (corthogonal:real^2^N->real^2^N->bool)
    ((cunit:real^2^N->real^2^N) (x:real^2^N))
    (y:real^2^N) =
    (corthogonal:real^2^N->real^2^N->bool) (x:real^2^N) (y:real^2^N) [1] by exec_tactic "ACCEPT_TAC (List.nth (GCONJUNCTS CORTHOGONAL_UNIT) 1)";
|miz})];;

let CORTHOGONAL_PROJECTION = Miz3_inline.prove(
  `!x y:complex^N. corthogonal (x - (x cdot cunit y) % cunit y) y`,
  ("@binding:Multivariate/cvectors.ml:1807:4:CORTHOGONAL_PROJECTION:0", {miz|!(x:real^2^N) y. (corthogonal (x - (x cdot cunit y) % cunit y) y)
proof
  let x y be real^2^N;
  cases;
  suppose y = cvector_zero [case_hyp];
  qed by ASM_REWRITE_TAC [corthogonal; CDOT_RZERO], case_hyp;
  suppose ~(y = cvector_zero) [case_hyp2];
    x cdot y - (x cdot y) * (y cdot y) * inv (y cdot y) = Cx (&0) [sufficient4] by ASM_SIMP_TAC [CDOT_EQ_0; COMPLEX_MUL_RINV; COMPLEX_MUL_RID; COMPLEX_SUB_REFL], case_hyp2;
    x cdot y - (x cdot y) * (y cdot y) * inv (Cx (sqrt (cnorm2 y)) pow 2) =
    Cx (&0) [sufficient3] by SIMP_TAC
      [CNORM2_POS; CX_SQRT; cnorm2; REAL_CDOT_SELF; REAL_OF_COMPLEX; CSQRT], case_hyp2, sufficient4;
    x cdot y -
    (inv (Cx (norm y)) * (x cdot y)) * inv (Cx (norm y)) * (y cdot y) =
    Cx (&0) [sufficient2] by REWRITE_TAC
      [COMPLEX_MUL_AC;
      GSYM COMPLEX_INV_MUL;
      GSYM COMPLEX_POW_2;
      cnorm;
      o_DEF;
      CSQRT], sufficient3;
    (x - (x cdot cunit y) % cunit y) cdot y = Cx (&0) [sufficient] by REWRITE_TAC
      [CDOT_LSUB;
      cunit;
      CVECTOR_MUL_ASSOC;
      GSYM cnorm2;
      CDOT_LMUL;
      CDOT_RMUL;
      REWRITE_RULE [REAL_CNJ] (MATCH_MP REAL_INV (SPEC_ALL REAL_CX))], sufficient2;
  qed by ASM_REWRITE_TAC [corthogonal; CDOT_RZERO], case_hyp2, sufficient;
end;
|miz}));;

let CDOT_PYTHAGOREAN = Miz3_inline.prove
  (`!x y:complex^N. corthogonal x y ==> cnorm2 (x+y) = cnorm2 x + cnorm2 y`,
  ("@binding:Multivariate/cvectors.ml:1819:4:CDOT_PYTHAGOREAN:0", {miz|!(x:real^2^N) y. (corthogonal x y ==> cnorm2 (x + y) = cnorm2 x + cnorm2 y) by SIMP_TAC
  [corthogonal;
  cnorm2;
  CDOT_LADD;
  CDOT_RADD;
  COMPLEX_ADD_RID;
  COMPLEX_ADD_LID;
  REAL_OF_COMPLEX_ADD;
  REAL_CDOT_SELF;
  MESON [CDOT_SYM; CNJ_ZERO]
    `x cdot y = Cx (&0) ==> y cdot x = Cx(&0)`];
|miz}));;

let CDOT_CAUCHY_SCHWARZ_POW_2 = Miz3_inline.prove
  (`!x y:complex^N. norm (x cdot y) pow 2 <= cnorm2 x * cnorm2 y`,
  ("@binding:Multivariate/cvectors.ml:1825:4:CDOT_CAUCHY_SCHWARZ_POW_2:0", {miz|!(x:real^2^N) y. (norm (x cdot y) pow 2 <= cnorm2 x * cnorm2 y)
proof
  let x y be real^2^N;
  cases;
  suppose y = cvector_zero [case_hyp];
  qed by ASM_REWRITE_TAC
    [CNORM2_CVECTOR_ZERO;
    CDOT_RZERO;
    COMPLEX_NORM_0;
    REAL_POW_2;
    REAL_MUL_RZERO;
    REAL_OF_COMPLEX_CX;
    REAL_LE_REFL], case_hyp;
  suppose ~(y = cvector_zero) [case_hyp2];
    norm (x cdot y) * norm (x cdot y) <=
    real_of_complex
    (Cx (cnorm2 y * cnorm2 (x - ((x cdot y) * inv (y cdot y)) % y)) +
     Cx (norm (x cdot y) pow 2 * cnorm2 y * inv (cnorm2 y))) [sufficient11] by ASM_SIMP_TAC
      [REAL_MUL_RINV;
      CNORM2_EQ_0;
      REAL_MUL_RID;
      GSYM CX_ADD;
      REAL_OF_COMPLEX_CX;
      GSYM REAL_POW_2;
      REAL_LE_ADDL;
      REAL_LE_MUL;
      CNORM2_POS], case_hyp2;
    norm (x cdot y) * norm (x cdot y) <=
    real_of_complex
    (Cx (real_of_complex (y cdot y)) *
     Cx
     (real_of_complex
     ((x - ((x cdot y) * inv (y cdot y)) % y) cdot
      (x - ((x cdot y) * inv (y cdot y)) % y))) +
     Cx (norm (x cdot y)) pow 2 *
     Cx (real_of_complex (y cdot y)) *
     inv
     (csqrt (Cx (real_of_complex (y cdot y))) *
      csqrt (Cx (real_of_complex (y cdot y))))) [sufficient10] by SIMP_TAC
      [GSYM cnorm2;
      GSYM CX_SQRT;
      CNORM2_POS;
      GSYM CX_MUL;
      GSYM COMPLEX_POW_2;
      GSYM CX_POW;
      SQRT_POW_2;
      GSYM CX_INV], case_hyp2, sufficient11;
    norm (x cdot y) * norm (x cdot y) <=
    real_of_complex
    ((y cdot y) *
     ((x - ((x cdot y) * inv (y cdot y)) % y) cdot
      (x - ((x cdot y) * inv (y cdot y)) % y)) +
     Cx (norm (x cdot y)) pow 2 *
     (y cdot y) *
     inv (csqrt (y cdot y) * csqrt (y cdot y))) [sufficient9] by ONCE_REWRITE_TAC [GSYM (MATCH_MP REAL_OF_COMPLEX (SPEC_ALL REAL_CDOT_SELF))], sufficient10;
    norm (x cdot y) * norm (x cdot y) <=
    real_of_complex
    ((y cdot y) *
     ((x - ((x cdot y) * inv (y cdot y)) % y) cdot
      (x - ((x cdot y) * inv (y cdot y)) % y)) +
     ((x cdot y) * cnj (x cdot y)) *
     ((y cdot y) * inv (y cdot y)) *
     (y cdot y) *
     inv (csqrt (y cdot y)) *
     inv (csqrt (y cdot y))) [sufficient8] by ASM_SIMP_TAC
      [CDOT_EQ_0;
      COMPLEX_MUL_RINV;
      COMPLEX_MUL_LID;
      COMPLEX_MUL_CNJ;
      GSYM COMPLEX_INV_MUL], case_hyp2, sufficient9;
    norm (x cdot y) * norm (x cdot y) <=
    real_of_complex
    ((y cdot y) *
     ((x - ((x cdot y) * inv (y cdot y)) % y) cdot
      (x - ((x cdot y) * inv (y cdot y)) % y)) +
     (y cdot y) *
     (((x cdot y) * inv (y cdot y)) * (y cdot y)) *
     (cnj (x cdot y) * inv (csqrt (y cdot y))) *
     inv (csqrt (y cdot y))) [sufficient7] by REWRITE_TAC
      [SIMPLE_COMPLEX_ARITH
         `x * ((y * inv x) * x) * (z * inv x') * inv x'
        = (y * z) * (x * inv x) * (x * inv x' * inv x'):complex`], sufficient8;
    norm (x cdot y) * norm (x cdot y) <=
    real_of_complex
    ((y cdot y) *
     ((x - ((x cdot y) * inv (Cx (sqrt (cnorm2 y)) pow 2)) % y) cdot
      (x - ((x cdot y) * inv (Cx (sqrt (cnorm2 y)) pow 2)) % y)) +
     (y cdot y) *
     (((x cdot y) * inv (Cx (sqrt (cnorm2 y)) pow 2)) * (y cdot y)) *
     (cnj (x cdot y) * inv (Cx (sqrt (cnorm2 y)))) *
     inv (Cx (sqrt (cnorm2 y)))) [sufficient6] by SIMP_TAC [CX_SQRT; CNORM2_POS; CSQRT; CX_CNORM2], case_hyp2, sufficient7;
    norm (x cdot y) * norm (x cdot y) <=
    real_of_complex
    (((x - (x cdot cunit y) % cunit y) cdot
      (x - (x cdot cunit y) % cunit y) +
      (x cdot cunit y) % cunit y cdot (x cdot cunit y) % cunit y) *
     (y cdot y)) [sufficient5] by REWRITE_TACS
      [cunit;
      CDOT_RMUL;
      CVECTOR_MUL_ASSOC;
      REWRITE_RULE [REAL_CNJ] (MATCH_MP REAL_INV (SPEC_ALL REAL_CX));
      COMPLEX_MUL_AC;
      GSYM COMPLEX_INV_MUL;
      GSYM COMPLEX_POW_2;
      cnorm;
      o_DEF;
      CSQRT;
      COMPLEX_ADD_LDISTRIB;
      cnorm2;
      CDOT_RMUL;
      CNJ_MUL;
      CDOT_LMUL;
      GSYM cnorm2;
      REWRITE_RULE [REAL_CNJ] (MATCH_MP REAL_INV (SPEC_ALL REAL_CX))], case_hyp2, sufficient6;
    norm (x cdot y) * norm (x cdot y) <=
    (cnorm2 (x - (x cdot cunit y) % cunit y) +
     cnorm2 ((x cdot cunit y) % cunit y)) *
    cnorm2 y [sufficient4] by SIMP_TAC
      [cnorm2;
      GSYM REAL_OF_COMPLEX_ADD;
      REAL_CDOT_SELF;
      REAL_ADD;
      GSYM REAL_OF_COMPLEX_MUL], case_hyp2, sufficient5;
    corthogonal (x - (x cdot cunit y) % cunit y)
    ((x cdot cunit y) % cunit y) /\
    norm (x cdot y) * norm (x cdot y) <=
    (cnorm2 (x - (x cdot cunit y) % cunit y) +
     cnorm2 ((x cdot cunit y) % cunit y)) *
    cnorm2 y [sufficient3] by REWRITE_TAC
      [GSYM CORTHOGONAL_MUL_CLAUSES; CORTHOGONAL_RUNIT; CORTHOGONAL_PROJECTION], sufficient4;
    norm (x cdot y) * norm (x cdot y) <=
    cnorm2 (x - (x cdot cunit y) % cunit y + (x cdot cunit y) % cunit y) *
    cnorm2 y [sufficient2] by MATCH_MP_TAC
      (GEN_ALL
         (MATCH_MP
            (MESON []
               `(!x y. P x y ==> f x y = (g x y:real))
        ==> P x y /\ a <= g x y * b ==> a <= f x y * b`)
            CDOT_PYTHAGOREAN)), sufficient3;
    norm (x cdot y) * norm (x cdot y) <= cnorm2 x * cnorm2 y [sufficient] by ONCE_REWRITE_TAC
      [MATCH_MP
         (MESON [CVECTOR_SUB_ADD]
            `(!x:complex^N y. p (x - f x y) y)
          ==> cnorm2 x * z = cnorm2 (x - f x y + f x y) * z`)
         CORTHOGONAL_PROJECTION], sufficient2;
  qed by ASM_REWRITE_TAC
    [CNORM2_CVECTOR_ZERO;
    CDOT_RZERO;
    COMPLEX_NORM_0;
    REAL_POW_2;
    REAL_MUL_RZERO;
    REAL_OF_COMPLEX_CX;
    REAL_LE_REFL], case_hyp2, sufficient;
end;
|miz}));;

let CDOT_CAUCHY_SCHWARZ = Miz3_inline.prove
  (`!x y:complex^N. norm (x cdot y) <= norm x * norm y`,
  ("@binding:Multivariate/cvectors.ml:1857:4:CDOT_CAUCHY_SCHWARZ:0", {miz|!(x:real^2^N) y. (norm (x cdot y) <= norm x * norm y)
proof
  let x y be real^2^N;
  &0 <= norm (x cdot y) /\
  &0 <= norm x * norm y /\
  norm (x cdot y) pow 2 <= (norm x * norm y) pow 2 [sufficient] by SIMP_TAC
    [NORM_POS_LE;
    CNORM_POS;
    REAL_LE_MUL;
    REAL_POW_MUL;
    CNORM_POW_2;
    CDOT_CAUCHY_SCHWARZ_POW_2];
qed by MATCH_MP_TAC
  (REWRITE_RULE [REAL_LE_SQUARE_ABS]
     (REAL_ARITH
        `&0 <= x /\ &0 <= y /\ abs x <= abs y ==> x <= y`)), sufficient;
|miz}));;

let CDOT_CAUCHY_SCHWARZ_POW_2_EQUAL = Miz3_inline.prove
  (`!x y:complex^N.
    norm (x cdot y) pow 2 = cnorm2 x * cnorm2 y <=> collinear_cvectors x y`,
  ("@binding:Multivariate/cvectors.ml:1864:4:CDOT_CAUCHY_SCHWARZ_POW_2_EQUAL:0", {miz|!(x:real^2^N) y. (norm (x cdot y) pow 2 = cnorm2 x * cnorm2 y <=> collinear_cvectors x y)
proof
  let x y be real^2^N;
  cases;
  suppose y = cvector_zero [case_hyp];
  qed by ASM_REWRITE_TAC
    [CNORM2_CVECTOR_ZERO;
    CDOT_RZERO;
    COMPLEX_NORM_0;
    REAL_POW_2;
    REAL_MUL_RZERO;
    REAL_OF_COMPLEX_CX;
    COLLINEAR_CVECTORS_0], case_hyp;
  suppose ~(y = cvector_zero) [case_hyp2];
    norm (x cdot y) * norm (x cdot y) = cnorm2 x * cnorm2 y
    ==> collinear_cvectors x y [forward]
    proof
      x = ((x cdot y) * inv (y cdot y)) % y
      ==> (exists a. y = a % x \/ x = a % y) [sufficient11] by MESON_TAC [], case_hyp2;
      norm (x cdot y) * norm (x cdot y) =
      real_of_complex
      (Cx (cnorm2 y * cnorm2 (x - ((x cdot y) * inv (y cdot y)) % y)) +
       ((x cdot y) * cnj (x cdot y)) *
       Cx ((cnorm2 y * inv (cnorm2 y)) * cnorm2 y * inv (cnorm2 y)))
      ==> collinear_cvectors x y [sufficient10] by ASM_SIMP_TAC
        [REAL_MUL_RINV;
        CNORM2_EQ_0;
        REAL_MUL_RID;
        GSYM CX_ADD;
        REAL_OF_COMPLEX_CX;
        GSYM REAL_POW_2;
        REAL_LE_ADDL;
        REAL_LE_MUL;
        CNORM2_POS;
        GSYM CX_POW;
        REAL_POW_ONE;
        COMPLEX_MUL_RID;
        COMPLEX_MUL_CNJ;
        REAL_ARITH `x = y + x <=> y = &0`;
        REAL_ENTIRE;
        CNORM2_EQ_0;
        CVECTOR_SUB_EQ;
        collinear_cvectors], case_hyp2, sufficient11;
      norm (x cdot y) * norm (x cdot y) =
      real_of_complex
      (Cx (real_of_complex (y cdot y)) *
       Cx
       (real_of_complex
       ((x - ((x cdot y) * inv (y cdot y)) % y) cdot
        (x - ((x cdot y) * inv (y cdot y)) % y))) +
       ((x cdot y) * cnj (x cdot y)) *
       (Cx (real_of_complex (y cdot y)) *
        inv (Cx (real_of_complex (y cdot y)))) *
       Cx (real_of_complex (y cdot y)) *
       inv (csqrt (Cx (real_of_complex (y cdot y)))) *
       inv (csqrt (Cx (real_of_complex (y cdot y)))))
      ==> collinear_cvectors x y [sufficient9] by SIMP_TAC
        [GSYM cnorm2;
        GSYM CX_SQRT;
        CNORM2_POS;
        GSYM CX_MUL;
        GSYM COMPLEX_POW_2;
        GSYM CX_POW;
        SQRT_POW_2;
        GSYM CX_INV;
        REAL_POW_INV], case_hyp2, sufficient10;
      norm (x cdot y) * norm (x cdot y) =
      real_of_complex
      ((y cdot y) *
       ((x - ((x cdot y) * inv (y cdot y)) % y) cdot
        (x - ((x cdot y) * inv (y cdot y)) % y)) +
       ((x cdot y) * cnj (x cdot y)) *
       ((y cdot y) * inv (y cdot y)) *
       (y cdot y) *
       inv (csqrt (y cdot y)) *
       inv (csqrt (y cdot y)))
      ==> collinear_cvectors x y [sufficient8] by ONCE_REWRITE_TAC [GSYM (MATCH_MP REAL_OF_COMPLEX (SPEC_ALL REAL_CDOT_SELF))], sufficient9;
      norm (x cdot y) * norm (x cdot y) =
      real_of_complex
      ((y cdot y) *
       ((x - ((x cdot y) * inv (y cdot y)) % y) cdot
        (x - ((x cdot y) * inv (y cdot y)) % y)) +
       (y cdot y) *
       (((x cdot y) * inv (y cdot y)) * (y cdot y)) *
       (cnj (x cdot y) * inv (csqrt (y cdot y))) *
       inv (csqrt (y cdot y)))
      ==> collinear_cvectors x y [sufficient7] by REWRITE_TAC
        [SIMPLE_COMPLEX_ARITH
           `x * ((y * inv x) * x) * (z * inv x') * inv x' =
              (y * z) * (x * inv x) * (x * inv x' * inv x'):complex`], sufficient8;
      norm (x cdot y) * norm (x cdot y) =
      real_of_complex
      ((y cdot y) *
       ((x - ((x cdot y) * inv (Cx (sqrt (cnorm2 y)) pow 2)) % y) cdot
        (x - ((x cdot y) * inv (Cx (sqrt (cnorm2 y)) pow 2)) % y)) +
       (y cdot y) *
       (((x cdot y) * inv (Cx (sqrt (cnorm2 y)) pow 2)) * (y cdot y)) *
       (cnj (x cdot y) * inv (Cx (sqrt (cnorm2 y)))) *
       inv (Cx (sqrt (cnorm2 y))))
      ==> collinear_cvectors x y [sufficient6] by SIMP_TAC [CX_SQRT; CNORM2_POS; CSQRT; CX_CNORM2], case_hyp2, sufficient7;
      norm (x cdot y) * norm (x cdot y) =
      real_of_complex
      (((x - (x cdot cunit y) % cunit y) cdot
        (x - (x cdot cunit y) % cunit y) +
        (x cdot cunit y) % cunit y cdot (x cdot cunit y) % cunit y) *
       (y cdot y))
      ==> collinear_cvectors x y [sufficient5] by REWRITE_TACS
        [cunit;
        CDOT_RMUL;
        CVECTOR_MUL_ASSOC;
        REWRITE_RULE [REAL_CNJ] (MATCH_MP REAL_INV (SPEC_ALL REAL_CX));
        COMPLEX_MUL_AC;
        GSYM COMPLEX_INV_MUL;
        GSYM COMPLEX_POW_2;
        cnorm;
        o_DEF;
        CSQRT;
        COMPLEX_ADD_LDISTRIB;
        cnorm2;
        CDOT_RMUL;
        CNJ_MUL;
        CDOT_LMUL;
        GSYM cnorm2;
        REWRITE_RULE [REAL_CNJ] (MATCH_MP REAL_INV (SPEC_ALL REAL_CX))], case_hyp2, sufficient6;
      norm (x cdot y) * norm (x cdot y) =
      (cnorm2 (x - (x cdot cunit y) % cunit y) +
       cnorm2 ((x cdot cunit y) % cunit y)) *
      cnorm2 y
      ==> collinear_cvectors x y [sufficient4] by SIMP_TAC
        [cnorm2;
        GSYM REAL_OF_COMPLEX_ADD;
        REAL_CDOT_SELF;
        REAL_ADD;
        GSYM REAL_OF_COMPLEX_MUL], case_hyp2, sufficient5;
      corthogonal (x - (x cdot cunit y) % cunit y)
      ((x cdot cunit y) % cunit y) /\
      (norm (x cdot y) * norm (x cdot y) =
       (cnorm2 (x - (x cdot cunit y) % cunit y) +
        cnorm2 ((x cdot cunit y) % cunit y)) *
       cnorm2 y
       ==> collinear_cvectors x y) [sufficient3] by REWRITE_TAC
        [GSYM CORTHOGONAL_MUL_CLAUSES; CORTHOGONAL_RUNIT; CORTHOGONAL_PROJECTION], sufficient4;
      norm (x cdot y) * norm (x cdot y) =
      cnorm2 (x - (x cdot cunit y) % cunit y + (x cdot cunit y) % cunit y) *
      cnorm2 y
      ==> collinear_cvectors x y [sufficient2] by MATCH_MP_TAC
        (GEN_ALL
           (MATCH_MP
              (MESON []
                 `(!x y. P x y ==> g x y = (f x y:real)) ==>
              P x y /\ (a = f x y * z ==> R) ==> (a = g x y * z ==> R)`)
              CDOT_PYTHAGOREAN)), sufficient3;
    qed by ONCE_REWRITE_TAC
      [MATCH_MP
         (MESON [CVECTOR_SUB_ADD]
            `(!x:complex^N y. p (x - f x y) y) ==>
          cnorm2 x * z = cnorm2 (x - f x y + f x y) * z`)
         CORTHOGONAL_PROJECTION], sufficient2;
    collinear_cvectors x y
    ==> norm (x cdot y) * norm (x cdot y) = cnorm2 x * cnorm2 y [backward]
    proof
      now [first]
        let a be real^2;
        assume y = a % x [hyp];
        thus norm (x cdot y) * norm (x cdot y) = cnorm2 x * cnorm2 y
        proof
          (norm a * cnorm2 x) * norm a * cnorm2 x =
          cnorm2 x * norm a pow 2 * cnorm2 x [sufficient14] by SIMPLE_COMPLEX_ARITH_TAC, case_hyp2, hyp;
          (norm (cnj a) * norm (x cdot x)) * norm (cnj a) * norm (x cdot x) =
          real_of_complex (x cdot x) * real_of_complex ((a * cnj a) * (x cdot x)) [sufficient13] by SIMP_TAC
            [COMPLEX_MUL_CNJ;
            GSYM cnorm2;
            COMPLEX_NORM_CNJ;
            GSYM CX_POW;
            REAL_OF_COMPLEX_MUL;
            REAL_CX;
            REAL_CDOT_SELF;
            REAL_OF_COMPLEX_CX;
            GSYM CNORM2_ALT], case_hyp2, hyp, sufficient14;
        qed by ASM_REWRITE_TAC
          [cnorm2; CDOT_LMUL; CDOT_RMUL; COMPLEX_NORM_MUL; COMPLEX_MUL_ASSOC], case_hyp2, hyp, sufficient13;
      end;
      now [second]
        let a be real^2;
        assume x = a % y [hyp2];
        thus norm (x cdot y) * norm (x cdot y) = cnorm2 x * cnorm2 y
        proof
          (norm a * cnorm2 y) * norm a * cnorm2 y =
          (norm a pow 2 * cnorm2 y) * cnorm2 y [sufficient16] by SIMPLE_COMPLEX_ARITH_TAC, case_hyp2, hyp2;
          (norm a * norm (y cdot y)) * norm a * norm (y cdot y) =
          real_of_complex ((a * cnj a) * (y cdot y)) * real_of_complex (y cdot y) [sufficient15] by SIMP_TAC
            [COMPLEX_MUL_CNJ;
            GSYM cnorm2;
            COMPLEX_NORM_CNJ;
            GSYM CX_POW;
            REAL_OF_COMPLEX_MUL;
            REAL_CX;
            REAL_CDOT_SELF;
            REAL_OF_COMPLEX_CX;
            GSYM CNORM2_ALT], case_hyp2, hyp2, sufficient16;
        qed by ASM_REWRITE_TAC
          [cnorm2; CDOT_LMUL; CDOT_RMUL; COMPLEX_NORM_MUL; COMPLEX_MUL_ASSOC], case_hyp2, hyp2, sufficient15;
      end;
      (exists a. y = a % x \/ x = a % y)
      ==> norm (x cdot y) * norm (x cdot y) = cnorm2 x * cnorm2 y [sufficient12] by REPEAT STRIP_TAC, case_hyp2, first, second;
    qed by REWRITE_TAC [collinear_cvectors], sufficient12;
    norm (x cdot y) * norm (x cdot y) = cnorm2 x * cnorm2 y <=>
    collinear_cvectors x y [sufficient] by EQ_TAC, forward, backward;
  qed by ASM_REWRITE_TAC
    [CNORM2_CVECTOR_ZERO;
    CDOT_RZERO;
    COMPLEX_NORM_0;
    REAL_POW_2;
    REAL_MUL_RZERO;
    REAL_OF_COMPLEX_CX;
    COLLINEAR_CVECTORS_0], case_hyp2, sufficient;
end;
|miz}));;

let CDOT_CAUCHY_SCHWARZ_EQUAL = Miz3_inline.prove
  (`!x y:complex^N.
  norm (x cdot y) = norm x * norm y <=> collinear_cvectors x y`,
  ("@binding:Multivariate/cvectors.ml:1910:4:CDOT_CAUCHY_SCHWARZ_EQUAL:0", {miz|!(x:real^2^N) y. (norm (x cdot y) = norm x * norm y <=> collinear_cvectors x y)
proof
  forall (x :real^2^N) y.
      norm ((x :real^2^N) cdot y) pow 2 =
      (norm (x :real^2^N) * norm y) pow 2 /\
      (&0 <= norm ((x :real^2^N) cdot y) /\
       &0 <= norm (x :real^2^N) * norm y \/
       norm ((x :real^2^N) cdot y) < &0 /\
       norm (x :real^2^N) * norm y < &0) <=>
      collinear_cvectors (x :real^2^N) y [sufficient] by SIMP_TAC
    [NORM_POS_LE;
    CNORM_POS;
    REAL_LE_MUL;
    REAL_POW_MUL;
    CNORM_POW_2;
    CDOT_CAUCHY_SCHWARZ_POW_2_EQUAL];
qed by ONCE_REWRITE_TAC
  [REWRITE_RULE [REAL_EQ_SQUARE_ABS]
     (REAL_ARITH
        `x=y <=> abs x = abs y /\ (&0 <= x /\ &0 <= y \/ x < &0 /\ y < &0)`)], sufficient;
|miz}));;

let CNORM_TRIANGLE = Miz3_inline.prove
  (`!x y:complex^N. norm (x+y) <= norm x + norm y`,
  ("@binding:Multivariate/cvectors.ml:1918:4:CNORM_TRIANGLE:0", {miz|!(x:real^2^N) y. (norm (x + y) <= norm x + norm y)
proof
  let x y be real^2^N;
  Re (x cdot y) <= norm x * norm y [sufficient2] by MESON_TAC [CDOT_CAUCHY_SCHWARZ; RE_NORM; REAL_LE_TRANS];
  norm (x + y) pow 2 <= (norm x + norm y) pow 2 /\
  &0 <= norm (x + y) /\
  &0 <= norm x + norm y [sufficient] by SIMP_TAC
    [CNORM_POS;
    REAL_LE_ADD;
    REAL_ADD_POW_2;
    CNORM_POW_2;
    cnorm2;
    CDOT_LADD;
    CDOT_RADD;
    SIMPLE_COMPLEX_ARITH `(x+y)+z+t = x+(y+z)+t:complex`;
    ADD_CDOT_SYM;
    REAL_OF_COMPLEX_ADD;
    REAL_CDOT_SELF;
    REAL_CX;
    REAL_ADD;
    REAL_OF_COMPLEX_CX;
    REAL_ARITH `x+ &2*y+z<=x+z+ &2*t <=> y<=t:real`], sufficient2;
qed by MATCH_MP_TAC
  (REWRITE_RULE [REAL_LE_SQUARE_ABS]
     (REAL_ARITH
        `abs x <= abs y /\ &0 <= x /\ &0 <= y ==> x <= y`)), sufficient;
|miz}));;

let REAL_ABS_SUB_CNORM = Miz3_inline.prove
  (`!x y:complex^N. abs (norm x - norm y) <= norm (x-y)`,
  ("@binding:Multivariate/cvectors.ml:1928:4:REAL_ABS_SUB_CNORM:0", {miz|!(x:real^2^N) y. (abs (norm x - norm y) <= norm (x - y))
proof
  let x y be real^2^N;
  norm y - norm x <= norm (x - y) /\ norm x - norm y <= norm (x - y) [sufficient3] by exec_tactic "let lemma =\n  REWRITE_RULE\n    [CVECTOR_SUB_ADD2; REAL_ARITH (parse_term \"x<=y+z <=> x-y<=z:real\")]\n    (SPECL [parse_term \"x:complex^N\"; parse_term \"y-x:complex^N\"]\n       CNORM_TRIANGLE) in\nREWRITE_TAC [lemma; ONCE_REWRITE_RULE [CNORM_SUB] lemma]";
  --(norm x - norm y) <= norm (x - y) /\ norm x - norm y <= norm (x - y) [sufficient2] by REWRITE_TAC [REAL_NEG_SUB], sufficient3;
  --norm (x - y) <= norm x - norm y /\ norm x - norm y <= norm (x - y) [sufficient] by ONCE_REWRITE_TAC [REAL_ARITH `--x <= y <=>  --y <= x`], sufficient2;
qed by MATCH_MP_TAC
  (MATCH_MP
     (MESON [] `(!x y. P x y <=> Q x y) ==> Q x y ==> P x y`)
     REAL_ABS_BOUNDS), sufficient;
|miz}));;

(* ========================================================================= *)
(* VSUM                                                                      *)
(* ========================================================================= *)

let cvsum = new_definition
  `(cvsum:(A->bool)->(A->complex^N)->complex^N) s f = lambda i. vsum s (\x. (f x)$i)`;;


(* ========================================================================= *)
(* INFINITE SUM                                                              *)
(* ========================================================================= *)

let csummable = new_definition
  `csummable (s:num->bool) (f:num->complex^N)
    <=> summable s (cvector_re o f) /\ summable s (cvector_im o f)`;;

let cinfsum = new_definition
  `cinfsum (s:num->bool) (f:num->complex^N) :complex^N
    = vector_to_cvector (infsum s (\x. cvector_re (f x)))
      + ii % vector_to_cvector (infsum s (\x.cvector_im (f x)))`;;

let CSUMMABLE_FLATTEN_CVECTOR = Miz3_inline.prove
  (`!s (f:num->complex^N). csummable s f <=> summable s (cvector_flatten o f)`,
  ("@binding:Multivariate/cvectors.ml:1962:4:CSUMMABLE_FLATTEN_CVECTOR:0", {miz|!s (f:num->real^2^N). (csummable s f <=> summable s (cvector_flatten o f))
proof
  now [branch]
    let l' l be real^N;
    let f be num->real^2^N;
    let s be num->bool;
    assume ((\x. cvector_re (f x)) sums l) s [hyp];
    assume ((\x. cvector_im (f x)) sums l') s [hyp2];
    thus exists l.
        ((\x. pastecart (cvector_re (f x)) (cvector_im (f x))) sums l) s
    proof
      take pastecart l l';
    qed by ASM_SIMP_TAC [GSYM SUMS_PASTECART], hyp, hyp2;
  end;
  now [branch2]
    let l be real^(N,N)finite_sum;
    let f be num->real^2^N;
    let s be num->bool;
    assume ((\x. pastecart (cvector_re (f x)) (cvector_im (f x))) sums l) s [hyp3];
    thus exists l. ((\x. cvector_re (f x)) sums l) s
    proof
      take fstcart l;
      exists l2.
          ((\x. pastecart ((\x. cvector_re (f x)) x) ((cvector_im o f) x)) sums
           pastecart (fstcart l) l2)
          s [sufficient3]
      proof
        take sndcart l;
      qed by ASM_REWRITE_TAC [ETA_AX; o_DEF; PASTECART_FST_SND], hyp3;
      exists (f2 :num->real^N) l2.
          ((\x. pastecart ((\x. cvector_re (f x)) x) ((f2 :num->real^N) x)) sums
           pastecart (fstcart l) l2)
          s [sufficient2] by EXISTS_TAC `(cvector_im o f) :num->real^N`, hyp3, sufficient3;
    qed by MATCH_MP_TAC
      (GEN_ALL
         (MATCH_MP (TAUT `(p /\ q <=> r) ==> (r ==> p)`)
            (INST_TYPE [((parse_type "N"), (parse_type "M"))]
               (SPEC_ALL SUMS_PASTECART)))), sufficient2;
  end;
  now [branch3]
    let l be real^(N,N)finite_sum;
    let f be num->real^2^N;
    let s be num->bool;
    assume ((\x. pastecart (cvector_re (f x)) (cvector_im (f x))) sums l) s [hyp4];
    thus exists l. ((\x. cvector_im (f x)) sums l) s
    proof
      take sndcart l;
      exists l1.
          ((\x. pastecart ((cvector_re o f) x) ((\x. cvector_im (f x)) x)) sums
           pastecart l1 (sndcart l))
          s [sufficient5]
      proof
        take fstcart l;
      qed by ASM_REWRITE_TAC [ETA_AX; o_DEF; PASTECART_FST_SND], hyp4;
      exists (f1 :num->real^N) l1.
          ((\x. pastecart ((f1 :num->real^N) x) ((\x. cvector_im (f x)) x)) sums
           pastecart l1 (sndcart l))
          s [sufficient4] by EXISTS_TAC `(cvector_re o f) :num->real^N`, hyp4, sufficient5;
    qed by MATCH_MP_TAC
      (GEN_ALL
         (MATCH_MP (TAUT `(p /\ q <=> r) ==> (r ==> q)`)
            (INST_TYPE [((parse_type "N"), (parse_type "M"))]
               (SPEC_ALL SUMS_PASTECART)))), sufficient4;
  end;
  forall s (f :num->real^2^N).
      (exists l. ((\x. cvector_re ((f :num->real^2^N) x)) sums l) s) /\
      (exists l. ((\x. cvector_im ((f :num->real^2^N) x)) sums l) s) <=>
      (exists l.
           ((\x.
                 pastecart (cvector_re ((f :num->real^2^N) x))
                 (cvector_im ((f :num->real^2^N) x))) sums
            l)
           s) [sufficient] by REPEAT (orelse_ STRIP_TAC EQ_TAC), branch, branch2, branch3;
qed by REWRITE_TAC [csummable; summable; cvector_flatten; o_DEF], sufficient;
|miz}));;

let FLATTEN_CINFSUM = Miz3_inline.prove
  (`!s f.
    csummable s f ==>
      ((cinfsum s f):complex^N) =
        cvector_unflatten (infsum s (cvector_flatten o f))`,
  ("@binding:Multivariate/cvectors.ml:1983:4:FLATTEN_CINFSUM:0", {miz|!s (f:num->real^2^N). (csummable s f
==> cinfsum s f = cvector_unflatten (infsum s (cvector_flatten o f))) by SIMP_TAC
  [cinfsum;
  cvector_unflatten;
  COMPLEX_VECTOR_TRANSPOSE;
  LINEAR_FSTCART;
  LINEAR_SNDCART;
  CSUMMABLE_FLATTEN_CVECTOR;
  GSYM INFSUM_LINEAR;
  o_DEF;
  cvector_flatten;
  FSTCART_PASTECART;
  SNDCART_PASTECART];
|miz}));;

let CSUMMABLE_LINEAR = Miz3_inline.prove
  (`!f h:complex^N->complex^M s.
    csummable s f /\ clinear h ==> csummable s (h o f)`,
  ("@binding:Multivariate/cvectors.ml:1992:4:CSUMMABLE_LINEAR:0", {miz|!(f:num->real^2^N) (h:real^2^N->real^2^M) (s:num->bool).
    (csummable:(num->bool)->(num->real^2^N)->bool) (s:num->bool)
    (f:num->real^2^N) /\
    (clinear:(real^2^N->real^2^M)->bool) (h:real^2^N->real^2^M)
    ==> (csummable:(num->bool)->(num->real^2^M)->bool) (s:num->bool)
        ((h:real^2^N->real^2^M) o (f:num->real^2^N)) [1]
proof
  !(s:num->bool) (h:real^2^N->real^2^M) (f:num->real^2^N).
      (clinear:(real^2^N->real^2^M)->bool) (h:real^2^N->real^2^M)
      ==> (summable:(num->bool)->(num->real^(N,N)finite_sum)->bool)
          (s:num->bool)
          ((cvector_flatten:real^2^N->real^(N,N)finite_sum) o
           (f:num->real^2^N))
      ==> (summable:(num->bool)->(num->real^(M,M)finite_sum)->bool)
          (s:num->bool)
          ((cvector_flatten:real^2^M->real^(M,M)finite_sum) o
           (h:real^2^N->real^2^M) o
           (f:num->real^2^N)) [2]
  proof
    let s be num->bool;
    let h be real^2^N->real^2^M;
    let f be num->real^2^N;
    assume (clinear:(real^2^N->real^2^M)->bool) (h:real^2^N->real^2^M) [3];
    assume (summable:(num->bool)->(num->real^(N,N)finite_sum)->bool)
           (s:num->bool)
           ((cvector_flatten:real^2^N->real^(N,N)finite_sum) o
            (f:num->real^2^N)) [4];
    (linear:(real^(N,N)finite_sum->real^(M,M)finite_sum)->bool)
    ((cvector_flatten:real^2^M->real^(M,M)finite_sum) o
    (h:real^2^N->real^2^M) o
    (cvector_unflatten:real^(N,N)finite_sum->real^2^N))
    ==> (summable:(num->bool)->(num->real^(M,M)finite_sum)->bool) (s:num->bool)
    ((cvector_flatten:real^2^M->real^(M,M)finite_sum) o
    (h:real^2^N->real^2^M) o
    (f:num->real^2^N)) [5]
    proof
      assume (linear:(real^(N,N)finite_sum->real^(M,M)finite_sum)->bool)
             ((cvector_flatten:real^2^M->real^(M,M)finite_sum) o
              (h:real^2^N->real^2^M) o
              (cvector_unflatten:real^(N,N)finite_sum->real^2^N)) [6];
      !(x:num).
          (cvector_flatten:real^2^M->real^(M,M)finite_sum)
          ((h:real^2^N->real^2^M) ((f:num->real^2^N) (x:num))) =
          (cvector_flatten:real^2^M->real^(M,M)finite_sum)
          ((h:real^2^N->real^2^M)
          ((cvector_unflatten:real^(N,N)finite_sum->real^2^N)
          ((cvector_flatten:real^2^N->real^(N,N)finite_sum)
          ((f:num->real^2^N) (x:num))))) [7]
      proof
        let x be num;
        (f:num->real^2^N) (x:num) =
        (cvector_unflatten:real^(N,N)finite_sum->real^2^N)
        ((cvector_flatten:real^2^N->real^(N,N)finite_sum)
        ((f:num->real^2^N) (x:num))) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REWRITE_RULE [o_DEF; I_DEF; FUN_EQ_THM] UNFLATTEN_FLATTEN]),4,6;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT AP_TERM_TAC),4,6,8;
      (cvector_flatten:real^2^M->real^(M,M)finite_sum) o
      (h:real^2^N->real^2^M) o
      (f:num->real^2^N) =
      (\(n:num).
           ((cvector_flatten:real^2^M->real^(M,M)finite_sum) o
            (h:real^2^N->real^2^M) o
            (cvector_unflatten:real^(N,N)finite_sum->real^2^N))
           ((cvector_flatten:real^2^N->real^(N,N)finite_sum)
           ((f:num->real^2^N) (n:num)))) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [o_DEF; FUN_EQ_THM]),4,6,7;
      (summable:(num->bool)->(num->real^(N,N)finite_sum)->bool)
      (s:num->bool)
      (\(n:num).
           (cvector_flatten:real^2^N->real^(N,N)finite_sum)
           ((f:num->real^2^N) (n:num))) /\
      (linear:(real^(N,N)finite_sum->real^(M,M)finite_sum)->bool)
      ((cvector_flatten:real^2^M->real^(M,M)finite_sum) o
       (h:real^2^N->real^2^M) o
       (cvector_unflatten:real^(N,N)finite_sum->real^2^N)) [10]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [GSYM o_DEF]),4,6;
      (summable:(num->bool)->(num->real^(M,M)finite_sum)->bool)
      (s:num->bool)
      (\(n:num).
           ((cvector_flatten:real^2^M->real^(M,M)finite_sum) o
            (h:real^2^N->real^2^M) o
            (cvector_unflatten:real^(N,N)finite_sum->real^2^N))
           ((cvector_flatten:real^2^N->real^(N,N)finite_sum)
           ((f:num->real^2^N) (n:num)))) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUMMABLE_LINEAR),4,6,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "cvector_flatten o (h:complex^N -> complex^M) o (f:num -> complex^N) =\n    \\n. (cvector_flatten o h o cvector_unflatten) (cvector_flatten (f n))")
  (SINGLE REWRITE_TAC)),4,6,9,11;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM ((o) ASSUME_TAC (MATCH_MP FLATTEN_CLINEAR))),4,3,5;
  !(f:num->real^2^N) (h:real^2^N->real^2^M) (s:num->bool).
      (summable:(num->bool)->(num->real^(N,N)finite_sum)->bool)
      (s:num->bool)
      ((cvector_flatten:real^2^N->real^(N,N)finite_sum) o
       (f:num->real^2^N)) /\
      (clinear:(real^2^N->real^2^M)->bool) (h:real^2^N->real^2^M)
      ==> (summable:(num->bool)->(num->real^(M,M)finite_sum)->bool)
          (s:num->bool)
          ((cvector_flatten:real^2^M->real^(M,M)finite_sum) o
           (h:real^2^N->real^2^M) o
           (f:num->real^2^N)) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CSUMMABLE_FLATTEN_CVECTOR]),12;
|miz}));;

let CINFSUM_LINEAR = Miz3_inline.prove
  (`!f (h:complex^M->complex^N) s.
    csummable s f /\ clinear h ==> cinfsum s (h o f) = h (cinfsum s f)`,
  ("@binding:Multivariate/cvectors.ml:2007:4:CINFSUM_LINEAR:0", {miz|!(f:num->real^2^M) (h:real^2^M->real^2^N) (s:num->bool).
    (csummable:(num->bool)->(num->real^2^M)->bool) (s:num->bool)
    (f:num->real^2^M) /\
    (clinear:(real^2^M->real^2^N)->bool) (h:real^2^M->real^2^N)
    ==> (cinfsum:(num->bool)->(num->real^2^N)->real^2^N) (s:num->bool)
        ((h:real^2^M->real^2^N) o (f:num->real^2^M)) =
        (h:real^2^M->real^2^N)
        ((cinfsum:(num->bool)->(num->real^2^M)->real^2^M) (s:num->bool)
        (f:num->real^2^M)) [1]
proof
  !(h:real^2^M->real^2^N) (s:num->bool) (f:num->real^2^M).
      (csummable:(num->bool)->(num->real^2^M)->bool) (s:num->bool)
      (f:num->real^2^M) /\
      (clinear:(real^2^M->real^2^N)->bool) (h:real^2^M->real^2^N)
      ==> (cinfsum:(num->bool)->(num->real^2^N)->real^2^N)
          (s:num->bool)
          ((h:real^2^M->real^2^N) o (f:num->real^2^M)) =
          (h:real^2^M->real^2^N)
          ((cinfsum:(num->bool)->(num->real^2^M)->real^2^M)
           (s:num->bool)
          (f:num->real^2^M)) [2]
  proof
    let h be real^2^M->real^2^N;
    let s be num->bool;
    let f be num->real^2^M;
    (clinear:(real^2^M->real^2^N)->bool) (h:real^2^M->real^2^N)
    ==> (summable:(num->bool)->(num->real^(M,M)finite_sum)->bool) (s:num->bool)
    ((cvector_flatten:real^2^M->real^(M,M)finite_sum) o (f:num->real^2^M))
    ==> (summable:(num->bool)->(num->real^(N,N)finite_sum)->bool) (s:num->bool)
    ((cvector_flatten:real^2^N->real^(N,N)finite_sum) o
    (h:real^2^M->real^2^N) o
    (f:num->real^2^M))
    ==> (cvector_unflatten:real^(N,N)finite_sum->real^2^N)
    ((infsum:(num->bool)->(num->real^(N,N)finite_sum)->real^(N,N)finite_sum)
    (s:num->bool)
    ((cvector_flatten:real^2^N->real^(N,N)finite_sum) o
    (h:real^2^M->real^2^N) o
    (f:num->real^2^M))) =
    (h:real^2^M->real^2^N)
    ((cvector_unflatten:real^(M,M)finite_sum->real^2^M)
    ((infsum:(num->bool)->(num->real^(M,M)finite_sum)->real^(M,M)finite_sum)
    (s:num->bool)
    ((cvector_flatten:real^2^M->real^(M,M)finite_sum) o (f:num->real^2^M)))) [3]
    proof
      assume (clinear:(real^2^M->real^2^N)->bool)
             (h:real^2^M->real^2^N) [4];
      assume (summable:(num->bool)->(num->real^(M,M)finite_sum)->bool)
             (s:num->bool)
             ((cvector_flatten:real^2^M->real^(M,M)finite_sum) o
              (f:num->real^2^M)) [5];
      assume (summable:(num->bool)->(num->real^(N,N)finite_sum)->bool)
             (s:num->bool)
             ((cvector_flatten:real^2^N->real^(N,N)finite_sum) o
              (h:real^2^M->real^2^N) o
              (f:num->real^2^M)) [6];
      (linear:(real^(M,M)finite_sum->real^(N,N)finite_sum)->bool)
      ((cvector_flatten:real^2^N->real^(N,N)finite_sum) o
       (h:real^2^M->real^2^N) o
       (cvector_unflatten:real^(M,M)finite_sum->real^2^M))
      ==> (cvector_unflatten:real^(N,N)finite_sum->real^2^N)
          ((infsum:(num->bool)->(num->real^(N,N)finite_sum)->real^(N,N)finite_sum)
           (s:num->bool)
          ((cvector_flatten:real^2^N->real^(N,N)finite_sum) o
           (h:real^2^M->real^2^N) o
           (f:num->real^2^M))) =
          (h:real^2^M->real^2^N)
          ((cvector_unflatten:real^(M,M)finite_sum->real^2^M)
          ((infsum:(num->bool)->(num->real^(M,M)finite_sum)->real^(M,M)finite_sum)
           (s:num->bool)
          ((cvector_flatten:real^2^M->real^(M,M)finite_sum) o
           (f:num->real^2^M)))) [7]
      proof
        assume (linear:(real^(M,M)finite_sum->real^(N,N)finite_sum)->bool)
               ((cvector_flatten:real^2^N->real^(N,N)finite_sum) o
                (h:real^2^M->real^2^N) o
                (cvector_unflatten:real^(M,M)finite_sum->real^2^M)) [8];
        !(x:num).
            (cvector_flatten:real^2^N->real^(N,N)finite_sum)
            ((h:real^2^M->real^2^N) ((f:num->real^2^M) (x:num))) =
            (cvector_flatten:real^2^N->real^(N,N)finite_sum)
            ((h:real^2^M->real^2^N)
            ((cvector_unflatten:real^(M,M)finite_sum->real^2^M)
            ((cvector_flatten:real^2^M->real^(M,M)finite_sum)
            ((f:num->real^2^M) (x:num))))) [9]
        proof
          let x be num;
          (f:num->real^2^M) (x:num) =
          (cvector_unflatten:real^(M,M)finite_sum->real^2^M)
          ((cvector_flatten:real^2^M->real^(M,M)finite_sum)
          ((f:num->real^2^M) (x:num))) [10]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [REWRITE_RULE [o_DEF; I_DEF; FUN_EQ_THM] UNFLATTEN_FLATTEN]),6,5,8;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT AP_TERM_TAC),6,5,8,10;
        (cvector_flatten:real^2^N->real^(N,N)finite_sum) o
        (h:real^2^M->real^2^N) o
        (f:num->real^2^M) =
        (\(n:num).
             ((cvector_flatten:real^2^N->real^(N,N)finite_sum) o
              (h:real^2^M->real^2^N) o
              (cvector_unflatten:real^(M,M)finite_sum->real^2^M))
             (((cvector_flatten:real^2^M->real^(M,M)finite_sum) o
               (f:num->real^2^M))
             (n:num))) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [o_DEF; FUN_EQ_THM]),6,5,8,9;
        (cvector_unflatten:real^(N,N)finite_sum->real^2^N)
        (((cvector_flatten:real^2^N->real^(N,N)finite_sum) o
          (h:real^2^M->real^2^N) o
          (cvector_unflatten:real^(M,M)finite_sum->real^2^M))
        ((infsum:(num->bool)->(num->real^(M,M)finite_sum)->real^(M,M)finite_sum)
         (s:num->bool)
        ((cvector_flatten:real^2^M->real^(M,M)finite_sum) o
         (f:num->real^2^M)))) =
        (h:real^2^M->real^2^N)
        ((cvector_unflatten:real^(M,M)finite_sum->real^2^M)
        ((infsum:(num->bool)->(num->real^(M,M)finite_sum)->real^(M,M)finite_sum)
         (s:num->bool)
        ((cvector_flatten:real^2^M->real^(M,M)finite_sum) o
         (f:num->real^2^M)))) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC
  [o_DEF; REWRITE_RULE [o_DEF; I_DEF; FUN_EQ_THM] UNFLATTEN_FLATTEN]),6,5,8;
        (cvector_unflatten:real^(N,N)finite_sum->real^2^N)
        ((infsum:(num->bool)->(num->real^(N,N)finite_sum)->real^(N,N)finite_sum)
         (s:num->bool)
        (\(n:num).
             ((cvector_flatten:real^2^N->real^(N,N)finite_sum) o
              (h:real^2^M->real^2^N) o
              (cvector_unflatten:real^(M,M)finite_sum->real^2^M))
             (((cvector_flatten:real^2^M->real^(M,M)finite_sum) o
               (f:num->real^2^M))
             (n:num)))) =
        (h:real^2^M->real^2^N)
        ((cvector_unflatten:real^(M,M)finite_sum->real^2^M)
        ((infsum:(num->bool)->(num->real^(M,M)finite_sum)->real^(M,M)finite_sum)
         (s:num->bool)
        ((cvector_flatten:real^2^M->real^(M,M)finite_sum) o
         (f:num->real^2^M)))) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  (fun x ->
     FIRST_ASSUM
       (fun y ->
          REWRITE_TAC
            [MATCH_MP (MATCH_MP (REWRITE_RULE [IMP_CONJ] INFSUM_LINEAR) x) y]))),6,5,8,12;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "cvector_flatten o (h:complex^M->complex^N) o (f:num->complex^M) =\n    \\n. (cvector_flatten o h o cvector_unflatten) ((cvector_flatten o f) n)")
  (SINGLE REWRITE_TAC)),6,5,8,11,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM ((o) ASSUME_TAC (MATCH_MP FLATTEN_CLINEAR))),6,5,4,7;
    (summable:(num->bool)->(num->real^(N,N)finite_sum)->bool) (s:num->bool)
    ((cvector_flatten:real^2^N->real^(N,N)finite_sum) o
    (h:real^2^M->real^2^N) o
    (f:num->real^2^M)) /\
    (summable:(num->bool)->(num->real^(M,M)finite_sum)->bool) (s:num->bool)
    ((cvector_flatten:real^2^M->real^(M,M)finite_sum) o (f:num->real^2^M)) /\
    (clinear:(real^2^M->real^2^N)->bool) (h:real^2^M->real^2^N)
    ==> (cvector_unflatten:real^(N,N)finite_sum->real^2^N)
    ((infsum:(num->bool)->(num->real^(N,N)finite_sum)->real^(N,N)finite_sum)
    (s:num->bool)
    ((cvector_flatten:real^2^N->real^(N,N)finite_sum) o
    (h:real^2^M->real^2^N) o
    (f:num->real^2^M))) =
    (h:real^2^M->real^2^N)
    ((cvector_unflatten:real^(M,M)finite_sum->real^2^M)
    ((infsum:(num->bool)->(num->real^(M,M)finite_sum)->real^(M,M)finite_sum)
    (s:num->bool)
    ((cvector_flatten:real^2^M->real^(M,M)finite_sum) o (f:num->real^2^M)))) [14]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
    (csummable:(num->bool)->(num->real^2^N)->bool) (s:num->bool)
    ((h:real^2^M->real^2^N) o (f:num->real^2^M)) /\
    (csummable:(num->bool)->(num->real^2^M)->bool) (s:num->bool)
    (f:num->real^2^M) /\
    (clinear:(real^2^M->real^2^N)->bool) (h:real^2^M->real^2^N)
    ==> (cinfsum:(num->bool)->(num->real^2^N)->real^2^N) (s:num->bool)
    ((h:real^2^M->real^2^N) o (f:num->real^2^M)) =
    (h:real^2^M->real^2^N)
    ((cinfsum:(num->bool)->(num->real^2^M)->real^2^M) (s:num->bool)
    (f:num->real^2^M)) [15]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FLATTEN_CINFSUM; CSUMMABLE_FLATTEN_CVECTOR]),14;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun x -> MP_TAC (CONJ (MATCH_MP CSUMMABLE_LINEAR x) x))),15;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

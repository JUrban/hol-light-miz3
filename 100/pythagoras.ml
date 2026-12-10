(* ========================================================================= *)
(* A "proof" of Pythagoras's theorem. Of course something similar is         *)
(* implicit in the definition of "norm", but maybe this is still nontrivial. *)
(* ========================================================================= *)

needs "Multivariate/misc.ml";;
needs "Multivariate/vectors.ml";;

(* ------------------------------------------------------------------------- *)
(* Direct vector proof (could replace 2 by N and the proof still runs).      *)
(* ------------------------------------------------------------------------- *)

let PYTHAGORAS = Miz3_inline.prove
 (`!A B C:real^2.
        orthogonal (A - B) (C - B)
        ==> norm(C - A) pow 2 = norm(B - A) pow 2 + norm(C - B) pow 2`,
  ("@binding:100/pythagoras.ml:13:4:PYTHAGORAS:0", {miz|!(A:real^2) (B:real^2) (C:real^2).
    (orthogonal:real^2->real^2->bool)
    ((vector_sub:real^2->real^2->real^2) (A:real^2) (B:real^2))
    ((vector_sub:real^2->real^2->real^2) (C:real^2) (B:real^2))
    ==> (real_pow:real->num->real)
        ((vector_norm:real^2->real)
        ((vector_sub:real^2->real^2->real^2) (C:real^2) (A:real^2)))
        2 =
        (real_add:real->real->real)
        ((real_pow:real->num->real)
         ((vector_norm:real^2->real)
         ((vector_sub:real^2->real^2->real^2) (B:real^2) (A:real^2)))
        2)
        ((real_pow:real->num->real)
         ((vector_norm:real^2->real)
         ((vector_sub:real^2->real^2->real^2) (C:real^2) (B:real^2)))
        2) [1]
proof
  !(A:real^2) (B:real^2) (C:real^2).
      (real_sub:real->real->real)
      ((real_sub:real->real->real) ((A:real^2) dot (C:real^2))
      ((A:real^2) dot (B:real^2)))
      ((real_sub:real->real->real) ((B:real^2) dot (C:real^2))
      ((B:real^2) dot (B:real^2))) =
      (real_of_num:num->real)0
      ==> (real_sub:real->real->real)
          ((real_sub:real->real->real) ((C:real^2) dot (C:real^2))
          ((A:real^2) dot (C:real^2)))
          ((real_sub:real->real->real) ((A:real^2) dot (C:real^2))
          ((A:real^2) dot (A:real^2))) =
          (real_add:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real) ((B:real^2) dot (B:real^2))
           ((A:real^2) dot (B:real^2)))
          ((real_sub:real->real->real) ((A:real^2) dot (B:real^2))
          ((A:real^2) dot (A:real^2))))
          ((real_sub:real->real->real)
           ((real_sub:real->real->real) ((C:real^2) dot (C:real^2))
           ((B:real^2) dot (C:real^2)))
          ((real_sub:real->real->real) ((B:real^2) dot (C:real^2))
          ((B:real^2) dot (B:real^2)))) [2] by CONV_TAC REAL_RING;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NORM_POW_2; orthogonal; DOT_LSUB; DOT_RSUB; DOT_SYM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A more explicit and laborious "componentwise" specifically for 2-vectors. *)
(* ------------------------------------------------------------------------- *)

let PYTHAGORAS = Miz3_inline.prove
 (`!A B C:real^2.
        orthogonal (A - B) (C - B)
        ==> norm(C - A) pow 2 = norm(B - A) pow 2 + norm(C - B) pow 2`,
  ("@binding:100/pythagoras.ml:24:4:PYTHAGORAS:0", {miz|!(A:real^2) (B:real^2) (C:real^2).
    (orthogonal:real^2->real^2->bool)
    ((vector_sub:real^2->real^2->real^2) (A:real^2) (B:real^2))
    ((vector_sub:real^2->real^2->real^2) (C:real^2) (B:real^2))
    ==> (real_pow:real->num->real)
        ((vector_norm:real^2->real)
        ((vector_sub:real^2->real^2->real^2) (C:real^2) (A:real^2)))
        2 =
        (real_add:real->real->real)
        ((real_pow:real->num->real)
         ((vector_norm:real^2->real)
         ((vector_sub:real^2->real^2->real^2) (B:real^2) (A:real^2)))
        2)
        ((real_pow:real->num->real)
         ((vector_norm:real^2->real)
         ((vector_sub:real^2->real^2->real^2) (C:real^2) (B:real^2)))
        2) [1]
proof
  !(A:real^2) (B:real^2) (C:real^2).
      (real_add:real->real->real)
      ((real_mul:real->real->real)
       ((real_sub:real->real->real) ((A:real^2)$1) ((B:real^2)$1))
      ((real_sub:real->real->real) ((C:real^2)$1) ((B:real^2)$1)))
      ((real_mul:real->real->real)
       ((real_sub:real->real->real) ((A:real^2)$2) ((B:real^2)$2))
      ((real_sub:real->real->real) ((C:real^2)$2) ((B:real^2)$2))) =
      (real_of_num:num->real)0
      ==> (real_add:real->real->real)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((C:real^2)$1) ((A:real^2)$1))
          ((real_sub:real->real->real) ((C:real^2)$1) ((A:real^2)$1)))
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((C:real^2)$2) ((A:real^2)$2))
          ((real_sub:real->real->real) ((C:real^2)$2) ((A:real^2)$2))) =
          (real_add:real->real->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_sub:real->real->real) ((B:real^2)$1) ((A:real^2)$1))
           ((real_sub:real->real->real) ((B:real^2)$1) ((A:real^2)$1)))
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((B:real^2)$2) ((A:real^2)$2))
          ((real_sub:real->real->real) ((B:real^2)$2) ((A:real^2)$2))))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_sub:real->real->real) ((C:real^2)$1) ((B:real^2)$1))
           ((real_sub:real->real->real) ((C:real^2)$1) ((B:real^2)$1)))
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((C:real^2)$2) ((B:real^2)$2))
          ((real_sub:real->real->real) ((C:real^2)$2) ((B:real^2)$2)))) [2]
    by CONV_TAC REAL_RING;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [NORM_POW_2;
  orthogonal;
  dot;
  SUM_2;
  DIMINDEX_2;
  VECTOR_SUB_COMPONENT;
  ARITH]),2;
|miz}));;

(* ========================================================================= *)
(* Thales's theorem.                                                         *)
(* ========================================================================= *)

needs "Multivariate/convex.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Geometric concepts.                                                       *)
(* ------------------------------------------------------------------------- *)

let BETWEEN_THM = Miz3_inline.prove
 (`between x (a,b) <=>
       ?u. &0 <= u /\ u <= &1 /\ x = u % a + (&1 - u) % b`,
  ("@binding:100/thales.ml:13:4:BETWEEN_THM:0", {miz|parameter x a b be real^?906155;
between x (a,b) <=>
(exists u. &0 <= u /\ u <= &1 /\ x = u % a + (&1 - u) % b)
proof
  now [sufficient5]
    let u be real;
    thus (&0 <= u /\ u <= &1) /\ x = b + u % (a - b) <=>
    &0 <= u /\ u <= &1 /\ x = u % a + (&1 - u) % b
    proof
      (&0 <= u /\ u <= &1) /\ x = b + u % (a - b) <=>
      (&0 <= u /\ u <= &1) /\ x = u % a + (&1 - u) % b [sufficient6] by (AP_TERM_TAC THEN VECTOR_ARITH_TAC);
    qed by REWRITE_TAC [CONJ_ASSOC], sufficient6;
  end;
  (\u. (&0 <= u /\ u <= &1) /\ x = b + u % (a - b)) =
  (\u. &0 <= u /\ u <= &1 /\ x = u % a + (&1 - u) % b) [sufficient4] by ABS_TAC, sufficient5;
  (exists u. (&0 <= u /\ u <= &1) /\ x = b + u % (a - b)) <=>
  (exists u. &0 <= u /\ u <= &1 /\ x = u % a + (&1 - u) % b) [sufficient3] by AP_TERM_TAC, sufficient4;
  x IN convex hull {b, a} <=>
  (exists u. &0 <= u /\ u <= &1 /\ x = u % a + (&1 - u) % b) [sufficient2] by REWRITE_TAC [CONVEX_HULL_2_ALT; IN_ELIM_THM], sufficient3;
  x IN convex hull {a, b} <=>
  (exists u. &0 <= u /\ u <= &1 /\ x = u % a + (&1 - u) % b) [sufficient] by ONCE_REWRITE_TAC [SET_RULE `{a,b} = {b,a}`], sufficient2;
qed by REWRITE_TAC [BETWEEN_IN_CONVEX_HULL], sufficient;
|miz}));;

let length_def = new_definition
 `length(A:real^2,B:real^2) = norm(B - A)`;;

let is_midpoint = new_definition
 `is_midpoint (m:real^2) (a,b) <=> m = (&1 / &2) % (a + b)`;;

(* ------------------------------------------------------------------------- *)
(* This formulation works.                                                   *)
(* ------------------------------------------------------------------------- *)

let THALES = Miz3_inline.prove
 (`!centre radius a b c.
        length(a,centre) = radius /\
        length(b,centre) = radius /\
        length(c,centre) = radius /\
        is_midpoint centre (a,b)
        ==> orthogonal (c - a) (c - b)`,
  ("@binding:100/thales.ml:32:4:THALES:0", {miz|forall centre radius a b c.
    length (a,centre) = radius /\
    length (b,centre) = radius /\
    length (c,centre) = radius /\
    is_midpoint centre (a,b)
    ==> orthogonal (c - a) (c - b)
proof
  let centre be real^2;
  let radius be real;
  let a b c be real^2;
  norm (centre - a) = radius /\
  norm (centre - b) = radius /\
  norm (centre - c) = radius /\
  centre = &1 / &2 % (a + b)
  ==> orthogonal (c - a) (c - b) [sufficient]
  proof
    assume norm (centre - a) = radius /\
    norm (centre - b) = radius /\
    norm (centre - c) = radius /\
    centre = &1 / &2 % (a + b) [hyp];
    norm (centre - a) = radius [part] by MESON_TAC, hyp;
    norm (centre - b) = radius [part2] by MESON_TAC, hyp;
    norm (centre - c) = radius [part3] by MESON_TAC, hyp;
    centre = &1 / &2 % (a + b) [part4] by MESON_TAC, hyp;
    &1 / &2 % (a + b) = centre
    ==> (centre - a) dot (centre - a) = radius pow 2
    ==> (centre - b) dot (centre - b) = radius pow 2
    ==> (centre - c) dot (centre - c) = radius pow 2
    ==> orthogonal (c - a) (c - b) [sufficient4]
    proof
      set rad = radius pow 2;
      radius pow 2 = rad [fold] by REFL_TAC;
      &1 / &2 * (a$1 + b$1) = centre$1 /\ &1 / &2 * (a$2 + b$2) = centre$2
      ==> (centre$1 - a$1) * (centre$1 - a$1) +
          (centre$2 - a$2) * (centre$2 - a$2) =
          rad
      ==> (centre$1 - b$1) * (centre$1 - b$1) +
          (centre$2 - b$2) * (centre$2 - b$2) =
          rad
      ==> (centre$1 - c$1) * (centre$1 - c$1) +
          (centre$2 - c$2) * (centre$2 - c$2) =
          rad
      ==> (c$1 - a$1) * (c$1 - b$1) + (c$2 - a$2) * (c$2 - b$2) = &0 [sufficient6] by CONV_TAC REAL_RING;
      &1 / &2 % (a + b) = centre
      ==> (centre - a) dot (centre - a) = rad
      ==> (centre - b) dot (centre - b) = rad
      ==> (centre - c) dot (centre - c) = rad
      ==> orthogonal (c - a) (c - b) [sufficient5] by SIMP_TAC
        [dot;
        SUM_2;
        VECTOR_SUB_COMPONENT;
        DIMINDEX_2;
        VECTOR_ADD_COMPONENT;
        orthogonal;
        CART_EQ;
        FORALL_2;
        VECTOR_MUL_COMPONENT;
        ARITH], sufficient6;
      &1 / &2 % (a + b) = centre
      ==> (centre - a) dot (centre - a) = rad
      ==> (centre - b) dot (centre - b) = rad
      ==> (centre - c) dot (centre - c) = rad
      ==> orthogonal (c - a) (c - b) [result] by POP_ASSUM_LIST (K ALL_TAC), part4, fold, sufficient5;
    qed by result;
    (centre - a) dot (centre - a) = radius pow 2
    ==> (centre - b) dot (centre - b) = radius pow 2
    ==> (centre - c) dot (centre - c) = radius pow 2
    ==> orthogonal (c - a) (c - b) [sufficient3] by FIRST_ASSUM ((o) MP_TAC SYM), part4, sufficient4;
    (\x. x pow 2) (norm (centre - a)) = (\x. x pow 2) radius
    ==> (\x. x pow 2) (norm (centre - b)) = (\x. x pow 2) radius
    ==> (\x. x pow 2) (norm (centre - c)) = (\x. x pow 2) radius
    ==> orthogonal (c - a) (c - b) [sufficient2] by REWRITE_TAC [NORM_POW_2], sufficient3;
  qed by REPEAT (FIRST_X_ASSUM ((o) MP_TAC (AP_TERM `\x. x pow 2`))), part, part2, part3, part4, sufficient2;
qed by REWRITE_TAC [length_def; BETWEEN_THM; is_midpoint], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* But for another natural version, we need to use the reals.                *)
(* ------------------------------------------------------------------------- *)

needs "Examples/sos.ml";;

(* ------------------------------------------------------------------------- *)
(* The following, which we need as a lemma, needs the reals specifically.    *)
(* ------------------------------------------------------------------------- *)

let MIDPOINT = Miz3_inline.prove
 (`!m a b. between m (a,b) /\ length(a,m) = length(b,m)
           ==> is_midpoint m (a,b)`,
  ("@binding:100/thales.ml:57:4:MIDPOINT:0", {miz|!(m:real^2) (a:real^2) (b:real^2).
    (between:real^2->real^2#real^2->bool) (m:real^2)
    ((a:real^2),(b:real^2)) /\
    (length:real^2#real^2->real) ((a:real^2),(m:real^2)) =
    (length:real^2#real^2->real) ((b:real^2),(m:real^2))
    ==> (is_midpoint:real^2->real^2#real^2->bool) (m:real^2)
        ((a:real^2),(b:real^2)) [1]
proof
  let m a b be real^2;
  !(u:real).
      (m:real^2)$2 =
      (real_add:real->real->real)
      ((real_mul:real->real->real) (u:real) ((a:real^2)$2))
      ((real_mul:real->real->real)
       ((real_sub:real->real->real) ((real_of_num:num->real)1)
       (u:real))
      ((b:real^2)$2))
      ==> (m:real^2)$1 =
          (real_add:real->real->real)
          ((real_mul:real->real->real) (u:real) ((a:real^2)$1))
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           (u:real))
          ((b:real^2)$1))
      ==> (real_le:real->real->bool) (u:real)
          ((real_of_num:num->real)1)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (u:real)
      ==> (real_add:real->real->real)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((m:real^2)$1) ((a:real^2)$1))
          ((real_sub:real->real->real) ((m:real^2)$1) ((a:real^2)$1)))
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((m:real^2)$2) ((a:real^2)$2))
          ((real_sub:real->real->real) ((m:real^2)$2) ((a:real^2)$2))) =
          (real_add:real->real->real)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((m:real^2)$1) ((b:real^2)$1))
          ((real_sub:real->real->real) ((m:real^2)$1) ((b:real^2)$1)))
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((m:real^2)$2) ((b:real^2)$2))
          ((real_sub:real->real->real) ((m:real^2)$2) ((b:real^2)$2)))
      ==> (m:real^2)$1 =
          (real_mul:real->real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2))
          ((real_add:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) /\
          (m:real^2)$2 =
          (real_mul:real->real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2))
          ((real_add:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) [2]
  proof
    let u be real;
    assume (m:real^2)$2 =
           (real_add:real->real->real)
           ((real_mul:real->real->real) (u:real) ((a:real^2)$2))
           ((real_mul:real->real->real)
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u:real))
           ((b:real^2)$2)) [3];
    assume (m:real^2)$1 =
           (real_add:real->real->real)
           ((real_mul:real->real->real) (u:real) ((a:real^2)$1))
           ((real_mul:real->real->real)
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u:real))
           ((b:real^2)$1)) [4];
    assume (real_le:real->real->bool) (u:real)
           ((real_of_num:num->real)1) [5];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (u:real) [6];
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real)
    ==> (real_le:real->real->bool) (u:real) ((real_of_num:num->real)1)
    ==> (real_add:real->real->real)
    ((real_mul:real->real->real)
    ((real_sub:real->real->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) (u:real) ((a:real^2)$1))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
    ((b:real^2)$1)))
    ((a:real^2)$1))
    ((real_sub:real->real->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) (u:real) ((a:real^2)$1))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
    ((b:real^2)$1)))
    ((a:real^2)$1)))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) (u:real) ((a:real^2)$2))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
    ((b:real^2)$2)))
    ((a:real^2)$2))
    ((real_sub:real->real->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) (u:real) ((a:real^2)$2))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
    ((b:real^2)$2)))
    ((a:real^2)$2))) =
    (real_add:real->real->real)
    ((real_mul:real->real->real)
    ((real_sub:real->real->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) (u:real) ((a:real^2)$1))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
    ((b:real^2)$1)))
    ((b:real^2)$1))
    ((real_sub:real->real->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) (u:real) ((a:real^2)$1))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
    ((b:real^2)$1)))
    ((b:real^2)$1)))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) (u:real) ((a:real^2)$2))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
    ((b:real^2)$2)))
    ((b:real^2)$2))
    ((real_sub:real->real->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) (u:real) ((a:real^2)$2))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
    ((b:real^2)$2)))
    ((b:real^2)$2)))
    ==> (real_add:real->real->real)
    ((real_mul:real->real->real) (u:real) ((a:real^2)$1))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
    ((b:real^2)$1)) =
    (real_mul:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))
    ((real_add:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) /\
    (real_add:real->real->real)
    ((real_mul:real->real->real) (u:real) ((a:real^2)$2))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
    ((b:real^2)$2)) =
    (real_mul:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))
    ((real_add:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) [7]
      from CONV_TAC REAL_SOS;
    (real_add:real->real->real)
    ((real_mul:real->real->real)
    ((real_sub:real->real->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) (u:real) ((a:real^2)$1))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
    ((b:real^2)$1)))
    ((a:real^2)$1))
    ((real_sub:real->real->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) (u:real) ((a:real^2)$1))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
    ((b:real^2)$1)))
    ((a:real^2)$1)))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) (u:real) ((a:real^2)$2))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
    ((b:real^2)$2)))
    ((a:real^2)$2))
    ((real_sub:real->real->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) (u:real) ((a:real^2)$2))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
    ((b:real^2)$2)))
    ((a:real^2)$2))) =
    (real_add:real->real->real)
    ((real_mul:real->real->real)
    ((real_sub:real->real->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) (u:real) ((a:real^2)$1))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
    ((b:real^2)$1)))
    ((b:real^2)$1))
    ((real_sub:real->real->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) (u:real) ((a:real^2)$1))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
    ((b:real^2)$1)))
    ((b:real^2)$1)))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) (u:real) ((a:real^2)$2))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
    ((b:real^2)$2)))
    ((b:real^2)$2))
    ((real_sub:real->real->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) (u:real) ((a:real^2)$2))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
    ((b:real^2)$2)))
    ((b:real^2)$2)))
    ==> (real_add:real->real->real)
    ((real_mul:real->real->real) (u:real) ((a:real^2)$1))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
    ((b:real^2)$1)) =
    (real_mul:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))
    ((real_add:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) /\
    (real_add:real->real->real)
    ((real_mul:real->real->real) (u:real) ((a:real^2)$2))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
    ((b:real^2)$2)) =
    (real_mul:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))
    ((real_add:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),6,5,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),6,5,4,3,8;
  (?(u:real).
       (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
       (real_le:real->real->bool) (u:real) ((real_of_num:num->real)1) /\
       (m:real^2)$1 =
       (real_add:real->real->real)
       ((real_mul:real->real->real) (u:real) ((a:real^2)$1))
       ((real_mul:real->real->real)
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        (u:real))
       ((b:real^2)$1)) /\
       (m:real^2)$2 =
       (real_add:real->real->real)
       ((real_mul:real->real->real) (u:real) ((a:real^2)$2))
       ((real_mul:real->real->real)
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        (u:real))
       ((b:real^2)$2))) /\
  (real_add:real->real->real)
  ((real_mul:real->real->real)
   ((real_sub:real->real->real) ((m:real^2)$1) ((a:real^2)$1))
  ((real_sub:real->real->real) ((m:real^2)$1) ((a:real^2)$1)))
  ((real_mul:real->real->real)
   ((real_sub:real->real->real) ((m:real^2)$2) ((a:real^2)$2))
  ((real_sub:real->real->real) ((m:real^2)$2) ((a:real^2)$2))) =
  (real_add:real->real->real)
  ((real_mul:real->real->real)
   ((real_sub:real->real->real) ((m:real^2)$1) ((b:real^2)$1))
  ((real_sub:real->real->real) ((m:real^2)$1) ((b:real^2)$1)))
  ((real_mul:real->real->real)
   ((real_sub:real->real->real) ((m:real^2)$2) ((b:real^2)$2))
  ((real_sub:real->real->real) ((m:real^2)$2) ((b:real^2)$2)))
  ==> (m:real^2)$1 =
      (real_mul:real->real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))
      ((real_add:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) /\
      (m:real^2)$2 =
      (real_mul:real->real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))
      ((real_add:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)),2;
  (?(u:real).
       (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
       (real_le:real->real->bool) (u:real) ((real_of_num:num->real)1) /\
       (m:real^2) =
       (vector_add:real^2->real^2->real^2) ((u:real) % (a:real^2))
       ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
        (b:real^2))) /\
  (vector_sub:real^2->real^2->real^2) (m:real^2) (a:real^2) dot
  (vector_sub:real^2->real^2->real^2) (m:real^2) (a:real^2) =
  (vector_sub:real^2->real^2->real^2) (m:real^2) (b:real^2) dot
  (vector_sub:real^2->real^2->real^2) (m:real^2) (b:real^2)
  ==> (m:real^2) =
      (real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2) %
      (vector_add:real^2->real^2->real^2) (a:real^2) (b:real^2) [10] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [dot;
  SUM_2;
  VECTOR_SUB_COMPONENT;
  DIMINDEX_2;
  VECTOR_ADD_COMPONENT;
  orthogonal;
  CART_EQ;
  FORALL_2;
  VECTOR_MUL_COMPONENT;
  ARITH]),9;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [length_def; BETWEEN_THM; is_midpoint; NORM_EQ]),10;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now we get a more natural formulation of Thales's theorem.                *)
(* ------------------------------------------------------------------------- *)

let THALES = Miz3_inline.prove
 (`!centre radius a b c:real^2.
        length(a,centre) = radius /\
        length(b,centre) = radius /\
        length(c,centre) = radius /\
        between centre (a,b)
        ==> orthogonal (c - a) (c - b)`,
  ("@binding:100/thales.ml:71:4:THALES:0", {miz|forall centre radius a b c.
    length (a,centre) = radius /\
    length (b,centre) = radius /\
    length (c,centre) = radius /\
    between centre (a,b)
    ==> orthogonal (c - a) (c - b)
proof
  let centre be real^2;
  let radius be real;
  let a b c be real^2;
  assume length (a,centre) = radius /\
  length (b,centre) = radius /\
  length (c,centre) = radius /\
  between centre (a,b) [hyp];
  length (a,centre) = radius [part] by MESON_TAC, hyp;
  length (b,centre) = radius [part2] by MESON_TAC, hyp;
  length (c,centre) = radius [part3] by MESON_TAC, hyp;
  between centre (a,b) [part4] by MESON_TAC, hyp;
  is_midpoint centre (a,b) [first]
  proof
    between centre (a,b) /\ length (a,centre) = length (b,centre) [sufficient] by ASM_REWRITE_TAC [], part, part2, part4;
  qed by MATCH_MP_TAC MIDPOINT, sufficient;
  is_midpoint centre (a,b) ==> orthogonal (c - a) (c - b) [second]
  proof
    (centre - a) dot (centre - a) = radius pow 2
    ==> (centre - b) dot (centre - b) = radius pow 2
    ==> (centre - c) dot (centre - c) = radius pow 2
    ==> centre = &1 / &2 % (a + b)
    ==> (c - a) dot (c - b) = &0 [sufficient4]
    proof
      set rad = radius pow 2;
      radius pow 2 = rad [fold] by REFL_TAC;
      (centre$1 - a$1) * (centre$1 - a$1) +
      (centre$2 - a$2) * (centre$2 - a$2) =
      rad
      ==> (centre$1 - b$1) * (centre$1 - b$1) +
          (centre$2 - b$2) * (centre$2 - b$2) =
          rad
      ==> (centre$1 - c$1) * (centre$1 - c$1) +
          (centre$2 - c$2) * (centre$2 - c$2) =
          rad
      ==> centre$1 = &1 / &2 * (a$1 + b$1) /\
          centre$2 = &1 / &2 * (a$2 + b$2)
      ==> (c$1 - a$1) * (c$1 - b$1) + (c$2 - a$2) * (c$2 - b$2) = &0 [sufficient6] by CONV_TAC REAL_RING;
      (centre - a) dot (centre - a) = rad
      ==> (centre - b) dot (centre - b) = rad
      ==> (centre - c) dot (centre - c) = rad
      ==> centre = &1 / &2 % (a + b)
      ==> (c - a) dot (c - b) = &0 [sufficient5] by SIMP_TAC
        [dot;
        SUM_2;
        VECTOR_SUB_COMPONENT;
        DIMINDEX_2;
        VECTOR_ADD_COMPONENT;
        orthogonal;
        CART_EQ;
        FORALL_2;
        VECTOR_MUL_COMPONENT;
        ARITH], sufficient6;
      (centre - a) dot (centre - a) = rad
      ==> (centre - b) dot (centre - b) = rad
      ==> (centre - c) dot (centre - c) = rad
      ==> centre = &1 / &2 % (a + b)
      ==> (c - a) dot (c - b) = &0 [result] by POP_ASSUM_LIST (K ALL_TAC), fold, sufficient5;
    qed by result;
    (\x. x pow 2) (length (a,centre)) = (\x. x pow 2) radius
    ==> (\x. x pow 2) (length (b,centre)) = (\x. x pow 2) radius
    ==> (\x. x pow 2) (length (c,centre)) = (\x. x pow 2) radius
    ==> is_midpoint centre (a,b)
    ==> orthogonal (c - a) (c - b) [sufficient3] by REWRITE_TAC [length_def; is_midpoint; orthogonal; NORM_POW_2], sufficient4;
    is_midpoint centre (a,b) ==> orthogonal (c - a) (c - b) [sufficient2] by REPEAT (FIRST_X_ASSUM ((o) MP_TAC (AP_TERM `\x. x pow 2`))), part, part2, part3, sufficient3;
  qed by UNDISCH_THEN `between (centre:real^2) (a,b)` (K ALL_TAC), part, part2, part3, part4, sufficient2;
qed by SUBGOAL_THEN `is_midpoint centre (a,b)` MP_TAC, part, part2, part3, part4, first, second;
|miz}));;

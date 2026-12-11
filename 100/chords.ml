(* ========================================================================= *)
(* #55: Theorem on product of segments of chords.                            *)
(* ========================================================================= *)

needs "Multivariate/convex.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Geometric concepts.                                                       *)
(* ------------------------------------------------------------------------- *)

let BETWEEN_THM = Miz3_inline.prove
 (`between x (a,b) <=>
       ?u. &0 <= u /\ u <= &1 /\ x = u % a + (&1 - u) % b`,
  ("@binding:100/chords.ml:13:4:BETWEEN_THM:0", {miz|parameter x a b be real^?908004;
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

let length = new_definition
 `length(A:real^2,B:real^2) = norm(B - A)`;;

(* ------------------------------------------------------------------------- *)
(* One more special reduction theorem to avoid square roots.                 *)
(* ------------------------------------------------------------------------- *)

let lemma = Miz3_inline.prove
 (`!x y. &0 <= x /\ &0 <= y ==> (x pow 2 = y pow 2 <=> x = y)`,
  ("@binding:100/chords.ml:29:4:lemma:0", {miz|forall x y. &0 <= x /\ &0 <= y ==> (x pow 2 = y pow 2 <=> x = y)
proof
  let x y be real;
  assume &0 <= x /\ &0 <= y [hyp];
  x pow 2 = y pow 2 ==> x = y [forward]
  proof
    now [branch]
      assume x = y [hyp2];
      thus x * x = y * y ==> x = y by ASM_MESON_TAC [REAL_LT_MUL2; REAL_LT_REFL], hyp, hyp2;
    end;
    now [branch2]
      assume x < y [hyp3];
      thus x * x = y * y ==> x = y by ASM_MESON_TAC [REAL_LT_MUL2; REAL_LT_REFL], hyp, hyp3;
    end;
    now [branch3]
      assume y < x [hyp4];
      thus x * x = y * y ==> x = y by ASM_MESON_TAC [REAL_LT_MUL2; REAL_LT_REFL], hyp, hyp4;
    end;
    x * x = y * y ==> x = y [sufficient] by REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
      (SPECL [`x:real`; `y:real`] REAL_LT_TOTAL), hyp, branch, branch2, branch3;
  qed by SIMP_TAC [REAL_POW_2], hyp, sufficient;
  x = y ==> x pow 2 = y pow 2 [backward] by SIMP_TAC [REAL_POW_2];
qed by EQ_TAC, forward, backward;
|miz}));;

let NORM_CROSS = Miz3_inline.prove
 (`norm(a) * norm(b) = norm(c) * norm(d) <=>
   (a dot a) * (b dot b) = (c dot c) * (d dot d)`,
  ("@binding:100/chords.ml:36:4:NORM_CROSS:0", {miz|parameter a be real^?908079;
parameter b be real^?908081;
parameter c be real^?908086;
parameter d be real^?908088;
norm a * norm b = norm c * norm d <=>
(a dot a) * (b dot b) = (c dot c) * (d dot d)
proof
  &0 <= norm a * norm b /\ &0 <= norm c * norm d [sufficient2] by SIMP_TAC [NORM_POS_LE; REAL_LE_MUL];
  norm a * norm b = norm c * norm d <=>
  (norm a * norm b) pow 2 = (norm c * norm d) pow 2 [sufficient] by MATCH_MP_TAC (GSYM lemma), sufficient2;
qed by REWRITE_TAC [GSYM NORM_POW_2; GSYM REAL_POW_MUL], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now the main theorem.                                                     *)
(* ------------------------------------------------------------------------- *)

let SEGMENT_CHORDS = Miz3_inline.prove
 (`!centre radius q r s t b.
        between b (q,r) /\ between b (s,t) /\
        length(q,centre) = radius /\ length(r,centre) = radius /\
        length(s,centre) = radius /\ length(t,centre) = radius
        ==> length(q,b) * length(b,r) = length(s,b) * length(b,t)`,
  ("@binding:100/chords.ml:46:4:SEGMENT_CHORDS:0", {miz|!(centre:real^2) (radius:real) (q:real^2) (r:real^2) (s:real^2) (t:real^2) 
    (b:real^2).
    (between:real^2->real^2#real^2->bool) (b:real^2)
    ((q:real^2),(r:real^2)) /\
    (between:real^2->real^2#real^2->bool) (b:real^2)
    ((s:real^2),(t:real^2)) /\
    (length:real^2#real^2->real) ((q:real^2),(centre:real^2)) =
    (radius:real) /\
    (length:real^2#real^2->real) ((r:real^2),(centre:real^2)) =
    (radius:real) /\
    (length:real^2#real^2->real) ((s:real^2),(centre:real^2)) =
    (radius:real) /\
    (length:real^2#real^2->real) ((t:real^2),(centre:real^2)) =
    (radius:real)
    ==> (real_mul:real->real->real)
        ((length:real^2#real^2->real) ((q:real^2),(b:real^2)))
        ((length:real^2#real^2->real) ((b:real^2),(r:real^2))) =
        (real_mul:real->real->real)
        ((length:real^2#real^2->real) ((s:real^2),(b:real^2)))
        ((length:real^2#real^2->real) ((b:real^2),(t:real^2))) [1]
proof
  !(centre:real^2) (q:real^2) (r:real^2) (s:real^2) (b:real^2) (t:real^2) 
      (radius:real).
      (between:real^2->real^2#real^2->bool) (b:real^2)
      ((q:real^2),(r:real^2)) /\
      (between:real^2->real^2#real^2->bool) (b:real^2)
      ((s:real^2),(t:real^2)) /\
      (length:real^2#real^2->real) ((q:real^2),(centre:real^2)) =
      (radius:real) /\
      (length:real^2#real^2->real) ((r:real^2),(centre:real^2)) =
      (radius:real) /\
      (length:real^2#real^2->real) ((s:real^2),(centre:real^2)) =
      (radius:real) /\
      (length:real^2#real^2->real) ((t:real^2),(centre:real^2)) =
      (radius:real)
      ==> (real_mul:real->real->real)
          ((length:real^2#real^2->real) ((q:real^2),(b:real^2)))
          ((length:real^2#real^2->real) ((b:real^2),(r:real^2))) =
          (real_mul:real->real->real)
          ((length:real^2#real^2->real) ((s:real^2),(b:real^2)))
          ((length:real^2#real^2->real) ((b:real^2),(t:real^2))) [2]
  proof
    let centre q r s b t be real^2;
    let radius be real;
    !(u:real).
    (b:real^2) =
    (vector_add:real^2->real^2->real^2) ((u:real) % (q:real^2))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
    (r:real^2))
    ==> (real_le:real->real->bool) (u:real) ((real_of_num:num->real)1)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real)
    ==> (?(u:real).
       (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
       (real_le:real->real->bool) (u:real) ((real_of_num:num->real)1) /\
       (b:real^2) =
       (vector_add:real^2->real^2->real^2) ((u:real) % (s:real^2))
       ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
        (t:real^2))) /\
    (vector_norm:real^2->real)
    ((vector_sub:real^2->real^2->real^2) (centre:real^2) (q:real^2)) =
    (radius:real) /\
    (vector_norm:real^2->real)
    ((vector_sub:real^2->real^2->real^2) (centre:real^2) (r:real^2)) =
    (radius:real) /\
    (vector_norm:real^2->real)
    ((vector_sub:real^2->real^2->real^2) (centre:real^2) (s:real^2)) =
    (radius:real) /\
    (vector_norm:real^2->real)
    ((vector_sub:real^2->real^2->real^2) (centre:real^2) (t:real^2)) =
    (radius:real)
    ==> (real_mul:real->real->real)
    ((vector_sub:real^2->real^2->real^2) (b:real^2) (q:real^2) dot
    (vector_sub:real^2->real^2->real^2) (b:real^2) (q:real^2))
    ((vector_sub:real^2->real^2->real^2) (r:real^2) (b:real^2) dot
    (vector_sub:real^2->real^2->real^2) (r:real^2) (b:real^2)) =
    (real_mul:real->real->real)
    ((vector_sub:real^2->real^2->real^2) (b:real^2) (s:real^2) dot
    (vector_sub:real^2->real^2->real^2) (b:real^2) (s:real^2))
    ((vector_sub:real^2->real^2->real^2) (t:real^2) (b:real^2) dot
    (vector_sub:real^2->real^2->real^2) (t:real^2) (b:real^2)) [3]
    proof
      let u be real;
      assume (b:real^2) =
             (vector_add:real^2->real^2->real^2)
             ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2)) [4];
      assume (real_le:real->real->bool) (u:real)
             ((real_of_num:num->real)1) [5];
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (u:real) [6];
      !(v:real).
          (vector_add:real^2->real^2->real^2) ((u:real) % (q:real^2))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
           (u:real) %
           (r:real^2)) =
          (vector_add:real^2->real^2->real^2) ((v:real) % (s:real^2))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
           (v:real) %
           (t:real^2))
          ==> (real_le:real->real->bool) (v:real)
              ((real_of_num:num->real)1)
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              (v:real)
          ==> (vector_norm:real^2->real)
              ((vector_sub:real^2->real^2->real^2) (centre:real^2)
              (q:real^2)) =
              (radius:real) /\
              (vector_norm:real^2->real)
              ((vector_sub:real^2->real^2->real^2) (centre:real^2)
              (r:real^2)) =
              (radius:real) /\
              (vector_norm:real^2->real)
              ((vector_sub:real^2->real^2->real^2) (centre:real^2)
              (s:real^2)) =
              (radius:real) /\
              (vector_norm:real^2->real)
              ((vector_sub:real^2->real^2->real^2) (centre:real^2)
              (t:real^2)) =
              (radius:real)
          ==> (real_mul:real->real->real)
              ((vector_sub:real^2->real^2->real^2)
               ((vector_add:real^2->real^2->real^2)
                ((u:real) % (q:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real) %
                (r:real^2)))
               (q:real^2) dot
               (vector_sub:real^2->real^2->real^2)
               ((vector_add:real^2->real^2->real^2)
                ((u:real) % (q:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real) %
                (r:real^2)))
               (q:real^2))
              ((vector_sub:real^2->real^2->real^2) (r:real^2)
               ((vector_add:real^2->real^2->real^2)
                ((u:real) % (q:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real) %
                (r:real^2))) dot
               (vector_sub:real^2->real^2->real^2) (r:real^2)
               ((vector_add:real^2->real^2->real^2)
                ((u:real) % (q:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real) %
                (r:real^2)))) =
              (real_mul:real->real->real)
              ((vector_sub:real^2->real^2->real^2)
               ((vector_add:real^2->real^2->real^2)
                ((u:real) % (q:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real) %
                (r:real^2)))
               (s:real^2) dot
               (vector_sub:real^2->real^2->real^2)
               ((vector_add:real^2->real^2->real^2)
                ((u:real) % (q:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real) %
                (r:real^2)))
               (s:real^2))
              ((vector_sub:real^2->real^2->real^2) (t:real^2)
               ((vector_add:real^2->real^2->real^2)
                ((u:real) % (q:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real) %
                (r:real^2))) dot
               (vector_sub:real^2->real^2->real^2) (t:real^2)
               ((vector_add:real^2->real^2->real^2)
                ((u:real) % (q:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real) %
                (r:real^2)))) [7]
      proof
        let v be real;
        assume (vector_add:real^2->real^2->real^2)
               ((u:real) % (q:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real) %
                (r:real^2)) =
               (vector_add:real^2->real^2->real^2)
               ((v:real) % (s:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (v:real) %
                (t:real^2)) [8];
        assume (real_le:real->real->bool) (v:real)
               ((real_of_num:num->real)1) [9];
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (v:real) [10];
        !(rad:real).
            (real_pow:real->num->real) (radius:real) 2 = (rad:real)
            ==> (vector_add:real^2->real^2->real^2)
                ((v:real) % (s:real^2))
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                 (v:real) %
                 (t:real^2)) =
                (vector_add:real^2->real^2->real^2)
                ((u:real) % (q:real^2))
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                 (u:real) %
                 (r:real^2))
            ==> (vector_sub:real^2->real^2->real^2) (centre:real^2)
                (t:real^2) dot
                (vector_sub:real^2->real^2->real^2) (centre:real^2)
                (t:real^2) =
                (rad:real)
            ==> (vector_sub:real^2->real^2->real^2) (centre:real^2)
                (s:real^2) dot
                (vector_sub:real^2->real^2->real^2) (centre:real^2)
                (s:real^2) =
                (rad:real)
            ==> (vector_sub:real^2->real^2->real^2) (centre:real^2)
                (r:real^2) dot
                (vector_sub:real^2->real^2->real^2) (centre:real^2)
                (r:real^2) =
                (rad:real)
            ==> (vector_sub:real^2->real^2->real^2) (centre:real^2)
                (q:real^2) dot
                (vector_sub:real^2->real^2->real^2) (centre:real^2)
                (q:real^2) =
                (rad:real)
            ==> (real_mul:real->real->real)
                ((vector_sub:real^2->real^2->real^2)
                 ((vector_add:real^2->real^2->real^2)
                  ((u:real) % (q:real^2))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                  (u:real) %
                  (r:real^2)))
                 (q:real^2) dot
                 (vector_sub:real^2->real^2->real^2)
                 ((vector_add:real^2->real^2->real^2)
                  ((u:real) % (q:real^2))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                  (u:real) %
                  (r:real^2)))
                 (q:real^2))
                ((vector_sub:real^2->real^2->real^2) (r:real^2)
                 ((vector_add:real^2->real^2->real^2)
                  ((u:real) % (q:real^2))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                  (u:real) %
                  (r:real^2))) dot
                 (vector_sub:real^2->real^2->real^2) (r:real^2)
                 ((vector_add:real^2->real^2->real^2)
                  ((u:real) % (q:real^2))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                  (u:real) %
                  (r:real^2)))) =
                (real_mul:real->real->real)
                ((vector_sub:real^2->real^2->real^2)
                 ((vector_add:real^2->real^2->real^2)
                  ((u:real) % (q:real^2))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                  (u:real) %
                  (r:real^2)))
                 (s:real^2) dot
                 (vector_sub:real^2->real^2->real^2)
                 ((vector_add:real^2->real^2->real^2)
                  ((u:real) % (q:real^2))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                  (u:real) %
                  (r:real^2)))
                 (s:real^2))
                ((vector_sub:real^2->real^2->real^2) (t:real^2)
                 ((vector_add:real^2->real^2->real^2)
                  ((u:real) % (q:real^2))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                  (u:real) %
                  (r:real^2))) dot
                 (vector_sub:real^2->real^2->real^2) (t:real^2)
                 ((vector_add:real^2->real^2->real^2)
                  ((u:real) % (q:real^2))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                  (u:real) %
                  (r:real^2)))) [11]
        proof
          let rad be real;
          assume (real_pow:real->num->real) (radius:real) 2 =
                 (rad:real) [12];
          (real_add:real->real->real)
          ((real_mul:real->real->real) (v:real) ((s:real^2)$1))
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           (v:real))
          ((t:real^2)$1)) =
          (real_add:real->real->real)
          ((real_mul:real->real->real) (u:real) ((q:real^2)$1))
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           (u:real))
          ((r:real^2)$1)) /\
          (real_add:real->real->real)
          ((real_mul:real->real->real) (v:real) ((s:real^2)$2))
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           (v:real))
          ((t:real^2)$2)) =
          (real_add:real->real->real)
          ((real_mul:real->real->real) (u:real) ((q:real^2)$2))
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           (u:real))
          ((r:real^2)$2))
          ==> (real_add:real->real->real)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((centre:real^2)$1)
               ((t:real^2)$1))
              ((real_sub:real->real->real) ((centre:real^2)$1)
              ((t:real^2)$1)))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((centre:real^2)$2)
               ((t:real^2)$2))
              ((real_sub:real->real->real) ((centre:real^2)$2)
              ((t:real^2)$2))) =
              (rad:real)
          ==> (real_add:real->real->real)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((centre:real^2)$1)
               ((s:real^2)$1))
              ((real_sub:real->real->real) ((centre:real^2)$1)
              ((s:real^2)$1)))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((centre:real^2)$2)
               ((s:real^2)$2))
              ((real_sub:real->real->real) ((centre:real^2)$2)
              ((s:real^2)$2))) =
              (rad:real)
          ==> (real_add:real->real->real)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((centre:real^2)$1)
               ((r:real^2)$1))
              ((real_sub:real->real->real) ((centre:real^2)$1)
              ((r:real^2)$1)))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((centre:real^2)$2)
               ((r:real^2)$2))
              ((real_sub:real->real->real) ((centre:real^2)$2)
              ((r:real^2)$2))) =
              (rad:real)
          ==> (real_add:real->real->real)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((centre:real^2)$1)
               ((q:real^2)$1))
              ((real_sub:real->real->real) ((centre:real^2)$1)
              ((q:real^2)$1)))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((centre:real^2)$2)
               ((q:real^2)$2))
              ((real_sub:real->real->real) ((centre:real^2)$2)
              ((q:real^2)$2))) =
              (rad:real)
          ==> (real_mul:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_sub:real->real->real)
                 ((real_add:real->real->real)
                  ((real_mul:real->real->real) (u:real) ((q:real^2)$1))
                 ((real_mul:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)1)
                  (u:real))
                 ((r:real^2)$1)))
                ((q:real^2)$1))
               ((real_sub:real->real->real)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real) (u:real) ((q:real^2)$1))
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 (u:real))
                ((r:real^2)$1)))
               ((q:real^2)$1)))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real) (u:real) ((q:real^2)$2))
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 (u:real))
                ((r:real^2)$2)))
               ((q:real^2)$2))
              ((real_sub:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (u:real) ((q:real^2)$2))
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real))
               ((r:real^2)$2)))
              ((q:real^2)$2))))
              ((real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) ((r:real^2)$1)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real) (u:real) ((q:real^2)$1))
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 (u:real))
                ((r:real^2)$1))))
               ((real_sub:real->real->real) ((r:real^2)$1)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (u:real) ((q:real^2)$1))
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real))
               ((r:real^2)$1)))))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((r:real^2)$2)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (u:real) ((q:real^2)$2))
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real))
               ((r:real^2)$2))))
              ((real_sub:real->real->real) ((r:real^2)$2)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (u:real) ((q:real^2)$2))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u:real))
              ((r:real^2)$2)))))) =
              (real_mul:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_sub:real->real->real)
                 ((real_add:real->real->real)
                  ((real_mul:real->real->real) (u:real) ((q:real^2)$1))
                 ((real_mul:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)1)
                  (u:real))
                 ((r:real^2)$1)))
                ((s:real^2)$1))
               ((real_sub:real->real->real)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real) (u:real) ((q:real^2)$1))
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 (u:real))
                ((r:real^2)$1)))
               ((s:real^2)$1)))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real) (u:real) ((q:real^2)$2))
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 (u:real))
                ((r:real^2)$2)))
               ((s:real^2)$2))
              ((real_sub:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (u:real) ((q:real^2)$2))
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real))
               ((r:real^2)$2)))
              ((s:real^2)$2))))
              ((real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) ((t:real^2)$1)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real) (u:real) ((q:real^2)$1))
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 (u:real))
                ((r:real^2)$1))))
               ((real_sub:real->real->real) ((t:real^2)$1)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (u:real) ((q:real^2)$1))
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real))
               ((r:real^2)$1)))))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((t:real^2)$2)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (u:real) ((q:real^2)$2))
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real))
               ((r:real^2)$2))))
              ((real_sub:real->real->real) ((t:real^2)$2)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (u:real) ((q:real^2)$2))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u:real))
              ((r:real^2)$2)))))) [13] from CONV_TAC REAL_RING;
          (vector_add:real^2->real^2->real^2) ((v:real) % (s:real^2))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
           (v:real) %
           (t:real^2)) =
          (vector_add:real^2->real^2->real^2) ((u:real) % (q:real^2))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
           (u:real) %
           (r:real^2))
          ==> (vector_sub:real^2->real^2->real^2) (centre:real^2)
              (t:real^2) dot
              (vector_sub:real^2->real^2->real^2) (centre:real^2)
              (t:real^2) =
              (rad:real)
          ==> (vector_sub:real^2->real^2->real^2) (centre:real^2)
              (s:real^2) dot
              (vector_sub:real^2->real^2->real^2) (centre:real^2)
              (s:real^2) =
              (rad:real)
          ==> (vector_sub:real^2->real^2->real^2) (centre:real^2)
              (r:real^2) dot
              (vector_sub:real^2->real^2->real^2) (centre:real^2)
              (r:real^2) =
              (rad:real)
          ==> (vector_sub:real^2->real^2->real^2) (centre:real^2)
              (q:real^2) dot
              (vector_sub:real^2->real^2->real^2) (centre:real^2)
              (q:real^2) =
              (rad:real)
          ==> (real_mul:real->real->real)
              ((vector_sub:real^2->real^2->real^2)
               ((vector_add:real^2->real^2->real^2)
                ((u:real) % (q:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real) %
                (r:real^2)))
               (q:real^2) dot
               (vector_sub:real^2->real^2->real^2)
               ((vector_add:real^2->real^2->real^2)
                ((u:real) % (q:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real) %
                (r:real^2)))
               (q:real^2))
              ((vector_sub:real^2->real^2->real^2) (r:real^2)
               ((vector_add:real^2->real^2->real^2)
                ((u:real) % (q:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real) %
                (r:real^2))) dot
               (vector_sub:real^2->real^2->real^2) (r:real^2)
               ((vector_add:real^2->real^2->real^2)
                ((u:real) % (q:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real) %
                (r:real^2)))) =
              (real_mul:real->real->real)
              ((vector_sub:real^2->real^2->real^2)
               ((vector_add:real^2->real^2->real^2)
                ((u:real) % (q:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real) %
                (r:real^2)))
               (s:real^2) dot
               (vector_sub:real^2->real^2->real^2)
               ((vector_add:real^2->real^2->real^2)
                ((u:real) % (q:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real) %
                (r:real^2)))
               (s:real^2))
              ((vector_sub:real^2->real^2->real^2) (t:real^2)
               ((vector_add:real^2->real^2->real^2)
                ((u:real) % (q:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real) %
                (r:real^2))) dot
               (vector_sub:real^2->real^2->real^2) (t:real^2)
               ((vector_add:real^2->real^2->real^2)
                ((u:real) % (q:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real) %
                (r:real^2)))) [14] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [dot;
  SUM_2;
  VECTOR_SUB_COMPONENT;
  DIMINDEX_2;
  VECTOR_ADD_COMPONENT;
  CART_EQ;
  FORALL_2;
  VECTOR_MUL_COMPONENT;
  ARITH]),13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM_LIST (K ALL_TAC)),6,5,10,9,12,14;
        (vector_add:real^2->real^2->real^2) ((v:real) % (s:real^2))
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (v:real) %
         (t:real^2)) =
        (vector_add:real^2->real^2->real^2) ((u:real) % (q:real^2))
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (u:real) %
         (r:real^2))
        ==> (vector_sub:real^2->real^2->real^2) (centre:real^2)
            (t:real^2) dot
            (vector_sub:real^2->real^2->real^2) (centre:real^2)
            (t:real^2) =
            (real_pow:real->num->real) (radius:real) 2
        ==> (vector_sub:real^2->real^2->real^2) (centre:real^2)
            (s:real^2) dot
            (vector_sub:real^2->real^2->real^2) (centre:real^2)
            (s:real^2) =
            (real_pow:real->num->real) (radius:real) 2
        ==> (vector_sub:real^2->real^2->real^2) (centre:real^2)
            (r:real^2) dot
            (vector_sub:real^2->real^2->real^2) (centre:real^2)
            (r:real^2) =
            (real_pow:real->num->real) (radius:real) 2
        ==> (vector_sub:real^2->real^2->real^2) (centre:real^2)
            (q:real^2) dot
            (vector_sub:real^2->real^2->real^2) (centre:real^2)
            (q:real^2) =
            (real_pow:real->num->real) (radius:real) 2
        ==> (real_mul:real->real->real)
            ((vector_sub:real^2->real^2->real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2)))
             (q:real^2) dot
             (vector_sub:real^2->real^2->real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2)))
             (q:real^2))
            ((vector_sub:real^2->real^2->real^2) (r:real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2))) dot
             (vector_sub:real^2->real^2->real^2) (r:real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2)))) =
            (real_mul:real->real->real)
            ((vector_sub:real^2->real^2->real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2)))
             (s:real^2) dot
             (vector_sub:real^2->real^2->real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2)))
             (s:real^2))
            ((vector_sub:real^2->real^2->real^2) (t:real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2))) dot
             (vector_sub:real^2->real^2->real^2) (t:real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2)))) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "rad = radius pow 2")),6,5,10,9,11;
        (vector_add:real^2->real^2->real^2) ((v:real) % (s:real^2))
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (v:real) %
         (t:real^2)) =
        (vector_add:real^2->real^2->real^2) ((u:real) % (q:real^2))
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (u:real) %
         (r:real^2))
        ==> (\(x:real). (real_pow:real->num->real) (x:real) 2)
            ((vector_norm:real^2->real)
            ((vector_sub:real^2->real^2->real^2) (centre:real^2)
            (t:real^2))) =
            (\(x:real). (real_pow:real->num->real) (x:real) 2)
            (radius:real)
        ==> (\(x:real). (real_pow:real->num->real) (x:real) 2)
            ((vector_norm:real^2->real)
            ((vector_sub:real^2->real^2->real^2) (centre:real^2)
            (s:real^2))) =
            (\(x:real). (real_pow:real->num->real) (x:real) 2)
            (radius:real)
        ==> (\(x:real). (real_pow:real->num->real) (x:real) 2)
            ((vector_norm:real^2->real)
            ((vector_sub:real^2->real^2->real^2) (centre:real^2)
            (r:real^2))) =
            (\(x:real). (real_pow:real->num->real) (x:real) 2)
            (radius:real)
        ==> (\(x:real). (real_pow:real->num->real) (x:real) 2)
            ((vector_norm:real^2->real)
            ((vector_sub:real^2->real^2->real^2) (centre:real^2)
            (q:real^2))) =
            (\(x:real). (real_pow:real->num->real) (x:real) 2)
            (radius:real)
        ==> (real_mul:real->real->real)
            ((vector_sub:real^2->real^2->real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2)))
             (q:real^2) dot
             (vector_sub:real^2->real^2->real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2)))
             (q:real^2))
            ((vector_sub:real^2->real^2->real^2) (r:real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2))) dot
             (vector_sub:real^2->real^2->real^2) (r:real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2)))) =
            (real_mul:real->real->real)
            ((vector_sub:real^2->real^2->real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2)))
             (s:real^2) dot
             (vector_sub:real^2->real^2->real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2)))
             (s:real^2))
            ((vector_sub:real^2->real^2->real^2) (t:real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2))) dot
             (vector_sub:real^2->real^2->real^2) (t:real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2)))) [16]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NORM_POW_2])),6,5,10,9,15;
        (\(x:real). (real_pow:real->num->real) (x:real) 2)
        ((vector_norm:real^2->real)
        ((vector_sub:real^2->real^2->real^2) (centre:real^2)
        (t:real^2))) =
        (\(x:real). (real_pow:real->num->real) (x:real) 2)
        (radius:real)
        ==> (\(x:real). (real_pow:real->num->real) (x:real) 2)
            ((vector_norm:real^2->real)
            ((vector_sub:real^2->real^2->real^2) (centre:real^2)
            (s:real^2))) =
            (\(x:real). (real_pow:real->num->real) (x:real) 2)
            (radius:real)
        ==> (\(x:real). (real_pow:real->num->real) (x:real) 2)
            ((vector_norm:real^2->real)
            ((vector_sub:real^2->real^2->real^2) (centre:real^2)
            (r:real^2))) =
            (\(x:real). (real_pow:real->num->real) (x:real) 2)
            (radius:real)
        ==> (\(x:real). (real_pow:real->num->real) (x:real) 2)
            ((vector_norm:real^2->real)
            ((vector_sub:real^2->real^2->real^2) (centre:real^2)
            (q:real^2))) =
            (\(x:real). (real_pow:real->num->real) (x:real) 2)
            (radius:real)
        ==> (real_mul:real->real->real)
            ((vector_sub:real^2->real^2->real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2)))
             (q:real^2) dot
             (vector_sub:real^2->real^2->real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2)))
             (q:real^2))
            ((vector_sub:real^2->real^2->real^2) (r:real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2))) dot
             (vector_sub:real^2->real^2->real^2) (r:real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2)))) =
            (real_mul:real->real->real)
            ((vector_sub:real^2->real^2->real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2)))
             (s:real^2) dot
             (vector_sub:real^2->real^2->real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2)))
             (s:real^2))
            ((vector_sub:real^2->real^2->real^2) (t:real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2))) dot
             (vector_sub:real^2->real^2->real^2) (t:real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (q:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (r:real^2)))) [17]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC SYM))),6,5,10,9,8,16;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  (REPEAT_TCL CONJUNCTS_THEN
     ((o) MP_TAC (AP_TERM (parse_term "\\x. x pow 2"))))),6,5,10,9,8,17;
      (?(u':real).
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (u':real) /\
           (real_le:real->real->bool) (u':real)
           ((real_of_num:num->real)1) /\
           (vector_add:real^2->real^2->real^2) ((u:real) % (q:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u:real) %
            (r:real^2)) =
           (vector_add:real^2->real^2->real^2) ((u':real) % (s:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u':real) %
            (t:real^2))) /\
      (vector_norm:real^2->real)
      ((vector_sub:real^2->real^2->real^2) (centre:real^2) (q:real^2)) =
      (radius:real) /\
      (vector_norm:real^2->real)
      ((vector_sub:real^2->real^2->real^2) (centre:real^2) (r:real^2)) =
      (radius:real) /\
      (vector_norm:real^2->real)
      ((vector_sub:real^2->real^2->real^2) (centre:real^2) (s:real^2)) =
      (radius:real) /\
      (vector_norm:real^2->real)
      ((vector_sub:real^2->real^2->real^2) (centre:real^2) (t:real^2)) =
      (radius:real)
      ==> (real_mul:real->real->real)
          ((vector_sub:real^2->real^2->real^2)
           ((vector_add:real^2->real^2->real^2) ((u:real) % (q:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u:real) %
            (r:real^2)))
           (q:real^2) dot
           (vector_sub:real^2->real^2->real^2)
           ((vector_add:real^2->real^2->real^2) ((u:real) % (q:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u:real) %
            (r:real^2)))
           (q:real^2))
          ((vector_sub:real^2->real^2->real^2) (r:real^2)
           ((vector_add:real^2->real^2->real^2) ((u:real) % (q:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u:real) %
            (r:real^2))) dot
           (vector_sub:real^2->real^2->real^2) (r:real^2)
           ((vector_add:real^2->real^2->real^2) ((u:real) % (q:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u:real) %
            (r:real^2)))) =
          (real_mul:real->real->real)
          ((vector_sub:real^2->real^2->real^2)
           ((vector_add:real^2->real^2->real^2) ((u:real) % (q:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u:real) %
            (r:real^2)))
           (s:real^2) dot
           (vector_sub:real^2->real^2->real^2)
           ((vector_add:real^2->real^2->real^2) ((u:real) % (q:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u:real) %
            (r:real^2)))
           (s:real^2))
          ((vector_sub:real^2->real^2->real^2) (t:real^2)
           ((vector_add:real^2->real^2->real^2) ((u:real) % (q:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u:real) %
            (r:real^2))) dot
           (vector_sub:real^2->real^2->real^2) (t:real^2)
           ((vector_add:real^2->real^2->real^2) ((u:real) % (q:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u:real) %
            (r:real^2)))) [18] by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term "v:real") STRIP_ASSUME_TAC)
     MP_TAC)),6,5,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),6,5,4,18;
    (?(u:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
    (real_le:real->real->bool) (u:real) ((real_of_num:num->real)1) /\
    (b:real^2) =
    (vector_add:real^2->real^2->real^2) ((u:real) % (q:real^2))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
    (r:real^2))) /\
    (?(u:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
    (real_le:real->real->bool) (u:real) ((real_of_num:num->real)1) /\
    (b:real^2) =
    (vector_add:real^2->real^2->real^2) ((u:real) % (s:real^2))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
    (t:real^2))) /\
    (vector_norm:real^2->real)
    ((vector_sub:real^2->real^2->real^2) (centre:real^2) (q:real^2)) =
    (radius:real) /\
    (vector_norm:real^2->real)
    ((vector_sub:real^2->real^2->real^2) (centre:real^2) (r:real^2)) =
    (radius:real) /\
    (vector_norm:real^2->real)
    ((vector_sub:real^2->real^2->real^2) (centre:real^2) (s:real^2)) =
    (radius:real) /\
    (vector_norm:real^2->real)
    ((vector_sub:real^2->real^2->real^2) (centre:real^2) (t:real^2)) =
    (radius:real)
    ==> (real_mul:real->real->real)
    ((vector_sub:real^2->real^2->real^2) (b:real^2) (q:real^2) dot
    (vector_sub:real^2->real^2->real^2) (b:real^2) (q:real^2))
    ((vector_sub:real^2->real^2->real^2) (r:real^2) (b:real^2) dot
    (vector_sub:real^2->real^2->real^2) (r:real^2) (b:real^2)) =
    (real_mul:real->real->real)
    ((vector_sub:real^2->real^2->real^2) (b:real^2) (s:real^2) dot
    (vector_sub:real^2->real^2->real^2) (b:real^2) (s:real^2))
    ((vector_sub:real^2->real^2->real^2) (t:real^2) (b:real^2) dot
    (vector_sub:real^2->real^2->real^2) (t:real^2) (b:real^2)) [19] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term "u:real") STRIP_ASSUME_TAC)
     MP_TAC)),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [length; NORM_CROSS; BETWEEN_THM]),19;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

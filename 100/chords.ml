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
  ("@binding:100/chords.ml:46:4:SEGMENT_CHORDS:0", {miz|forall centre radius q r s t b.
  between b (q,r) /\ between b (s,t) /\
  length(q,centre) = radius /\ length(r,centre) = radius /\
  length(s,centre) = radius /\ length(t,centre) = radius
  ==> length(q,b) * length(b,r) = length(s,b) * length(b,t) [segment_chords]
proof
  let centre be real^2;
  let radius be real;
  let q r s t b be real^2;
  assume between b (q,r) /\ between b (s,t) /\
         length(q,centre) = radius /\ length(r,centre) = radius /\
         length(s,centre) = radius /\ length(t,centre) = radius [chords];

  (forall a d p u.
     p = u % a + (&1 - u) % d /\
     (centre - a) dot (centre - a) = radius pow 2 /\
     (centre - d) dot (centre - d) = radius pow 2
     ==> ((p - a) dot (p - a)) * ((d - p) dot (d - p)) =
         (radius pow 2 - (centre - p) dot (centre - p)) pow 2) [power_identity]
  proof
    let a d p be real^2;
    let u be real;
    assume p = u % a + (&1 - u) % d /\
         (centre - a) dot (centre - a) = radius pow 2 /\
         (centre - d) dot (centre - d) = radius pow 2 [a_d_radii];
    p = u % a + (&1 - u) % d [position] by MESON_TAC,a_d_radii;
    p - a = (&1 - u) % (d - a) [first_vector]
      by (ASM_REWRITE_TAC [VECTOR_SUB_LDISTRIB; VECTOR_SUB_RDISTRIB; VECTOR_MUL_LID] THEN
          VECTOR_ARITH_TAC),position;
    d - p = u % (d - a) [second_vector]
      by (ASM_REWRITE_TAC [VECTOR_SUB_LDISTRIB; VECTOR_SUB_RDISTRIB; VECTOR_MUL_LID] THEN
          VECTOR_ARITH_TAC),position;
    (centre - p) dot (centre - p) + (u * (&1 - u)) * ((d - a) dot (d - a)) =
      u * ((centre - a) dot (centre - a)) + (&1 - u) * ((centre - d) dot (centre - d)) [affine_square]
      by (ASM_REWRITE_TAC [DOT_LADD; DOT_RADD; DOT_LSUB; DOT_RSUB; DOT_LMUL; DOT_RMUL]
          THEN CONV_TAC REAL_RING),position;
    radius pow 2 - (centre - p) dot (centre - p) = (u * (&1 - u)) * ((d - a) dot (d - a)) [power]
      by (UNDISCH_TAC `(centre - p:real^2) dot (centre - p) + (u * (&1 - u)) * ((d - a) dot (d - a)) =
              u * ((centre - a) dot (centre - a)) + (&1 - u) * ((centre - d) dot (centre - d))`
          THEN ASM_REWRITE_TAC [] THEN CONV_TAC REAL_RING),a_d_radii,affine_square;
  qed by (ASM_REWRITE_TAC [DOT_LMUL; DOT_RMUL] THEN CONV_TAC REAL_RING),first_vector,second_vector,power;

  between b (q,r) [first_between] by MESON_TAC,chords;
  between b (s,t) [second_between] by MESON_TAC,chords;
  consider u such that b = u % q + (&1 - u) % r [first_intersection]
    by (UNDISCH_TAC `between (b:real^2) (q,r)` THEN
        REWRITE_TAC [BETWEEN_THM] THEN MESON_TAC []),first_between;
  consider v such that b = v % s + (&1 - v) % t [second_intersection]
    by (UNDISCH_TAC `between (b:real^2) (s,t)` THEN
        REWRITE_TAC [BETWEEN_THM] THEN MESON_TAC []),second_between;
  (centre - q) dot (centre - q) = radius pow 2 /\
  (centre - r) dot (centre - r) = radius pow 2 /\
  (centre - s) dot (centre - s) = radius pow 2 /\
  (centre - t) dot (centre - t) = radius pow 2 [squared_radii]
    by (REWRITE_TAC [GSYM NORM_POW_2; GSYM length] THEN ASM_REWRITE_TAC []),chords;
  ((b - q) dot (b - q)) * ((r - b) dot (r - b)) =
    (radius pow 2 - (centre - b) dot (centre - b)) pow 2 [first_product]
    by MESON_TAC,power_identity,first_intersection,squared_radii;
  ((b - s) dot (b - s)) * ((t - b) dot (t - b)) =
    (radius pow 2 - (centre - b) dot (centre - b)) pow 2 [second_product]
    by MESON_TAC,power_identity,second_intersection,squared_radii;
qed by (REWRITE_TAC [length; NORM_CROSS] THEN ASM_MESON_TAC []),first_product,second_product;
|miz}));;

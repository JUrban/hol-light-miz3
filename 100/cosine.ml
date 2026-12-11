(* ========================================================================= *)
(* The law of cosines, of sines, and sum of angles of a triangle.            *)
(* ========================================================================= *)

needs "Multivariate/transcendentals.ml";;

prioritize_vector();;

(* ------------------------------------------------------------------------- *)
(* Angle between vectors (always 0 <= angle <= pi).                          *)
(* ------------------------------------------------------------------------- *)

let vangle = new_definition
 `vangle x y = if x = vec 0 \/ y = vec 0 then pi / &2
               else acs((x dot y) / (norm x * norm y))`;;

(* ------------------------------------------------------------------------- *)
(* Traditional geometric notion of angle (but always 0 <= theta <= pi).      *)
(* ------------------------------------------------------------------------- *)

let angle = new_definition
 `angle(a,b,c) = vangle (a - b) (c - b)`;;

(* ------------------------------------------------------------------------- *)
(* Lemmas (more than we need for this result).                               *)
(* ------------------------------------------------------------------------- *)

let VANGLE = Miz3_inline.prove_block
 (`!x y:real^N. x dot y = norm(x) * norm(y) * cos(vangle x y)`,
  ("@binding:100/cosine.ml:28:4:VANGLE:0", {miz|proof
  let x y be real^N;
  x dot y =
  norm x *
  norm y *
  cos
  (if x = vec 0 \/ y = vec 0
   then pi / &2
   else acs ((x dot y) / (norm x * norm y))) [sufficient]
  proof
    cases;
    suppose x = vec 0 [case_hyp];
    qed by ASM_REWRITE_TAC [DOT_LZERO; NORM_0; REAL_MUL_LZERO], case_hyp;
    suppose ~(x = vec 0) [case_hyp2];
      x dot y =
      norm x *
      norm y *
      cos
      (if y = vec 0 then pi / &2 else acs ((x dot y) / (norm x * norm y))) [sufficient2]
      proof
        cases;
        suppose y = vec 0 [case_hyp3];
        qed by ASM_REWRITE_TAC [DOT_RZERO; NORM_0; REAL_MUL_LZERO; REAL_MUL_RZERO], case_hyp3;
        suppose ~(y = vec 0) [case_hyp4];
          -- &1 * norm x * norm y <= x dot y /\ x dot y <= &1 * norm x * norm y [sufficient7] by (MP_TAC
            (SPECL [`x:real^N`; `y:real^N`]
               NORM_CAUCHY_SCHWARZ_ABS) THEN REAL_ARITH_TAC), case_hyp2, case_hyp4;
          -- &1 <= (x dot y) / (norm x * norm y) /\
          (x dot y) / (norm x * norm y) <= &1 [sufficient6] by ASM_SIMP_TAC [REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ; NORM_POS_LT; REAL_LT_MUL], case_hyp2, case_hyp4, sufficient7;
          (x dot y) / (norm x * norm y) =
          cos (acs ((x dot y) / (norm x * norm y))) [sufficient5] by MATCH_MP_TAC (GSYM COS_ACS), sufficient6;
          x dot y = cos (acs ((x dot y) / (norm x * norm y))) * norm x * norm y [sufficient4] by ASM_SIMP_TAC [GSYM REAL_EQ_LDIV_EQ; REAL_LT_MUL; NORM_POS_LT], case_hyp2, case_hyp4, sufficient5;
          x dot y = norm x * norm y * cos (acs ((x dot y) / (norm x * norm y))) [sufficient3] by ONCE_REWRITE_TAC [AC REAL_MUL_AC `a * b * c:real = c * a * b`], sufficient4;
        qed by ASM_REWRITE_TAC [DOT_RZERO; NORM_0; REAL_MUL_LZERO; REAL_MUL_RZERO], case_hyp2, case_hyp4, sufficient3;
      end;
    qed by ASM_REWRITE_TAC [DOT_LZERO; NORM_0; REAL_MUL_LZERO], case_hyp2, sufficient2;
  end;
qed by REWRITE_TAC [vangle], sufficient;
|miz}));;

let VANGLE_RANGE = Miz3_inline.prove_block
 (`!x y:real^N. &0 <= vangle x y /\ vangle x y <= pi`,
  ("@binding:100/cosine.ml:42:4:VANGLE_RANGE:0", {miz|proof
  let x y be real^N;
  &0 <=
  (if x = vec 0 \/ y = vec 0
   then pi / &2
   else acs ((x dot y) / (norm x * norm y))) /\
  (if x = vec 0 \/ y = vec 0
   then pi / &2
   else acs ((x dot y) / (norm x * norm y))) <=
  pi [sufficient]
  proof
    cases;
    suppose x = vec 0 \/ y = vec 0 [case_hyp];
      &0 <= pi / &2 /\ pi / &2 <= pi [reduced] by (MP_TAC PI_POS THEN REAL_ARITH_TAC), case_hyp;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~(x = vec 0 \/ y = vec 0) [case_hyp2];
      now [sufficient2]
        assume ~(x = vec 0) /\ ~(y = vec 0) [hyp];
        thus &0 <= acs ((x dot y) / (norm x * norm y)) /\
        acs ((x dot y) / (norm x * norm y)) <= pi
        proof
          abs (x dot y) <= norm x * norm y [sufficient5] by REWRITE_TAC [NORM_CAUCHY_SCHWARZ_ABS];
          -- &1 * norm x * norm y <= x dot y /\ x dot y <= &1 * norm x * norm y [sufficient4] by MATCH_MP_TAC
            (REAL_ARITH `abs(x) <= a ==> -- &1 * a <= x /\ x <= &1 * a`), sufficient5;
          -- &1 <= (x dot y) / (norm x * norm y) /\
          (x dot y) / (norm x * norm y) <= &1 [sufficient3] by ASM_SIMP_TAC [REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ; REAL_LT_MUL; NORM_POS_LT], hyp, sufficient4;
        qed by MATCH_MP_TAC ACS_BOUNDS, sufficient3;
      end;
      &0 <= acs ((x dot y) / (norm x * norm y)) /\
      acs ((x dot y) / (norm x * norm y)) <= pi [reduced2] by RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM]), case_hyp2, sufficient2;
    qed by REWRITE_TAC, case_hyp2, reduced2;
  end;
qed by REWRITE_TAC [vangle], sufficient;
|miz}));;

let ORTHOGONAL_VANGLE = Miz3_inline.prove_block
 (`!x y:real^N. orthogonal x y <=> vangle x y = pi / &2`,
  ("@binding:100/cosine.ml:51:4:ORTHOGONAL_VANGLE:0", {miz|proof
  let x y be real^N;
  x dot y = &0 <=>
  (if x = vec 0 \/ y = vec 0
   then pi / &2
   else acs ((x dot y) / (norm x * norm y))) =
  pi / &2 [sufficient]
  proof
    cases;
    suppose x = vec 0 [case_hyp];
    qed by ASM_REWRITE_TAC [DOT_LZERO], case_hyp;
    suppose ~(x = vec 0) [case_hyp2];
      x dot y = &0 <=>
      (if y = vec 0 then pi / &2 else acs ((x dot y) / (norm x * norm y))) =
      pi / &2 [sufficient2]
      proof
        cases;
        suppose y = vec 0 [case_hyp3];
        qed by ASM_REWRITE_TAC [DOT_RZERO], case_hyp3;
        suppose ~(y = vec 0) [case_hyp4];
          x dot y = &0 ==> acs ((x dot y) / (norm x * norm y)) = pi / &2 [forward]
          proof
            x dot y = &0 ==> acs (&0) = pi * inv (&2) [sufficient4]
            proof
              assume x dot y = &0 [hyp];
              &0 <= pi / &2 /\ pi / &2 <= pi [sufficient6] by (MP_TAC PI_POS THEN REAL_ARITH_TAC), case_hyp2, case_hyp4, hyp;
              acs (cos (pi / &2)) = pi / &2 [sufficient5] by MATCH_MP_TAC ACS_COS, sufficient6;
            qed by REWRITE_TAC [GSYM real_div; GSYM COS_PI2], sufficient5;
          qed by SIMP_TAC [real_div; REAL_MUL_LZERO], case_hyp2, case_hyp4, sufficient4;
          acs ((x dot y) / (norm x * norm y)) = pi / &2 ==> x dot y = &0 [backward]
          proof
            -- &1 <= (x dot y) / (norm x * norm y) /\
            (x dot y) / (norm x * norm y) <= &1
            ==> acs ((x dot y) / (norm x * norm y)) = pi / &2
            ==> x dot y = &0 [sufficient11]
            proof
              assume -- &1 <= (x dot y) / (norm x * norm y) /\
              (x dot y) / (norm x * norm y) <= &1 [hyp2];
              (x dot y) / (norm x * norm y) = &0 ==> x dot y = &0 [sufficient13] by (REWRITE_TAC [real_div; REAL_ENTIRE; REAL_INV_EQ_0] THEN ASM_REWRITE_TAC [NORM_EQ_0]), case_hyp2, case_hyp4, hyp2;
              cos (acs ((x dot y) / (norm x * norm y))) = cos (pi / &2)
              ==> x dot y = &0 [sufficient12] by ASM_SIMP_TAC [COS_ACS; COS_PI2], case_hyp2, case_hyp4, hyp2, sufficient13;
            qed by DISCH_THEN ((o) MP_TAC (AP_TERM `cos`)), case_hyp2, case_hyp4, hyp2, sufficient12;
            -- &1 * norm x * norm y <= x dot y /\ x dot y <= &1 * norm x * norm y
            ==> acs ((x dot y) / (norm x * norm y)) = pi / &2
            ==> x dot y = &0 [sufficient10] by ASM_SIMP_TAC
              [GSYM REAL_LE_RDIV_EQ; GSYM REAL_LE_LDIV_EQ; REAL_LT_MUL; NORM_POS_LT], case_hyp2, case_hyp4, sufficient11;
            --(&1 * norm x * norm y) <= x dot y /\ x dot y <= &1 * norm x * norm y
            ==> acs ((x dot y) / (norm x * norm y)) = pi / &2
            ==> x dot y = &0 [sufficient9] by ONCE_REWRITE_TAC [GSYM REAL_MUL_LNEG], sufficient10;
            abs (x dot y) <= &1 * norm x * norm y
            ==> acs ((x dot y) / (norm x * norm y)) = pi / &2
            ==> x dot y = &0 [sufficient8] by REWRITE_TAC [GSYM REAL_BOUNDS_LE], sufficient9;
            abs (x dot y) <= norm x * norm y
            ==> acs ((x dot y) / (norm x * norm y)) = pi / &2
            ==> x dot y = &0 [sufficient7] by GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM REAL_MUL_LID], case_hyp2, case_hyp4, sufficient8;
          qed by MP_TAC
            (SPECL [`x:real^N`; `y:real^N`]
               NORM_CAUCHY_SCHWARZ_ABS), case_hyp2, case_hyp4, sufficient7;
          x dot y = &0 <=> acs ((x dot y) / (norm x * norm y)) = pi / &2 [sufficient3] by EQ_TAC, forward, backward;
        qed by ASM_REWRITE_TAC [DOT_RZERO], case_hyp2, case_hyp4, sufficient3;
      end;
    qed by ASM_REWRITE_TAC [DOT_LZERO], case_hyp2, sufficient2;
  end;
qed by REWRITE_TAC [orthogonal; vangle], sufficient;
|miz}));;

let VANGLE_EQ_PI = Miz3_inline.prove_block
 (`!x y:real^N. vangle x y = pi ==> norm(x) % y + norm(y) % x = vec 0`,
  ("@binding:100/cosine.ml:71:4:VANGLE_EQ_PI:0", {miz|proof
  let x y be real^N;
  assume vangle x y = pi [hyp];
  x dot y = norm x * norm y * -- &1 ==> norm x % y + norm y % x = vec 0 [sufficient2]
  proof
    assume x dot y = norm x * norm y * -- &1 [hyp2];
    (--(x dot y) = norm x * norm y <=> --(norm x % y) = norm y % x)
    ==> norm x % y + norm y % x = vec 0 [sufficient4] by (ASM_REWRITE_TAC [REAL_MUL_RNEG; REAL_NEG_NEG; REAL_MUL_RID] THEN VECTOR_ARITH_TAC), hyp, hyp2;
    (x dot --y = norm x * norm (--y) <=> norm x % --y = norm (--y) % x)
    ==> norm x % y + norm y % x = vec 0 [sufficient3] by REWRITE_TAC [NORM_NEG; DOT_RNEG; VECTOR_MUL_RNEG], sufficient4;
  qed by MP_TAC
    (ISPECL [`x:real^N`; `--y:real^N`]
       NORM_CAUCHY_SCHWARZ_EQ), hyp, hyp2, sufficient3;
  x dot y = norm x * norm y * cos (vangle x y)
  ==> norm x % y + norm y % x = vec 0 [sufficient] by ASM_REWRITE_TAC [COS_PI], hyp, sufficient2;
qed by MP_TAC (SPECL [`x:real^N`; `y:real^N`] VANGLE), hyp, sufficient;
|miz}));;

let ANGLE_EQ_PI = Miz3_inline.prove_block
 (`!A B C:real^N. angle(A,B,C) = pi ==> dist(A,C) = dist(A,B) + dist(B,C)`,
  ("@binding:100/cosine.ml:81:4:ANGLE_EQ_PI:0", {miz|proof
  let A B C be real^N;
  norm (B - A + C - B) = norm (B - A) + norm (C - B)
  ==> dist (A,C) = dist (A,B) + dist (B,C) [sufficient5] by REWRITE_TAC [VECTOR_ARITH `(B - A) + (C - B):real^N = C - A`; dist; NORM_SUB];
  norm (B - A) % (C - B) = norm (C - B) % (B - A)
  ==> dist (A,C) = dist (A,B) + dist (B,C) [sufficient4] by REWRITE_TAC [GSYM NORM_TRIANGLE_EQ], sufficient5;
  norm (A - B) % (C - B) = norm (C - B) % (B - A)
  ==> dist (A,C) = dist (A,B) + dist (B,C) [sufficient3] by GEN_REWRITE_TAC (funpow 3 LAND_CONV) [NORM_SUB], sufficient4;
  norm (A - B) % (C - B) + norm (C - B) % (A - B) = vec 0
  ==> dist (A,C) = dist (A,B) + dist (B,C) [sufficient2] by REWRITE_TAC
    [VECTOR_ARITH `a + x % (b - c) = vec 0 <=> a = x % (c - b)`], sufficient3;
  vangle (A - B) (C - B) = pi ==> dist (A,C) = dist (A,B) + dist (B,C) [sufficient] by DISCH_THEN ((o) MP_TAC (MATCH_MP VANGLE_EQ_PI)), sufficient2;
qed by REWRITE_TAC [angle], sufficient;
|miz}));;

let SIN_ANGLE_POS = Miz3_inline.prove
 (`!A B C. &0 <= sin(angle(A,B,C))`,
  ("@binding:100/cosine.ml:91:4:SIN_ANGLE_POS:0", {miz|!(A:real^?1728699) B C. (&0 <= sin (angle (A,B,C))) by SIMP_TAC [SIN_POS_PI_LE; angle; VANGLE_RANGE];
|miz}));;

let ANGLE = Miz3_inline.prove
 (`!A B C. (A - C) dot (B - C) = dist(A,C) * dist(B,C) * cos(angle(A,C,B))`,
  ("@binding:100/cosine.ml:95:4:ANGLE:0", {miz|!(A:real^?1728763) B C. ((A - C) dot (B - C) = dist (A,C) * dist (B,C) * cos (angle (A,C,B))) by REWRITE_TAC [angle; dist; GSYM VANGLE];
|miz}));;

let ANGLE_REFL = Miz3_inline.prove
 (`!A B. angle(A,A,B) = pi / &2 /\
         angle(B,A,A) = pi / &2`,
  ("@binding:100/cosine.ml:99:4:ANGLE_REFL:0", {miz|!(A:real^?1728785) B. (angle (A,A,B) = pi / &2 /\ angle (B,A,A) = pi / &2) by REWRITE_TAC [angle; vangle; VECTOR_SUB_REFL];
|miz}));;

let ANGLE_REFL_MID = Miz3_inline.prove
 (`!A B. ~(A = B) ==> angle(A,B,A) = &0`,
  ("@binding:100/cosine.ml:104:4:ANGLE_REFL_MID:0", {miz|!(A:real^?1728836) B. (~(A = B) ==> angle (A,B,A) = &0) by SIMP_TAC
  [angle;
  vangle;
  VECTOR_SUB_EQ;
  GSYM NORM_POW_2;
  GSYM REAL_POW_2;
  REAL_DIV_REFL;
  ACS_1;
  REAL_POW_EQ_0;
  ARITH;
  NORM_EQ_0];
|miz}));;

let ANGLE_SYM = Miz3_inline.prove
 (`!A B C. angle(A,B,C) = angle(C,B,A)`,
  ("@binding:100/cosine.ml:109:4:ANGLE_SYM:0", {miz|!(A:real^?1728864) B C. (angle (A,B,C) = angle (C,B,A)) by REWRITE_TAC [angle; vangle; VECTOR_SUB_EQ; DISJ_SYM; REAL_MUL_SYM; DOT_SYM];
|miz}));;

let ANGLE_RANGE = Miz3_inline.prove
 (`!A B C. &0 <= angle(A,B,C) /\ angle(A,B,C) <= pi`,
  ("@binding:100/cosine.ml:113:4:ANGLE_RANGE:0", {miz|!(A:real^?1728904) B C. (&0 <= angle (A,B,C) /\ angle (A,B,C) <= pi) by REWRITE_TAC [angle; VANGLE_RANGE];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The law of cosines.                                                       *)
(* ------------------------------------------------------------------------- *)

let LAW_OF_COSINES = Miz3_inline.prove_block
 (`!A B C:real^N.
     dist(B,C) pow 2 = dist(A,B) pow 2 + dist(A,C) pow 2 -
                         &2 * dist(A,B) * dist(A,C) * cos(angle(B,A,C))`,
  ("@binding:100/cosine.ml:121:4:LAW_OF_COSINES:0", {miz|proof
  let A B C be real^N;
qed by (REWRITE_TAC
  [angle; ONCE_REWRITE_RULE [NORM_SUB] dist; GSYM VANGLE; NORM_POW_2] THEN VECTOR_ARITH_TAC);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The law of sines.                                                         *)
(* ------------------------------------------------------------------------- *)

let LAW_OF_SINES = Miz3_inline.prove
 (`!A B C:real^N.
      sin(angle(A,B,C)) * dist(B,C) = sin(angle(B,A,C)) * dist(A,C)`,
  ("@binding:100/cosine.ml:134:4:LAW_OF_SINES:0", {miz|!(A:real^N) (B:real^N) (C:real^N).
    (real_mul:real->real->real)
    ((sin:real->real)
    ((angle:real^N#real^N#real^N->real)
    ((A:real^N),(B:real^N),(C:real^N))))
    ((distance:real^N#real^N->real) ((B:real^N),(C:real^N))) =
    (real_mul:real->real->real)
    ((sin:real->real)
    ((angle:real^N#real^N#real^N->real)
    ((B:real^N),(A:real^N),(C:real^N))))
    ((distance:real^N#real^N->real) ((A:real^N),(C:real^N))) [1]
proof
  !(B:real^N) (A:real^N) (C:real^N).
      (real_mul:real->real->real)
      ((sin:real->real)
      ((angle:real^N#real^N#real^N->real)
      ((A:real^N),(B:real^N),(C:real^N))))
      ((distance:real^N#real^N->real) ((B:real^N),(C:real^N))) =
      (real_mul:real->real->real)
      ((sin:real->real)
      ((angle:real^N#real^N#real^N->real)
      ((B:real^N),(A:real^N),(C:real^N))))
      ((distance:real^N#real^N->real) ((A:real^N),(C:real^N))) [2]
  proof
    let B A C be real^N;
    (A:real^N) = (B:real^N)
    ==> (real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1)
    ((real_pow:real->num->real)
    ((cos:real->real)
    ((angle:real^N#real^N#real^N->real) ((A:real^N),(B:real^N),(C:real^N))))
    2))
    ((real_pow:real->num->real)
    ((distance:real^N#real^N->real) ((B:real^N),(C:real^N)))
    2) =
    (real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1)
    ((real_pow:real->num->real)
    ((cos:real->real)
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(A:real^N),(C:real^N))))
    2))
    ((real_pow:real->num->real)
    ((distance:real^N#real^N->real) ((A:real^N),(C:real^N)))
    2) [3]
    proof
      assume (A:real^N) = (B:real^N) [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ANGLE_REFL; COS_PI2]),4;
    ~((A:real^N) = (B:real^N))
    ==> (real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1)
    ((real_pow:real->num->real)
    ((cos:real->real)
    ((angle:real^N#real^N#real^N->real) ((A:real^N),(B:real^N),(C:real^N))))
    2))
    ((real_pow:real->num->real)
    ((distance:real^N#real^N->real) ((B:real^N),(C:real^N)))
    2) =
    (real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1)
    ((real_pow:real->num->real)
    ((cos:real->real)
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(A:real^N),(C:real^N))))
    2))
    ((real_pow:real->num->real)
    ((distance:real^N#real^N->real) ((A:real^N),(C:real^N)))
    2) [5]
    proof
      assume ~((A:real^N) = (B:real^N)) [6];
      ~((vector_sub:real^N->real^N->real^N) (A:real^N) (B:real^N) =
        (vec:num->real^N) 0)
      ==> (real_mul:real->real->real)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_pow:real->num->real)
           ((cos:real->real)
           ((angle:real^N#real^N#real^N->real)
           ((A:real^N),(B:real^N),(C:real^N))))
          2))
          ((real_pow:real->num->real)
           ((distance:real^N#real^N->real) ((B:real^N),(C:real^N)))
          2) =
          (real_mul:real->real->real)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_pow:real->num->real)
           ((cos:real->real)
           ((angle:real^N#real^N#real^N->real)
           ((B:real^N),(A:real^N),(C:real^N))))
          2))
          ((real_pow:real->num->real)
           ((distance:real^N#real^N->real) ((A:real^N),(C:real^N)))
          2) [7]
      proof
        assume ~((vector_sub:real^N->real^N->real^N) (A:real^N)
                 (B:real^N) =
                 (vec:num->real^N) 0) [8];
        ~((vector_norm:real^N->real)
          ((vector_sub:real^N->real^N->real^N) (A:real^N) (B:real^N)) =
          (real_of_num:num->real)0)
        ==> (real_mul:real->real->real)
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_pow:real->num->real)
             ((cos:real->real)
             ((angle:real^N#real^N#real^N->real)
             ((A:real^N),(B:real^N),(C:real^N))))
            2))
            ((real_pow:real->num->real)
             ((distance:real^N#real^N->real) ((B:real^N),(C:real^N)))
            2) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_pow:real->num->real)
             ((cos:real->real)
             ((angle:real^N#real^N#real^N->real)
             ((B:real^N),(A:real^N),(C:real^N))))
            2))
            ((real_pow:real->num->real)
             ((distance:real^N#real^N->real) ((A:real^N),(C:real^N)))
            2) [9]
        proof
          assume ~((vector_norm:real^N->real)
                   ((vector_sub:real^N->real^N->real^N) (A:real^N)
                   (B:real^N)) =
                   (real_of_num:num->real)0) [10];
          (real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real)
            ((real_sub:real->real->real) ((A:real^N) dot (A:real^N))
            ((A:real^N) dot (B:real^N)))
           ((real_sub:real->real->real) ((A:real^N) dot (B:real^N))
           ((B:real^N) dot (B:real^N))))
          ((real_sub:real->real->real)
           ((real_sub:real->real->real) ((C:real^N) dot (C:real^N))
           ((B:real^N) dot (C:real^N)))
          ((real_sub:real->real->real) ((B:real^N) dot (C:real^N))
          ((B:real^N) dot (B:real^N)))))
          ((real_pow:real->num->real)
           ((real_sub:real->real->real)
            ((real_sub:real->real->real) ((A:real^N) dot (C:real^N))
            ((A:real^N) dot (B:real^N)))
           ((real_sub:real->real->real) ((B:real^N) dot (C:real^N))
           ((B:real^N) dot (B:real^N))))
          2) =
          (real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real)
            ((real_sub:real->real->real) ((B:real^N) dot (B:real^N))
            ((A:real^N) dot (B:real^N)))
           ((real_sub:real->real->real) ((A:real^N) dot (B:real^N))
           ((A:real^N) dot (A:real^N))))
          ((real_sub:real->real->real)
           ((real_sub:real->real->real) ((C:real^N) dot (C:real^N))
           ((A:real^N) dot (C:real^N)))
          ((real_sub:real->real->real) ((A:real^N) dot (C:real^N))
          ((A:real^N) dot (A:real^N)))))
          ((real_pow:real->num->real)
           ((real_sub:real->real->real)
            ((real_sub:real->real->real) ((B:real^N) dot (C:real^N))
            ((A:real^N) dot (B:real^N)))
           ((real_sub:real->real->real) ((A:real^N) dot (C:real^N))
           ((A:real^N) dot (A:real^N))))
          2) [11] from CONV_TAC REAL_RING;
          (real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((vector_sub:real^N->real^N->real^N) (A:real^N) (B:real^N) dot
            (vector_sub:real^N->real^N->real^N) (A:real^N) (B:real^N))
          ((vector_sub:real^N->real^N->real^N) (C:real^N) (B:real^N) dot
           (vector_sub:real^N->real^N->real^N) (C:real^N) (B:real^N)))
          ((real_pow:real->num->real)
           ((vector_sub:real^N->real^N->real^N) (A:real^N) (B:real^N) dot
            (vector_sub:real^N->real^N->real^N) (C:real^N) (B:real^N))
          2) =
          (real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((vector_sub:real^N->real^N->real^N) (B:real^N) (A:real^N) dot
            (vector_sub:real^N->real^N->real^N) (B:real^N) (A:real^N))
          ((vector_sub:real^N->real^N->real^N) (C:real^N) (A:real^N) dot
           (vector_sub:real^N->real^N->real^N) (C:real^N) (A:real^N)))
          ((real_pow:real->num->real)
           ((vector_sub:real^N->real^N->real^N) (B:real^N) (A:real^N) dot
            (vector_sub:real^N->real^N->real^N) (C:real^N) (A:real^N))
          2) [12]
            by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DOT_LSUB; DOT_RSUB; DOT_SYM]),11;
          (real_sub:real->real->real)
          ((real_pow:real->num->real)
           ((real_mul:real->real->real)
            ((distance:real^N#real^N->real) ((A:real^N),(B:real^N)))
           ((distance:real^N#real^N->real) ((C:real^N),(B:real^N))))
          2)
          ((real_pow:real->num->real)
           ((vector_sub:real^N->real^N->real^N) (A:real^N) (B:real^N) dot
            (vector_sub:real^N->real^N->real^N) (C:real^N) (B:real^N))
          2) =
          (real_sub:real->real->real)
          ((real_pow:real->num->real)
           ((real_mul:real->real->real)
            ((distance:real^N#real^N->real) ((B:real^N),(A:real^N)))
           ((distance:real^N#real^N->real) ((C:real^N),(A:real^N))))
          2)
          ((real_pow:real->num->real)
           ((vector_sub:real^N->real^N->real^N) (B:real^N) (A:real^N) dot
            (vector_sub:real^N->real^N->real^N) (C:real^N) (A:real^N))
          2) [13]
            by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_POW_MUL; dist; NORM_POW_2]),12;
          (real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((distance:real^N#real^N->real) ((A:real^N),(B:real^N)))
           2)
          ((real_pow:real->num->real)
           ((distance:real^N#real^N->real) ((C:real^N),(B:real^N)))
          2))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((distance:real^N#real^N->real) ((A:real^N),(B:real^N)))
           2)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((distance:real^N#real^N->real) ((C:real^N),(B:real^N)))
           2)
          ((real_pow:real->num->real)
           ((cos:real->real)
           ((angle:real^N#real^N#real^N->real)
           ((A:real^N),(B:real^N),(C:real^N))))
          2))) =
          (real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((distance:real^N#real^N->real) ((B:real^N),(A:real^N)))
           2)
          ((real_pow:real->num->real)
           ((distance:real^N#real^N->real) ((C:real^N),(A:real^N)))
          2))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((distance:real^N#real^N->real) ((B:real^N),(A:real^N)))
           2)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((distance:real^N#real^N->real) ((C:real^N),(A:real^N)))
           2)
          ((real_pow:real->num->real)
           ((cos:real->real)
           ((angle:real^N#real^N#real^N->real)
           ((B:real^N),(A:real^N),(C:real^N))))
          2))) [14]
            by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_POW_MUL; GSYM ANGLE]),13;
          (real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((distance:real^N#real^N->real) ((A:real^N),(B:real^N)))
          2)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real)
            ((cos:real->real)
            ((angle:real^N#real^N#real^N->real)
            ((A:real^N),(B:real^N),(C:real^N))))
           2))
          ((real_pow:real->num->real)
           ((distance:real^N#real^N->real) ((C:real^N),(B:real^N)))
          2)) =
          (real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((distance:real^N#real^N->real) ((B:real^N),(A:real^N)))
          2)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real)
            ((cos:real->real)
            ((angle:real^N#real^N#real^N->real)
            ((B:real^N),(A:real^N),(C:real^N))))
           2))
          ((real_pow:real->num->real)
           ((distance:real^N#real^N->real) ((C:real^N),(A:real^N)))
          2)) [15]
            by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_RING
     (parse_term
        "a * (&1 - x) * b = c * (&1 - y) * d <=>\n    a * b - a * b * x = c * d - c * d * y")]),14;
          (real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((distance:real^N#real^N->real) ((A:real^N),(B:real^N)))
          2)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real)
            ((cos:real->real)
            ((angle:real^N#real^N#real^N->real)
            ((A:real^N),(B:real^N),(C:real^N))))
           2))
          ((real_pow:real->num->real)
           ((distance:real^N#real^N->real) ((C:real^N),(B:real^N)))
          2)) =
          (real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((distance:real^N#real^N->real) ((A:real^N),(B:real^N)))
          2)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real)
            ((cos:real->real)
            ((angle:real^N#real^N#real^N->real)
            ((B:real^N),(A:real^N),(C:real^N))))
           2))
          ((real_pow:real->num->real)
           ((distance:real^N#real^N->real) ((C:real^N),(A:real^N)))
          2)) [16]
            by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) ((o) RAND_CONV LAND_CONV) ONCE_DEPTH_CONV) [DIST_SYM]),15;
          (real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((vector_norm:real^N->real)
           ((vector_sub:real^N->real^N->real^N) (A:real^N) (B:real^N)))
          2)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real)
            ((cos:real->real)
            ((angle:real^N#real^N#real^N->real)
            ((A:real^N),(B:real^N),(C:real^N))))
           2))
          ((real_pow:real->num->real)
           ((distance:real^N#real^N->real) ((C:real^N),(B:real^N)))
          2)) =
          (real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((vector_norm:real^N->real)
           ((vector_sub:real^N->real^N->real^N) (A:real^N) (B:real^N)))
          2)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real)
            ((cos:real->real)
            ((angle:real^N#real^N#real^N->real)
            ((B:real^N),(A:real^N),(C:real^N))))
           2))
          ((real_pow:real->num->real)
           ((distance:real^N#real^N->real) ((C:real^N),(A:real^N)))
          2)) [17]
            by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM dist]),16;
          (real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((vector_norm:real^N->real)
           ((vector_sub:real^N->real^N->real^N) (A:real^N) (B:real^N)))
          2)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real)
            ((cos:real->real)
            ((angle:real^N#real^N#real^N->real)
            ((A:real^N),(B:real^N),(C:real^N))))
           2))
          ((real_pow:real->num->real)
           ((distance:real^N#real^N->real) ((B:real^N),(C:real^N)))
          2)) =
          (real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((vector_norm:real^N->real)
           ((vector_sub:real^N->real^N->real^N) (A:real^N) (B:real^N)))
          2)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real)
            ((cos:real->real)
            ((angle:real^N#real^N#real^N->real)
            ((B:real^N),(A:real^N),(C:real^N))))
           2))
          ((real_pow:real->num->real)
           ((distance:real^N#real^N->real) ((A:real^N),(C:real^N)))
          2)) [18]
            by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [DIST_SYM]),17;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (REAL_RING
           (parse_term "~(a = &0) ==> a pow 2 * x = a pow 2 * y ==> x = y"))))),10,18;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [GSYM NORM_EQ_0])),8,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (ONCE_REWRITE_RULE [GSYM VECTOR_SUB_EQ])),6,7;
    (real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1)
    ((real_pow:real->num->real)
    ((cos:real->real)
    ((angle:real^N#real^N#real^N->real) ((A:real^N),(B:real^N),(C:real^N))))
    2))
    ((real_pow:real->num->real)
    ((distance:real^N#real^N->real) ((B:real^N),(C:real^N)))
    2) =
    (real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1)
    ((real_pow:real->num->real)
    ((cos:real->real)
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(A:real^N),(C:real^N))))
    2))
    ((real_pow:real->num->real)
    ((distance:real^N#real^N->real) ((A:real^N),(C:real^N)))
    2) [19]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "A:real^N = B")),3,5;
    (real_pow:real->num->real)
    ((real_mul:real->real->real)
    ((sin:real->real)
    ((angle:real^N#real^N#real^N->real) ((A:real^N),(B:real^N),(C:real^N))))
    ((distance:real^N#real^N->real) ((B:real^N),(C:real^N))))
    2 =
    (real_pow:real->num->real)
    ((real_mul:real->real->real)
    ((sin:real->real)
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(A:real^N),(C:real^N))))
    ((distance:real^N#real^N->real) ((A:real^N),(C:real^N))))
    2 [20] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_POW_MUL;
  MATCH_MP (REAL_ARITH (parse_term "x + y = &1 ==> x = &1 - y"))
    (SPEC_ALL SIN_CIRCLE)]),19;
    ~(2 = 0) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
    ((sin:real->real)
    ((angle:real^N#real^N#real^N->real) ((A:real^N),(B:real^N),(C:real^N))))
    ((distance:real^N#real^N->real) ((B:real^N),(C:real^N)))) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
    ((sin:real->real)
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(A:real^N),(C:real^N))))
    ((distance:real^N#real^N->real) ((A:real^N),(C:real^N)))) /\
    (real_pow:real->num->real)
    ((real_mul:real->real->real)
    ((sin:real->real)
    ((angle:real^N#real^N#real^N->real) ((A:real^N),(B:real^N),(C:real^N))))
    ((distance:real^N#real^N->real) ((B:real^N),(C:real^N))))
    2 =
    (real_pow:real->num->real)
    ((real_mul:real->real->real)
    ((sin:real->real)
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(A:real^N),(C:real^N))))
    ((distance:real^N#real^N->real) ((A:real^N),(C:real^N))))
    2 [21]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [SIN_ANGLE_POS; DIST_POS_LE; REAL_LE_MUL; ARITH]),20;
    ?(n:num).
    ~((n:num) = 0) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
    ((sin:real->real)
    ((angle:real^N#real^N#real^N->real) ((A:real^N),(B:real^N),(C:real^N))))
    ((distance:real^N#real^N->real) ((B:real^N),(C:real^N)))) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
    ((sin:real->real)
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(A:real^N),(C:real^N))))
    ((distance:real^N#real^N->real) ((A:real^N),(C:real^N)))) /\
    (real_pow:real->num->real)
    ((real_mul:real->real->real)
    ((sin:real->real)
    ((angle:real^N#real^N#real^N->real) ((A:real^N),(B:real^N),(C:real^N))))
    ((distance:real^N#real^N->real) ((B:real^N),(C:real^N))))
    (n:num) =
    (real_pow:real->num->real)
    ((real_mul:real->real->real)
    ((sin:real->real)
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(A:real^N),(C:real^N))))
    ((distance:real^N#real^N->real) ((A:real^N),(C:real^N))))
    (n:num) [22]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "2")),21;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_POW_EQ),22;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the sum of the angles of a triangle.                                *)
(* ------------------------------------------------------------------------- *)

let TRIANGLE_ANGLE_SUM_LEMMA = Miz3_inline.prove_block
 (`!A B C:real^N. ~(A = B) /\ ~(A = C) /\ ~(B = C)
                  ==> cos(angle(B,A,C) + angle(A,B,C) + angle(B,C,A)) = -- &1`,
  ("@binding:100/cosine.ml:159:4:TRIANGLE_ANGLE_SUM_LEMMA:0", {miz|proof
  let A B C be real^N;
  sin (angle (B,C,A)) pow 2 + cos (angle (B,C,A)) pow 2 = &1
  ==> sin (angle (A,B,C)) pow 2 + cos (angle (A,B,C)) pow 2 = &1
  ==> sin (angle (B,A,C)) pow 2 + cos (angle (B,A,C)) pow 2 = &1
  ==> sin (angle (B,C,A)) * norm (A - C) =
      sin (angle (C,B,A)) * norm (A - B)
  ==> sin (angle (B,A,C)) * norm (A - C) =
      sin (angle (A,B,C)) * norm (B - C)
  ==> sin (angle (A,B,C)) * norm (B - C) =
      sin (angle (B,A,C)) * norm (A - C)
  ==> norm (A - B) pow 2 =
      norm (B - C) pow 2 +
      norm (A - C) pow 2 -
      &2 * norm (B - C) * norm (A - C) * cos (angle (B,C,A))
  ==> norm (A - C) pow 2 =
      norm (A - B) pow 2 +
      norm (B - C) pow 2 -
      &2 * norm (A - B) * norm (B - C) * cos (angle (A,B,C))
  ==> norm (B - C) pow 2 =
      norm (A - B) pow 2 +
      norm (A - C) pow 2 -
      &2 * norm (A - B) * norm (A - C) * cos (angle (B,A,C))
  ==> ~(norm (A - B) = &0) /\
      ~(norm (A - C) = &0) /\
      ~(norm (B - C) = &0)
  ==> cos (angle (B,A,C)) *
      (cos (angle (A,B,C)) * cos (angle (B,C,A)) -
       sin (angle (A,B,C)) * sin (angle (B,C,A))) -
      sin (angle (B,A,C)) *
      (sin (angle (A,B,C)) * cos (angle (B,C,A)) +
       cos (angle (A,B,C)) * sin (angle (B,C,A))) =
      -- &1 [sufficient10] by (REWRITE_TAC [COS_ADD; SIN_ADD; ANGLE_SYM] THEN CONV_TAC REAL_RING);
  sin (angle (B,C,A)) * norm (A - C) = sin (angle (C,B,A)) * norm (A - B)
  ==> sin (angle (B,A,C)) * norm (A - C) =
      sin (angle (A,B,C)) * norm (B - C)
  ==> sin (angle (A,B,C)) * norm (B - C) =
      sin (angle (B,A,C)) * norm (A - C)
  ==> norm (A - B) pow 2 =
      norm (B - C) pow 2 +
      norm (A - C) pow 2 -
      &2 * norm (B - C) * norm (A - C) * cos (angle (B,C,A))
  ==> norm (A - C) pow 2 =
      norm (A - B) pow 2 +
      norm (B - C) pow 2 -
      &2 * norm (A - B) * norm (B - C) * cos (angle (A,B,C))
  ==> norm (B - C) pow 2 =
      norm (A - B) pow 2 +
      norm (A - C) pow 2 -
      &2 * norm (A - B) * norm (A - C) * cos (angle (B,A,C))
  ==> ~(norm (A - B) = &0) /\
      ~(norm (A - C) = &0) /\
      ~(norm (B - C) = &0)
  ==> cos (angle (B,A,C)) *
      (cos (angle (A,B,C)) * cos (angle (B,C,A)) -
       sin (angle (A,B,C)) * sin (angle (B,C,A))) -
      sin (angle (B,A,C)) *
      (sin (angle (A,B,C)) * cos (angle (B,C,A)) +
       cos (angle (A,B,C)) * sin (angle (B,C,A))) =
      -- &1 [sufficient9] by MAP_EVERY (fun t -> MP_TAC (SPEC t SIN_CIRCLE))
    [`angle(B:real^N,A,C)`;
    `angle(A:real^N,B,C)`;
    `angle(B:real^N,C,A)`], sufficient10;
  sin (angle (B,C,A)) * dist (C,A) = sin (angle (C,B,A)) * dist (B,A)
  ==> sin (angle (B,A,C)) * dist (A,C) = sin (angle (A,B,C)) * dist (B,C)
  ==> sin (angle (A,B,C)) * dist (B,C) = sin (angle (B,A,C)) * dist (A,C)
  ==> dist (B,A) pow 2 =
      dist (C,B) pow 2 +
      dist (C,A) pow 2 -
      &2 * dist (C,B) * dist (C,A) * cos (angle (B,C,A))
  ==> dist (A,C) pow 2 =
      dist (B,A) pow 2 +
      dist (B,C) pow 2 -
      &2 * dist (B,A) * dist (B,C) * cos (angle (A,B,C))
  ==> dist (B,C) pow 2 =
      dist (A,B) pow 2 +
      dist (A,C) pow 2 -
      &2 * dist (A,B) * dist (A,C) * cos (angle (B,A,C))
  ==> ~(norm (A - B) = &0) /\
      ~(norm (A - C) = &0) /\
      ~(norm (B - C) = &0)
  ==> cos (angle (B,A,C) + angle (A,B,C) + angle (B,C,A)) = -- &1 [sufficient8] by REWRITE_TAC [COS_ADD; SIN_ADD; dist; NORM_SUB], sufficient9;
  sin (angle (B,A,C)) * dist (A,C) = sin (angle (A,B,C)) * dist (B,C)
  ==> sin (angle (A,B,C)) * dist (B,C) = sin (angle (B,A,C)) * dist (A,C)
  ==> dist (B,A) pow 2 =
      dist (C,B) pow 2 +
      dist (C,A) pow 2 -
      &2 * dist (C,B) * dist (C,A) * cos (angle (B,C,A))
  ==> dist (A,C) pow 2 =
      dist (B,A) pow 2 +
      dist (B,C) pow 2 -
      &2 * dist (B,A) * dist (B,C) * cos (angle (A,B,C))
  ==> dist (B,C) pow 2 =
      dist (A,B) pow 2 +
      dist (A,C) pow 2 -
      &2 * dist (A,B) * dist (A,C) * cos (angle (B,A,C))
  ==> ~(norm (A - B) = &0) /\
      ~(norm (A - C) = &0) /\
      ~(norm (B - C) = &0)
  ==> cos (angle (B,A,C) + angle (A,B,C) + angle (B,C,A)) = -- &1 [sufficient7] by MP_TAC
    (ISPECL
       [`B:real^N`; `C:real^N`; `A:real^N`]
       LAW_OF_SINES), sufficient8;
  sin (angle (A,B,C)) * dist (B,C) = sin (angle (B,A,C)) * dist (A,C)
  ==> dist (B,A) pow 2 =
      dist (C,B) pow 2 +
      dist (C,A) pow 2 -
      &2 * dist (C,B) * dist (C,A) * cos (angle (B,C,A))
  ==> dist (A,C) pow 2 =
      dist (B,A) pow 2 +
      dist (B,C) pow 2 -
      &2 * dist (B,A) * dist (B,C) * cos (angle (A,B,C))
  ==> dist (B,C) pow 2 =
      dist (A,B) pow 2 +
      dist (A,C) pow 2 -
      &2 * dist (A,B) * dist (A,C) * cos (angle (B,A,C))
  ==> ~(norm (A - B) = &0) /\
      ~(norm (A - C) = &0) /\
      ~(norm (B - C) = &0)
  ==> cos (angle (B,A,C) + angle (A,B,C) + angle (B,C,A)) = -- &1 [sufficient6] by MP_TAC
    (ISPECL
       [`B:real^N`; `A:real^N`; `C:real^N`]
       LAW_OF_SINES), sufficient7;
  dist (B,A) pow 2 =
  dist (C,B) pow 2 +
  dist (C,A) pow 2 - &2 * dist (C,B) * dist (C,A) * cos (angle (B,C,A))
  ==> dist (A,C) pow 2 =
      dist (B,A) pow 2 +
      dist (B,C) pow 2 -
      &2 * dist (B,A) * dist (B,C) * cos (angle (A,B,C))
  ==> dist (B,C) pow 2 =
      dist (A,B) pow 2 +
      dist (A,C) pow 2 -
      &2 * dist (A,B) * dist (A,C) * cos (angle (B,A,C))
  ==> ~(norm (A - B) = &0) /\
      ~(norm (A - C) = &0) /\
      ~(norm (B - C) = &0)
  ==> cos (angle (B,A,C) + angle (A,B,C) + angle (B,C,A)) = -- &1 [sufficient5] by MP_TAC
    (ISPECL
       [`A:real^N`; `B:real^N`; `C:real^N`]
       LAW_OF_SINES), sufficient6;
  dist (A,C) pow 2 =
  dist (B,A) pow 2 +
  dist (B,C) pow 2 - &2 * dist (B,A) * dist (B,C) * cos (angle (A,B,C))
  ==> dist (B,C) pow 2 =
      dist (A,B) pow 2 +
      dist (A,C) pow 2 -
      &2 * dist (A,B) * dist (A,C) * cos (angle (B,A,C))
  ==> ~(norm (A - B) = &0) /\
      ~(norm (A - C) = &0) /\
      ~(norm (B - C) = &0)
  ==> cos (angle (B,A,C) + angle (A,B,C) + angle (B,C,A)) = -- &1 [sufficient4] by MP_TAC
    (ISPECL
       [`C:real^N`; `B:real^N`; `A:real^N`]
       LAW_OF_COSINES), sufficient5;
  dist (B,C) pow 2 =
  dist (A,B) pow 2 +
  dist (A,C) pow 2 - &2 * dist (A,B) * dist (A,C) * cos (angle (B,A,C))
  ==> ~(norm (A - B) = &0) /\
      ~(norm (A - C) = &0) /\
      ~(norm (B - C) = &0)
  ==> cos (angle (B,A,C) + angle (A,B,C) + angle (B,C,A)) = -- &1 [sufficient3] by MP_TAC
    (ISPECL
       [`B:real^N`; `A:real^N`; `C:real^N`]
       LAW_OF_COSINES), sufficient4;
  ~(norm (A - B) = &0) /\ ~(norm (A - C) = &0) /\ ~(norm (B - C) = &0)
  ==> cos (angle (B,A,C) + angle (A,B,C) + angle (B,C,A)) = -- &1 [sufficient2] by MP_TAC
    (ISPECL
       [`A:real^N`; `B:real^N`; `C:real^N`]
       LAW_OF_COSINES), sufficient3;
  ~(A - B = vec 0) /\ ~(A - C = vec 0) /\ ~(B - C = vec 0)
  ==> cos (angle (B,A,C) + angle (A,B,C) + angle (B,C,A)) = -- &1 [sufficient] by REWRITE_TAC [GSYM NORM_EQ_0], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM VECTOR_SUB_EQ], sufficient;
|miz}));;

let COS_MINUS1_LEMMA = Miz3_inline.prove
 (`!x. cos(x) = -- &1 /\ &0 <= x /\ x < &3 * pi ==> x = pi`,
  ("@binding:100/cosine.ml:175:4:COS_MINUS1_LEMMA:0", {miz|!(x:real).
    (cos:real->real) (x:real) =
    (real_neg:real->real) ((real_of_num:num->real)1) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) (x:real)
    ((real_mul:real->real->real) ((real_of_num:num->real)3) (pi:real))
    ==> (x:real) = (pi:real) [1]
proof
  !(x:real).
      (real_lt:real->real->bool) (x:real)
      ((real_mul:real->real->real) ((real_of_num:num->real)3)
      (pi:real))
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
      ==> (cos:real->real) (x:real) =
          (real_neg:real->real) ((real_of_num:num->real)1)
      ==> (x:real) = (pi:real) [2]
  proof
    let x be real;
    assume (real_lt:real->real->bool) (x:real)
           ((real_mul:real->real->real) ((real_of_num:num->real)3)
           (pi:real)) [3];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [4];
    assume (cos:real->real) (x:real) =
           (real_neg:real->real) ((real_of_num:num->real)1) [5];
    (real_add:real->real->real)
    ((real_pow:real->num->real) ((sin:real->real) (x:real)) 2)
    ((real_pow:real->num->real)
    ((real_neg:real->real) ((real_of_num:num->real)1))
    2) =
    (real_of_num:num->real)1
    ==> (sin:real->real) (x:real) = (real_of_num:num->real)0 [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC REAL_RING),5,4,3;
    (real_add:real->real->real)
    ((real_pow:real->num->real) ((sin:real->real) (x:real)) 2)
    ((real_pow:real->num->real) ((cos:real->real) (x:real)) 2) =
    (real_of_num:num->real)1
    ==> (sin:real->real) (x:real) = (real_of_num:num->real)0 [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,6;
    (sin:real->real) (x:real) = (real_of_num:num->real)0 [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPEC (parse_term "x:real") SIN_CIRCLE)),5,4,3,7;
    ?(n:real).
    (integer:real->bool) (n:real) /\
    (x:real) = (real_mul:real->real->real) (n:real) (pi:real) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM SIN_EQ_0]),5,4,3,8;
    !(nn:real).
    (integer:real->bool) (nn:real)
    ==> (real_lt:real->real->bool)
    ((real_mul:real->real->real) (nn:real) (pi:real))
    ((real_mul:real->real->real) ((real_of_num:num->real)3) (pi:real))
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (nn:real) (pi:real))
    ==> (cos:real->real) ((real_mul:real->real->real) (nn:real) (pi:real)) =
    (real_neg:real->real) ((real_of_num:num->real)1)
    ==> (real_mul:real->real->real) (nn:real) (pi:real) = (pi:real) [10]
    proof
      let nn be real;
      assume (integer:real->bool) (nn:real) [11];
      assume (real_lt:real->real->bool)
             ((real_mul:real->real->real) (nn:real) (pi:real))
             ((real_mul:real->real->real) ((real_of_num:num->real)3)
             (pi:real)) [12];
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((real_mul:real->real->real) (nn:real) (pi:real)) [13];
      assume (cos:real->real)
             ((real_mul:real->real->real) (nn:real) (pi:real)) =
             (real_neg:real->real) ((real_of_num:num->real)1) [14];
      (nn:real) = (real_of_num:num->real)0 \/
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (nn:real)
      ==> (?(n:num). (nn:real) = (real_of_num:num->real)(n:num)) [15]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [INTEGER_POS; REAL_LT_LE]),14,12,11;
      (nn:real) = (real_of_num:num->real)0 \/
      (pi:real) = (real_of_num:num->real)0 \/
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (nn:real) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (pi:real) \/
      (real_lt:real->real->bool) (nn:real) ((real_of_num:num->real)0) /\
      (real_lt:real->real->bool) (pi:real) ((real_of_num:num->real)0)
      ==> (?(n:num). (nn:real) = (real_of_num:num->real)(n:num)) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC
  [PI_POS; REAL_ARITH (parse_term "&0 < p ==> ~(p < &0) /\\ ~(p = &0)")]),14,12,11,15;
      ?(n:num). (nn:real) = (real_of_num:num->real)(n:num) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [REAL_MUL_POS_LE]))),14,13,12,11,16;
      !(n:num).
          (integer:real->bool) ((real_of_num:num->real)(n:num))
          ==> (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_of_num:num->real)(n:num))
              (pi:real))
              ((real_mul:real->real->real) ((real_of_num:num->real)3)
              (pi:real))
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((real_of_num:num->real)(n:num))
              (pi:real))
          ==> (cos:real->real)
              ((real_mul:real->real->real)
               ((real_of_num:num->real)(n:num))
              (pi:real)) =
              (real_neg:real->real) ((real_of_num:num->real)1)
          ==> (real_mul:real->real->real)
              ((real_of_num:num->real)(n:num))
              (pi:real) =
              (pi:real) [18]
      proof
        let n be num;
        assume (integer:real->bool) ((real_of_num:num->real)(n:num)) [19];
        assume (real_lt:real->real->bool)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               (pi:real))
               ((real_mul:real->real->real) ((real_of_num:num->real)3)
               (pi:real)) [20];
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               (pi:real)) [21];
        assume (cos:real->real)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               (pi:real)) =
               (real_neg:real->real) ((real_of_num:num->real)1) [22];
        (integer:real->bool) ((real_of_num:num->real)(n:num))
        ==> (n:num) < 3
        ==> (n:num) < 3 /\ ~((n:num) = 0) /\ ~((n:num) = 2) [23]
        proof
          assume (integer:real->bool) ((real_of_num:num->real)(n:num)) [24];
          assume (n:num) < 3 [25];
          (integer:real->bool) ((real_of_num:num->real)0)
          ==> 0 < 3
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real) ((real_of_num:num->real)0)
              (pi:real))
          ==> (cos:real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)0)
              (pi:real)) =
              (real_neg:real->real) ((real_of_num:num->real)1)
          ==> (F:bool) [26]
          proof
            assume (integer:real->bool) ((real_of_num:num->real)0) [27];
            assume 0 < 3 [28];
            assume (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)0)
                   (pi:real)) [29];
            assume (cos:real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)0)
                   (pi:real)) =
                   (real_neg:real->real) ((real_of_num:num->real)1) [30];
            (real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
            0 =
            (real_neg:real->real) ((real_of_num:num->real)1)
            ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_of_num:num->real)0)
            ==> 0 < 3
            ==> ~(integer:real->bool) ((real_of_num:num->real)0) [31]
              from REAL_ARITH_TAC;
            (cos:real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)0)
            (pi:real)) =
            (real_neg:real->real) ((real_of_num:num->real)1)
            ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_mul:real->real->real) ((real_of_num:num->real)0)
                (pi:real))
            ==> 0 < 3
            ==> (integer:real->bool) ((real_of_num:num->real)0)
            ==> (F:bool) [32]
              by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [COS_0; REAL_MUL_LZERO; COS_NPI]),31;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),30,29,28,27,32;
          ~((n:num) = 0) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),22,21,25,24,26;
          (integer:real->bool) ((real_of_num:num->real)2)
          ==> 2 < 3
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              (pi:real))
          ==> (cos:real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              (pi:real)) =
              (real_neg:real->real) ((real_of_num:num->real)1)
          ==> (F:bool) [34]
          proof
            assume (integer:real->bool) ((real_of_num:num->real)2) [35];
            assume 2 < 3 [36];
            assume (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   (pi:real)) [37];
            assume (cos:real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   (pi:real)) =
                   (real_neg:real->real) ((real_of_num:num->real)1) [38];
            (real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
            2 =
            (real_neg:real->real) ((real_of_num:num->real)1)
            ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                (pi:real))
            ==> 2 < 3
            ==> ~(integer:real->bool) ((real_of_num:num->real)2) [39]
              from REAL_ARITH_TAC;
            (cos:real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (pi:real)) =
            (real_neg:real->real) ((real_of_num:num->real)1)
            ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                (pi:real))
            ==> 2 < 3
            ==> (integer:real->bool) ((real_of_num:num->real)2)
            ==> (F:bool) [40]
              by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [COS_0; REAL_MUL_LZERO; COS_NPI]),39;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),38,37,36,35,40;
          ~((n:num) = 2) [41]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),22,21,25,24,34;
          ~((n:num) = 0) /\ ~((n:num) = 2) [42]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),22,21,25,24,33,41;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),22,21,25,24,42;
        (n:num) < 3 /\ ~((n:num) = 0) /\ ~((n:num) = 2) [43]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (SIMP_RULE [REAL_LT_RMUL_EQ; PI_POS; REAL_OF_NUM_LT])),22,21,20,19,23;
        (n:num) = 1 [44]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "n < 3 /\\ ~(n = 0) /\\ ~(n = 2) ==> n = 1"))),22,21,20,19,43;
        (real_of_num:num->real)(n:num) = (real_of_num:num->real)1 [45]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_EQ]),22,21,20,19,44;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_RING (parse_term "n = &1 ==> n * p = p"))),22,21,20,19,45;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?n. nn = &n")
  (X_CHOOSE_THEN (parse_term "n:num") SUBST_ALL_TAC)),14,13,12,11,17,18;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?n. integer n /\\ x = n * pi")
  (X_CHOOSE_THEN (parse_term "nn:real")
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))),5,4,3,9,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let TRIANGLE_ANGLE_SUM = Miz3_inline.prove_block
 (`!A B C:real^N. ~(A = B) /\ ~(A = C) /\ ~(B = C)
                  ==> angle(B,A,C) + angle(A,B,C) + angle(B,C,A) = pi`,
  ("@binding:100/cosine.ml:197:4:TRIANGLE_ANGLE_SUM:0", {miz|proof
  let A B C be real^N;
  assume ~(A = B) /\ ~(A = C) /\ ~(B = C) [hyp];
  ~(A = B) [part] by MESON_TAC, hyp;
  ~(A = C) [part2] by MESON_TAC, hyp;
  ~(B = C) [part3] by MESON_TAC, hyp;
  now [sufficient5]
    assume angle (B,A,C) = pi [hyp2];
    assume angle (A,B,C) = pi [hyp3];
    assume angle (B,C,A) = pi [hyp4];
    thus false
    proof
      ~(A - B = vec 0)
      ==> ~(A - C = vec 0)
      ==> ~(B - C = vec 0)
      ==> dist (B,C) = dist (B,A) + dist (A,C)
      ==> dist (A,C) = dist (A,B) + dist (B,C)
      ==> dist (B,A) = dist (B,C) + dist (C,A)
      ==> false [sufficient7] by (REWRITE_TAC [GSYM NORM_EQ_0; dist; NORM_SUB] THEN REAL_ARITH_TAC);
      dist (B,C) = dist (B,A) + dist (A,C)
      ==> dist (A,C) = dist (A,B) + dist (B,C)
      ==> dist (B,A) = dist (B,C) + dist (C,A)
      ==> false [sufficient6] by REPEAT
        (FIRST_X_ASSUM
           ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [GSYM VECTOR_SUB_EQ]))), part, part2, part3, sufficient7;
    qed by REPEAT (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP ANGLE_EQ_PI))), part, part2, part3, hyp2, hyp3, hyp4, sufficient6;
  end;
  ~(angle (B,A,C) = pi /\ angle (A,B,C) = pi /\ angle (B,C,A) = pi) [sufficient4] by REPEAT STRIP_TAC, part, part2, part3, sufficient5;
  &0 <= angle (B,A,C) /\
  angle (B,A,C) <= pi /\
  &0 <= angle (A,B,C) /\
  angle (A,B,C) <= pi /\
  &0 <= angle (B,C,A) /\
  angle (B,C,A) <= pi /\
  ~(angle (B,A,C) = pi /\ angle (A,B,C) = pi /\ angle (B,C,A) = pi) [sufficient3] by ASM_SIMP_TAC [ANGLE_RANGE], part, part2, part3, sufficient4;
  angle (B,A,C) + angle (A,B,C) + angle (B,C,A) < &3 * pi [sufficient2] by MATCH_MP_TAC
    (REAL_ARITH
       `&0 <= x /\ x <= p /\ &0 <= y /\ y <= p /\ &0 <= z /\ z <= p /\
      ~(x = p /\ y = p /\ z = p)
      ==> x + y + z < &3 * p`), sufficient3;
  cos (angle (B,A,C) + angle (A,B,C) + angle (B,C,A)) = -- &1 /\
  &0 <= angle (B,A,C) + angle (A,B,C) + angle (B,C,A) /\
  angle (B,A,C) + angle (A,B,C) + angle (B,C,A) < &3 * pi [sufficient] by ASM_SIMP_TAC [TRIANGLE_ANGLE_SUM_LEMMA; REAL_LE_ADD; ANGLE_RANGE], part, part2, part3, sufficient2;
qed by MATCH_MP_TAC COS_MINUS1_LEMMA, sufficient;
|miz}));;

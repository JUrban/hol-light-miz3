(* ========================================================================= *)
(* Some geometric notions in real^N.                                         *)
(* ========================================================================= *)

needs "Multivariate/realanalysis.ml";;

prioritize_vector();;

(* ------------------------------------------------------------------------- *)
(* Pythagoras's theorem is almost immediate.                                 *)
(* ------------------------------------------------------------------------- *)

let PYTHAGORAS = Miz3_inline.prove
 (`!A B C:real^N.
        orthogonal (A - B) (C - B)
        ==> norm(C - A) pow 2 = norm(B - A) pow 2 + norm(C - B) pow 2`,
  ("@binding:Multivariate/geom.ml:13:4:PYTHAGORAS:0", {miz|!(A:real^N) B C. (orthogonal (A - B) (C - B)
==> norm (C - A) pow 2 = norm (B - A) pow 2 + norm (C - B) pow 2) by (REWRITE_TAC [NORM_POW_2; orthogonal; DOT_LSUB; DOT_RSUB; DOT_SYM] THEN CONV_TAC REAL_RING);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Angle between vectors (always 0 <= angle <= pi).                          *)
(* ------------------------------------------------------------------------- *)

let vector_angle = new_definition
 `vector_angle x y = if x = vec 0 \/ y = vec 0 then pi / &2
               else acs((x dot y) / (norm x * norm y))`;;

let VECTOR_ANGLE_LINEAR_IMAGE_EQ = Miz3_inline.prove
 (`!f x y. linear f /\ (!x. norm(f x) = norm x)
           ==> (vector_angle (f x) (f y) = vector_angle x y)`,
  ("@binding:Multivariate/geom.ml:28:4:VECTOR_ANGLE_LINEAR_IMAGE_EQ:0", {miz|!(f:real^?1827633->real^?1827634) x y. (linear f /\ (forall x. norm (f x) = norm x)
==> vector_angle (f x) (f y) = vector_angle x y)
proof
  let f be real^?1827633->real^?1827634;
  let x y be real^?1827633;
  assume linear f /\ (forall x. norm (f x) = norm x) [hyp];
qed by (ASM_SIMP_TAC [vector_angle; GSYM NORM_EQ_0] THEN ASM_MESON_TAC [PRESERVES_NORM_PRESERVES_DOT]), hyp;
|miz}));;

add_linear_invariants [VECTOR_ANGLE_LINEAR_IMAGE_EQ];;

let VECTOR_ANGLE_ORTHOGONAL_TRANSFORMATION = Miz3_inline.prove
 (`!f x y:real^N.
        orthogonal_transformation f
        ==> vector_angle (f x) (f y) = vector_angle x y`,
  ("@binding:Multivariate/geom.ml:36:4:VECTOR_ANGLE_ORTHOGONAL_TRANSFORMATION:0", {miz|!(f:real^N->real^N) x y. (orthogonal_transformation f
==> vector_angle (f x) (f y) = vector_angle x y) by REWRITE_TAC [ORTHOGONAL_TRANSFORMATION; VECTOR_ANGLE_LINEAR_IMAGE_EQ];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basic properties of vector angles.                                        *)
(* ------------------------------------------------------------------------- *)

let VECTOR_ANGLE_REFL = Miz3_inline.prove
 (`!x. vector_angle x x = if x = vec 0 then pi / &2 else &0`,
  ("@binding:Multivariate/geom.ml:46:4:VECTOR_ANGLE_REFL:0", {miz|!(x:real^?1827709). (vector_angle x x = (if x = vec 0 then pi / &2 else &0))
proof
  let x be real^?1827709;
  (if x = vec 0 then pi / &2 else acs ((x dot x) / (norm x * norm x))) =
  (if x = vec 0 then pi / &2 else &0) [sufficient]
  proof
    cases;
    suppose x = vec 0 [case_hyp];
    qed by REWRITE_TAC, case_hyp;
    suppose ~(x = vec 0) [case_hyp2];
      acs ((x dot x) / (norm x * norm x)) = (if false then pi / &2 else &0) [reduced] by (ASM_REWRITE_TAC [GSYM NORM_POW_2; REAL_POW_2] THEN ASM_SIMP_TAC [REAL_DIV_REFL; REAL_ENTIRE; NORM_EQ_0; ACS_1]), case_hyp2;
    qed by REWRITE_TAC, case_hyp2, reduced;
  end;
qed by REWRITE_TAC [vector_angle; DISJ_ACI], sufficient;
|miz}));;

let VECTOR_ANGLE_SYM = Miz3_inline.prove
 (`!x y. vector_angle x y = vector_angle y x`,
  ("@binding:Multivariate/geom.ml:52:4:VECTOR_ANGLE_SYM:0", {miz|!(x:real^?1827731) y. (vector_angle x y = vector_angle y x) by REWRITE_TAC [vector_angle; DISJ_SYM; DOT_SYM; REAL_MUL_SYM];
|miz}));;

let VECTOR_ANGLE_LMUL = Miz3_inline.prove
 (`!a x y:real^N.
        vector_angle (a % x) y =
                if a = &0 then pi / &2
                else if &0 <= a then vector_angle x y
                else pi - vector_angle x y`,
  ("@binding:Multivariate/geom.ml:56:4:VECTOR_ANGLE_LMUL:0", {miz|!a (x:real^N) y. (vector_angle (a % x) y =
(if a = &0
 then pi / &2
 else if &0 <= a then vector_angle x y else pi - vector_angle x y))
proof
  let a be real;
  let x y be real^N;
  cases;
  suppose a = &0 [case_hyp];
  qed by ASM_REWRITE_TAC [vector_angle; VECTOR_MUL_EQ_0], case_hyp;
  suppose ~(a = &0) [case_hyp2];
    (if x = vec 0 \/ y = vec 0
     then pi / &2
     else acs ((a % x dot y) / (norm (a % x) * norm y))) =
    (if &0 <= a
     then if x = vec 0 \/ y = vec 0
          then pi / &2
          else acs ((x dot y) / (norm x * norm y))
     else pi -
          (if x = vec 0 \/ y = vec 0
           then pi / &2
           else acs ((x dot y) / (norm x * norm y)))) [sufficient]
    proof
      cases;
      suppose x = vec 0 \/ y = vec 0 [case_hyp3];
      qed by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), case_hyp2, case_hyp3;
      suppose ~(x = vec 0 \/ y = vec 0) [case_hyp4];
        acs
        ((a * (x dot y)) *
         (inv (if &0 <= a then a else --a) * inv (norm x)) *
         inv (norm y)) =
        (if &0 <= a
         then acs ((x dot y) * inv (norm x) * inv (norm y))
         else pi - acs ((x dot y) * inv (norm x) * inv (norm y))) [sufficient3]
        proof
          cases;
          suppose &0 <= a [case_hyp5];
            acs ((a * (x dot y)) * (inv a * inv (norm x)) * inv (norm y)) =
            acs ((x dot y) * inv (norm x) * inv (norm y)) [sufficient4] by ASM_SIMP_TAC
              [REAL_FIELD
                 `~(a = &0) ==> (a * x) * (inv a * y) * z = x * y * z`], case_hyp2;
            acs ((a * (x dot y)) * (inv a * inv (norm x)) * inv (norm y)) =
            (if true
             then acs ((x dot y) * inv (norm x) * inv (norm y))
             else pi - acs ((x dot y) * inv (norm x) * inv (norm y))) [reduced2] by ASM_REWRITE_TAC [REAL_INV_NEG; REAL_MUL_LNEG; REAL_MUL_RNEG], case_hyp2, case_hyp4, case_hyp5, sufficient4;
          qed by REWRITE_TAC, case_hyp5, reduced2;
          suppose ~(&0 <= a) [case_hyp6];
            -- &1 <= (x dot y) * inv (norm x) * inv (norm y) /\
            (x dot y) * inv (norm x) * inv (norm y) <= &1 [sufficient7] by REWRITE_TAC [GSYM REAL_ABS_BOUNDS; GSYM REAL_INV_MUL; GSYM real_div; NORM_CAUCHY_SCHWARZ_DIV];
            acs (--((x dot y) * inv (norm x) * inv (norm y))) =
            pi - acs ((x dot y) * inv (norm x) * inv (norm y)) [sufficient6] by MATCH_MP_TAC ACS_NEG, sufficient7;
            acs (--((a * (x dot y)) * (inv a * inv (norm x)) * inv (norm y))) =
            pi - acs ((x dot y) * inv (norm x) * inv (norm y)) [sufficient5] by ASM_SIMP_TAC
              [REAL_FIELD
                 `~(a = &0) ==> (a * x) * (inv a * y) * z = x * y * z`], case_hyp2, case_hyp4, case_hyp6, sufficient6;
            acs ((a * (x dot y)) * (inv (--a) * inv (norm x)) * inv (norm y)) =
            (if false
             then acs ((x dot y) * inv (norm x) * inv (norm y))
             else pi - acs ((x dot y) * inv (norm x) * inv (norm y))) [reduced3] by ASM_REWRITE_TAC [REAL_INV_NEG; REAL_MUL_LNEG; REAL_MUL_RNEG], case_hyp2, case_hyp4, case_hyp6, sufficient5;
          qed by REWRITE_TAC, case_hyp6, reduced3;
        end;
        acs ((a % x dot y) / (norm (a % x) * norm y)) =
        (if &0 <= a
         then acs ((x dot y) / (norm x * norm y))
         else pi - acs ((x dot y) / (norm x * norm y))) [sufficient2] by REWRITE_TAC [NORM_MUL; DOT_LMUL; real_div; REAL_INV_MUL; real_abs], sufficient3;
      qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp4, sufficient2;
    end;
    vector_angle (a % x) y =
    (if &0 <= a then vector_angle x y else pi - vector_angle x y) [reduced] by ASM_REWRITE_TAC [vector_angle; VECTOR_MUL_EQ_0], case_hyp2, sufficient;
  qed by REWRITE_TAC, case_hyp2, reduced;
end;
|miz}));;

let VECTOR_ANGLE_RMUL = Miz3_inline.prove
 (`!a x y:real^N.
        vector_angle x (a % y) =
                if a = &0 then pi / &2
                else if &0 <= a then vector_angle x y
                else pi - vector_angle x y`,
  ("@binding:Multivariate/geom.ml:75:4:VECTOR_ANGLE_RMUL:0", {miz|!a (x:real^N) y. (vector_angle x (a % y) =
(if a = &0
 then pi / &2
 else if &0 <= a then vector_angle x y else pi - vector_angle x y)) by (ONCE_REWRITE_TAC [VECTOR_ANGLE_SYM] THEN REWRITE_TAC [VECTOR_ANGLE_LMUL]);
|miz}));;

let VECTOR_ANGLE_LNEG = Miz3_inline.prove
 (`!x y. vector_angle (--x) y = pi - vector_angle x y`,
  ("@binding:Multivariate/geom.ml:84:4:VECTOR_ANGLE_LNEG:0", {miz|!(x:real^?1827932) y. (vector_angle (--x) y = pi - vector_angle x y) by (REWRITE_TAC [VECTOR_ARITH `--x = -- &1 % x`; VECTOR_ANGLE_LMUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV);
|miz}));;

let VECTOR_ANGLE_RNEG = Miz3_inline.prove
 (`!x y. vector_angle x (--y) = pi - vector_angle x y`,
  ("@binding:Multivariate/geom.ml:89:4:VECTOR_ANGLE_RNEG:0", {miz|!(x:real^?1827959) y. (vector_angle x (--y) = pi - vector_angle x y) by (ONCE_REWRITE_TAC [VECTOR_ANGLE_SYM] THEN REWRITE_TAC [VECTOR_ANGLE_LNEG]);
|miz}));;

let VECTOR_ANGLE_NEG2 = Miz3_inline.prove
 (`!x y. vector_angle (--x) (--y) = vector_angle x y`,
  ("@binding:Multivariate/geom.ml:93:4:VECTOR_ANGLE_NEG2:0", {miz|!(x:real^?1827986) y. (vector_angle (--x) (--y) = vector_angle x y) by (REWRITE_TAC [VECTOR_ANGLE_LNEG; VECTOR_ANGLE_RNEG] THEN REAL_ARITH_TAC);
|miz}));;

let SIN_VECTOR_ANGLE_LMUL = Miz3_inline.prove
 (`!a x y:real^N.
        sin(vector_angle (a % x) y) =
        if a = &0 then &1 else sin(vector_angle x y)`,
  ("@binding:Multivariate/geom.ml:97:4:SIN_VECTOR_ANGLE_LMUL:0", {miz|!a (x:real^N) y. (sin (vector_angle (a % x) y) =
(if a = &0 then &1 else sin (vector_angle x y)))
proof
  let a be real;
  let x y be real^N;
  sin
  (if a = &0
   then pi / &2
   else if &0 <= a then vector_angle x y else pi - vector_angle x y) =
  (if a = &0 then &1 else sin (vector_angle x y)) [sufficient]
  proof
    cases;
    suppose a = &0 [case_hyp];
    qed by ASM_REWRITE_TAC [SIN_PI2], case_hyp;
    suppose ~(a = &0) [case_hyp2];
      sin (if &0 <= a then vector_angle x y else pi - vector_angle x y) =
      sin (vector_angle x y) [sufficient2]
      proof
        cases;
        suppose &0 <= a [case_hyp3];
        qed by REWRITE_TAC, case_hyp3;
        suppose ~(&0 <= a) [case_hyp4];
          sin (pi - vector_angle x y) = sin (vector_angle x y) [reduced] by (ASM_REWRITE_TAC [SIN_SUB; SIN_PI; COS_PI] THEN REAL_ARITH_TAC), case_hyp2, case_hyp4;
        qed by REWRITE_TAC, case_hyp4, reduced;
      end;
    qed by ASM_REWRITE_TAC [SIN_PI2], case_hyp2, sufficient2;
  end;
qed by REWRITE_TAC [VECTOR_ANGLE_LMUL], sufficient;
|miz}));;

let SIN_VECTOR_ANGLE_RMUL = Miz3_inline.prove
 (`!a x y:real^N.
        sin(vector_angle x (a % y)) =
        if a = &0 then &1 else sin(vector_angle x y)`,
  ("@binding:Multivariate/geom.ml:106:4:SIN_VECTOR_ANGLE_RMUL:0", {miz|!a (x:real^N) y. (sin (vector_angle x (a % y)) =
(if a = &0 then &1 else sin (vector_angle x y))) by (ONCE_REWRITE_TAC [VECTOR_ANGLE_SYM] THEN REWRITE_TAC [SIN_VECTOR_ANGLE_LMUL]);
|miz}));;

let VECTOR_ANGLE = Miz3_inline.prove
 (`!x y:real^N. x dot y = norm(x) * norm(y) * cos(vector_angle x y)`,
  ("@binding:Multivariate/geom.ml:113:4:VECTOR_ANGLE:0", {miz|!(x:real^N) y. (x dot y = norm x * norm y * cos (vector_angle x y))
proof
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
          -- &1 <= (x dot y) / (norm x * norm y) /\
          (x dot y) / (norm x * norm y) <= &1 [sufficient6] by ASM_REWRITE_TAC [REAL_BOUNDS_LE; NORM_CAUCHY_SCHWARZ_DIV];
          (x dot y) / (norm x * norm y) =
          cos (acs ((x dot y) / (norm x * norm y))) [sufficient5] by MATCH_MP_TAC (GSYM COS_ACS), sufficient6;
          x dot y = cos (acs ((x dot y) / (norm x * norm y))) * norm x * norm y [sufficient4] by ASM_SIMP_TAC [GSYM REAL_EQ_LDIV_EQ; REAL_LT_MUL; NORM_POS_LT], case_hyp2, case_hyp4, sufficient5;
          x dot y = norm x * norm y * cos (acs ((x dot y) / (norm x * norm y))) [sufficient3] by ONCE_REWRITE_TAC [AC REAL_MUL_AC `a * b * c:real = c * a * b`], sufficient4;
        qed by ASM_REWRITE_TAC [DOT_RZERO; NORM_0; REAL_MUL_LZERO; REAL_MUL_RZERO], case_hyp2, case_hyp4, sufficient3;
      end;
    qed by ASM_REWRITE_TAC [DOT_LZERO; NORM_0; REAL_MUL_LZERO], case_hyp2, sufficient2;
  end;
qed by REWRITE_TAC [vector_angle], sufficient;
|miz}));;

let VECTOR_ANGLE_RANGE = Miz3_inline.prove
 (`!x y:real^N. &0 <= vector_angle x y /\ vector_angle x y <= pi`,
  ("@binding:Multivariate/geom.ml:125:4:VECTOR_ANGLE_RANGE:0", {miz|!(x:real^N) y. (&0 <= vector_angle x y /\ vector_angle x y <= pi)
proof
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
      -- &1 <= (x dot y) / (norm x * norm y) /\
      (x dot y) / (norm x * norm y) <= &1 [sufficient3] by ASM_REWRITE_TAC [REAL_BOUNDS_LE; NORM_CAUCHY_SCHWARZ_DIV];
      &0 <= acs ((x dot y) / (norm x * norm y)) /\
      acs ((x dot y) / (norm x * norm y)) <= pi [sufficient2] by MATCH_MP_TAC ACS_BOUNDS, sufficient3;
      &0 <= acs ((x dot y) / (norm x * norm y)) /\
      acs ((x dot y) / (norm x * norm y)) <= pi [reduced2] by RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM]), case_hyp2, sufficient2;
    qed by REWRITE_TAC, case_hyp2, reduced2;
  end;
qed by REWRITE_TAC [vector_angle], sufficient;
|miz}));;

let ORTHOGONAL_VECTOR_ANGLE = Miz3_inline.prove
 (`!x y:real^N. orthogonal x y <=> vector_angle x y = pi / &2`,
  ("@binding:Multivariate/geom.ml:132:4:ORTHOGONAL_VECTOR_ANGLE:0", {miz|!(x:real^N) y. (orthogonal x y <=> vector_angle x y = pi / &2)
proof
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
            (x dot y) / (norm x * norm y) = &0 ==> x dot y = &0 [sufficient8] by ASM_SIMP_TAC [REAL_EQ_LDIV_EQ; REAL_LT_MUL; NORM_POS_LT; REAL_MUL_LZERO], case_hyp2, case_hyp4;
            cos (acs ((x dot y) / (norm x * norm y))) = cos (pi / &2)
            ==> x dot y = &0 [sufficient7] by SIMP_TAC [COS_ACS; REAL_BOUNDS_LE; NORM_CAUCHY_SCHWARZ_DIV; COS_PI2], case_hyp2, case_hyp4, sufficient8;
          qed by DISCH_THEN ((o) MP_TAC (AP_TERM `cos`)), case_hyp2, case_hyp4, sufficient7;
          x dot y = &0 <=> acs ((x dot y) / (norm x * norm y)) = pi / &2 [sufficient3] by EQ_TAC, forward, backward;
        qed by ASM_REWRITE_TAC [DOT_RZERO], case_hyp2, case_hyp4, sufficient3;
      end;
    qed by ASM_REWRITE_TAC [DOT_LZERO], case_hyp2, sufficient2;
  end;
qed by REWRITE_TAC [orthogonal; vector_angle], sufficient;
|miz}));;

let VECTOR_ANGLE_EQ_0 = Miz3_inline.prove
 (`!x y:real^N. vector_angle x y = &0 <=>
                ~(x = vec 0) /\ ~(y = vec 0) /\ norm(x) % y = norm(y) % x`,
  ("@binding:Multivariate/geom.ml:145:4:VECTOR_ANGLE_EQ_0:0", {miz|!(x:real^N) y. (vector_angle x y = &0 <=>
~(x = vec 0) /\ ~(y = vec 0) /\ norm x % y = norm y % x)
proof
  let x y be real^N;
  cases;
  suppose x = vec 0 [case_hyp];
  qed by ASM_SIMP_TAC
    [vector_angle; PI_NZ; REAL_ARITH `x / &2 = &0 <=> x = &0`], case_hyp;
  suppose ~(x = vec 0) [case_hyp2];
    cases;
    suppose y = vec 0 [case_hyp3];
    qed by ASM_SIMP_TAC
      [vector_angle; PI_NZ; REAL_ARITH `x / &2 = &0 <=> x = &0`], case_hyp3;
    suppose ~(y = vec 0) [case_hyp4];
      acs ((x dot y) / (norm x * norm y)) = &0 <=>
      (x dot y) / (norm x * norm y) = &1 [sufficient4] by MESON_TAC [ACS_1; COS_ACS; REAL_BOUNDS_LE; NORM_CAUCHY_SCHWARZ_DIV; COS_0], case_hyp2, case_hyp4;
      acs ((x dot y) / (norm x * norm y)) = &0 <=>
      x dot y = &1 * norm x * norm y [sufficient3] by ASM_SIMP_TAC [GSYM REAL_EQ_LDIV_EQ; NORM_POS_LT; REAL_LT_MUL], case_hyp2, case_hyp4, sufficient4;
      acs ((x dot y) / (norm x * norm y)) = &0 <=> x dot y = norm x * norm y [sufficient2] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_MUL_LID], case_hyp2, case_hyp4, sufficient3;
      acs ((x dot y) / (norm x * norm y)) = &0 <=> norm x % y = norm y % x [sufficient] by REWRITE_TAC [GSYM NORM_CAUCHY_SCHWARZ_EQ], sufficient2;
    qed by ASM_SIMP_TAC
      [vector_angle; PI_NZ; REAL_ARITH `x / &2 = &0 <=> x = &0`], case_hyp2, case_hyp4, sufficient;
  end;
end;
|miz}));;

let VECTOR_ANGLE_EQ_PI = Miz3_inline.prove
 (`!x y:real^N. vector_angle x y = pi <=>
                ~(x = vec 0) /\ ~(y = vec 0) /\
                norm(x) % y + norm(y) % x = vec 0`,
  ("@binding:Multivariate/geom.ml:156:4:VECTOR_ANGLE_EQ_PI:0", {miz|!(x:real^N) y. (vector_angle x y = pi <=>
~(x = vec 0) /\ ~(y = vec 0) /\ norm x % y + norm y % x = vec 0)
proof
  let x y be real^N;
  (vector_angle x y = pi <=>
   ~(x = vec 0) /\ ~(--y = vec 0) /\ norm x % --y = norm (--y) % x)
  ==> (~(x = vec 0) /\ ~(--y = vec 0) /\ norm x % --y = norm (--y) % x <=>
       ~(x = vec 0) /\ ~(y = vec 0) /\ norm x % y + norm y % x = vec 0) [sufficient2]
  proof
    assume vector_angle x y = pi <=>
    ~(x = vec 0) /\ ~(--y = vec 0) /\ norm x % --y = norm (--y) % x [hyp];
    ~(y = vec 0) /\ norm x % --y = norm y % x <=>
    ~(y = vec 0) /\ norm x % y + norm y % x = vec 0 [sufficient4] by (AP_TERM_TAC THEN VECTOR_ARITH_TAC), hyp;
    ~(x = vec 0) /\ ~(y = vec 0) /\ norm x % --y = norm y % x <=>
    ~(x = vec 0) /\ ~(y = vec 0) /\ norm x % y + norm y % x = vec 0 [sufficient3] by AP_TERM_TAC, sufficient4;
  qed by REWRITE_TAC [NORM_NEG; VECTOR_ARITH `--x = vec 0 <=> x = vec 0`], sufficient3;
  (vector_angle x (--y) = &0 <=>
   ~(x = vec 0) /\ ~(--y = vec 0) /\ norm x % --y = norm (--y) % x)
  ==> (vector_angle x y = pi <=>
       ~(x = vec 0) /\ ~(y = vec 0) /\ norm x % y + norm y % x = vec 0) [sufficient] by SIMP_TAC
    [VECTOR_ANGLE_RNEG; REAL_ARITH `pi - x = &0 <=> x = pi`], sufficient2;
qed by MP_TAC
  (ISPECL [`x:real^N`; `--y:real^N`] VECTOR_ANGLE_EQ_0), sufficient;
|miz}));;

let VECTOR_ANGLE_EQ_0_DIST = Miz3_inline.prove
 (`!x y:real^N. vector_angle x y = &0 <=>
                ~(x = vec 0) /\ ~(y = vec 0) /\ norm(x + y) = norm x + norm y`,
  ("@binding:Multivariate/geom.ml:167:4:VECTOR_ANGLE_EQ_0_DIST:0", {miz|!(x:real^N) y. (vector_angle x y = &0 <=>
~(x = vec 0) /\ ~(y = vec 0) /\ norm (x + y) = norm x + norm y) by REWRITE_TAC [VECTOR_ANGLE_EQ_0; GSYM NORM_TRIANGLE_EQ];
|miz}));;

let VECTOR_ANGLE_EQ_PI_DIST = Miz3_inline.prove
 (`!x y:real^N. vector_angle x y = pi <=>
                ~(x = vec 0) /\ ~(y = vec 0) /\ norm(x - y) = norm x + norm y`,
  ("@binding:Multivariate/geom.ml:172:4:VECTOR_ANGLE_EQ_PI_DIST:0", {miz|!(x:real^N) y. (vector_angle x y = pi <=>
~(x = vec 0) /\ ~(y = vec 0) /\ norm (x - y) = norm x + norm y)
proof
  let x y be real^N;
  (vector_angle x y = pi <=>
   ~(x = vec 0) /\ ~(--y = vec 0) /\ norm (x + --y) = norm x + norm (--y))
  ==> (~(x = vec 0) /\
       ~(--y = vec 0) /\
       norm (x + --y) = norm x + norm (--y) <=>
       ~(x = vec 0) /\ ~(y = vec 0) /\ norm (x - y) = norm x + norm y) [sufficient2]
  proof
    assume vector_angle x y = pi <=>
    ~(x = vec 0) /\ ~(--y = vec 0) /\ norm (x + --y) = norm x + norm (--y) [hyp];
  qed by (REWRITE_TAC [NORM_NEG] THEN NORM_ARITH_TAC), hyp;
  (vector_angle x (--y) = &0 <=>
   ~(x = vec 0) /\ ~(--y = vec 0) /\ norm (x + --y) = norm x + norm (--y))
  ==> (vector_angle x y = pi <=>
       ~(x = vec 0) /\ ~(y = vec 0) /\ norm (x - y) = norm x + norm y) [sufficient] by SIMP_TAC
    [VECTOR_ANGLE_RNEG; REAL_ARITH `pi - x = &0 <=> x = pi`], sufficient2;
qed by MP_TAC
  (ISPECL [`x:real^N`; `--y:real^N`]
     VECTOR_ANGLE_EQ_0_DIST), sufficient;
|miz}));;

let SIN_VECTOR_ANGLE_POS = Miz3_inline.prove
 (`!v w. &0 <= sin(vector_angle v w)`,
  ("@binding:Multivariate/geom.ml:180:4:SIN_VECTOR_ANGLE_POS:0", {miz|!(v:real^?1828530) w. (&0 <= sin (vector_angle v w)) by SIMP_TAC [SIN_POS_PI_LE; VECTOR_ANGLE_RANGE];
|miz}));;

let SIN_VECTOR_ANGLE_EQ_0 = Miz3_inline.prove
 (`!x y. sin(vector_angle x y) = &0 <=>
           vector_angle x y = &0 \/ vector_angle x y = pi`,
  ("@binding:Multivariate/geom.ml:184:4:SIN_VECTOR_ANGLE_EQ_0:0", {miz|!(x:real^?1828548) y. (sin (vector_angle x y) = &0 <=>
vector_angle x y = &0 \/ vector_angle x y = pi) by MESON_TAC [SIN_POS_PI; VECTOR_ANGLE_RANGE; REAL_LT_LE; SIN_0; SIN_PI];
|miz}));;

let ASN_SIN_VECTOR_ANGLE = Miz3_inline.prove
 (`!x y:real^N.
        asn(sin(vector_angle x y)) =
          if vector_angle x y <= pi / &2 then vector_angle x y
          else pi - vector_angle x y`,
  ("@binding:Multivariate/geom.ml:189:4:ASN_SIN_VECTOR_ANGLE:0", {miz|!(x:real^N) y. (asn (sin (vector_angle x y)) =
(if vector_angle x y <= pi / &2
 then vector_angle x y
 else pi - vector_angle x y))
proof
  let x y be real^N;
  cases;
  suppose vector_angle x y <= pi / &2 [case_hyp];
    --(pi / &2) <= vector_angle x y /\ vector_angle x y <= pi / &2 [sufficient] by (MP_TAC
      (ISPECL [`x:real^N`; `y:real^N`] VECTOR_ANGLE_RANGE) THEN ASM_REAL_ARITH_TAC), case_hyp;
    asn (sin (vector_angle x y)) = vector_angle x y [reduced] by MATCH_MP_TAC ASN_SIN, sufficient;
  qed by REWRITE_TAC, case_hyp, reduced;
  suppose ~(vector_angle x y <= pi / &2) [case_hyp2];
    exists y'.
        asn (sin (vector_angle x y)) = y' /\ y' = pi - vector_angle x y [sufficient2]
    proof
      take asn (sin (pi - vector_angle x y));
      thus asn (sin (vector_angle x y)) = asn (sin (pi - vector_angle x y))
      proof
        sin (vector_angle x y) = sin (pi - vector_angle x y) [sufficient4] by (REWRITE_TAC [SIN_SUB; SIN_PI; COS_PI] THEN REAL_ARITH_TAC), case_hyp2;
      qed by AP_TERM_TAC, sufficient4;
      thus asn (sin (pi - vector_angle x y)) = pi - vector_angle x y
      proof
        --(pi / &2) <= pi - vector_angle x y /\
        pi - vector_angle x y <= pi / &2 [sufficient3] by (MP_TAC
          (ISPECL [`x:real^N`; `y:real^N`] VECTOR_ANGLE_RANGE) THEN ASM_REAL_ARITH_TAC), case_hyp2;
      qed by MATCH_MP_TAC ASN_SIN, sufficient3;
    end;
    asn (sin (vector_angle x y)) = pi - vector_angle x y [reduced2] by MATCH_MP_TAC EQ_TRANS, sufficient2;
  qed by REWRITE_TAC, case_hyp2, reduced2;
end;
|miz}));;

let SIN_VECTOR_ANGLE_EQ = Miz3_inline.prove
 (`!x y w z.
        sin(vector_angle x y) = sin(vector_angle w z) <=>
            vector_angle x y = vector_angle w z \/
            vector_angle x y = pi - vector_angle w z`,
  ("@binding:Multivariate/geom.ml:205:4:SIN_VECTOR_ANGLE_EQ:0", {miz|!(x:real^?1828649) y (w:real^?1828653) z. (sin (vector_angle x y) = sin (vector_angle w z) <=>
vector_angle x y = vector_angle w z \/
vector_angle x y = pi - vector_angle w z)
proof
  let x y be real^?1828649;
  let w z be real^?1828653;
  now [forward]
    assume sin (vector_angle x y) = sin (vector_angle w z) [hyp];
    thus vector_angle x y = vector_angle w z \/
    vector_angle x y = pi - vector_angle w z
    proof
      asn (sin (vector_angle x y)) = asn (sin (vector_angle w z)) [fact] by AP_TERM `asn`, hyp;
      asn (sin (vector_angle x y)) = asn (sin (vector_angle w z))
      ==> vector_angle x y = vector_angle w z \/
          vector_angle x y = pi - vector_angle w z [sufficient] by (REWRITE_TAC [ASN_SIN_VECTOR_ANGLE] THEN REAL_ARITH_TAC);
    qed by MATCH_MP_TAC, sufficient, fact;
  end;
  vector_angle x y = vector_angle w z \/
  vector_angle x y = pi - vector_angle w z
  ==> sin (vector_angle x y) = sin (vector_angle w z) [backward]
  proof
    now [first]
      assume vector_angle x y = vector_angle w z [hyp2];
      thus sin (vector_angle x y) = sin (vector_angle w z) by ASM_REWRITE_TAC [SIN_SUB; SIN_PI; COS_PI], hyp2;
    end;
    now [second]
      assume vector_angle x y = pi - vector_angle w z [hyp3];
      thus sin (vector_angle x y) = sin (vector_angle w z) by (ASM_REWRITE_TAC [SIN_SUB; SIN_PI; COS_PI] THEN REAL_ARITH_TAC), hyp3;
    end;
  qed by STRIP_TAC, first, second;
qed by EQ_TAC, forward, backward;
|miz}));;

let CONTINUOUS_WITHIN_CX_VECTOR_ANGLE_COMPOSE = Miz3_inline.prove
 (`!f:real^M->real^N g x s.
     ~(f x = vec 0) /\ ~(g x = vec 0) /\
     f continuous (at x within s) /\
     g continuous (at x within s)
     ==> (\x. Cx(vector_angle (f x) (g x))) continuous (at x within s)`,
  ("@binding:Multivariate/geom.ml:216:4:CONTINUOUS_WITHIN_CX_VECTOR_ANGLE_COMPOSE:0", {miz|!(f:real^M->real^N) g x s. (~(f x = vec 0) /\
~(g x = vec 0) /\
f continuous at x within s /\
g continuous at x within s
==> (\x. Cx (vector_angle (f x) (g x))) continuous at x within s)
proof
  let f g be real^M->real^N;
  let x be real^M;
  let s be real^M->bool;
  assume ~(f x = vec 0) /\
  ~(g x = vec 0) /\
  f continuous at x within s /\
  g continuous at x within s [hyp];
  cases;
  suppose trivial_limit (at x within s) [case_hyp];
  qed by ASM_SIMP_TAC [CONTINUOUS_TRIVIAL_LIMIT; vector_angle], case_hyp;
  suppose ~trivial_limit (at x within s) [case_hyp2];
    cacs o (\x. Cx ((f x dot g x) / (norm (f x) * norm (g x)))) continuous
    at x within s [first]
    proof
      (\x. Cx ((f x dot g x) / (norm (f x) * norm (g x)))) continuous
      at x within s /\
      cacs continuous
      at ((\x. Cx ((f x dot g x) / (norm (f x) * norm (g x)))) x) within
      IMAGE (\x. Cx ((f x dot g x) / (norm (f x) * norm (g x)))) s [sufficient2]
      proof
        thus (\x. Cx ((f x dot g x) / (norm (f x) * norm (g x)))) continuous
        at x within s
        proof
          lift o (\x. norm (f x)) continuous at x within s /\
          (\x. lift (norm (g x))) continuous at x within s [sufficient10] by ASM_SIMP_TAC [CONTINUOUS_LIFT_NORM_COMPOSE; o_DEF], hyp;
          (\x. norm (f x) % lift (norm (g x))) continuous at x within s [sufficient9] by MATCH_MP_TAC CONTINUOUS_MUL, sufficient10;
          (\x. lift (f x dot g x)) continuous at x within s /\
          (\x. norm (f x) % lift (norm (g x))) continuous at x within s [sufficient8] by ASM_SIMP_TAC [CONTINUOUS_LIFT_DOT2], hyp, case_hyp2, sufficient9;
          (\x. Cx (f x dot g x)) continuous at x within s /\
          (\x. Cx (norm (f x)) * Cx (norm (g x))) continuous at x within s [sufficient7] by REWRITE_TAC [CONTINUOUS_CX_LIFT; GSYM CX_MUL; LIFT_CMUL], sufficient8;
          (\x. Cx (f x dot g x)) continuous at x within s /\
          (\x. Cx (norm (f x)) * Cx (norm (g x))) continuous at x within s /\
          ~(Cx (norm (f (netlimit (at x within s)))) *
            Cx (norm (g (netlimit (at x within s)))) =
            Cx (&0)) [sufficient6] by ASM_SIMP_TAC [NETLIMIT_WITHIN; COMPLEX_ENTIRE; CX_INJ; NORM_EQ_0], hyp, case_hyp2, sufficient7;
          (\x. Cx (f x dot g x) / (Cx (norm (f x)) * Cx (norm (g x)))) continuous
          at x within s [sufficient5] by MATCH_MP_TAC CONTINUOUS_COMPLEX_DIV, sufficient6;
        qed by REWRITE_TAC [CX_DIV; CX_MUL], sufficient5;
        thus cacs continuous
        at ((\x. Cx ((f x dot g x) / (norm (f x) * norm (g x)))) x) within
        IMAGE (\x. Cx ((f x dot g x) / (norm (f x) * norm (g x)))) s
        proof
          exists s'.
              cacs continuous
              at ((\x. Cx ((f x dot g x) / (norm (f x) * norm (g x)))) x) within
              s' /\
              IMAGE (\x. Cx ((f x dot g x) / (norm (f x) * norm (g x)))) s SUBSET
              s' [sufficient3]
          proof
            take {z | real z /\ abs (Re z) <= &1};
            IMAGE (\x. Cx ((f x dot g x) / (norm (f x) * norm (g x)))) s SUBSET
            {z | real z /\ abs (Re z) <= &1} [sufficient4] by REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_ELIM_THM; REAL_CX; RE_CX; NORM_CAUCHY_SCHWARZ_DIV];
          qed by REWRITE_TAC [CONTINUOUS_WITHIN_CACS_REAL], sufficient4;
        qed by MATCH_MP_TAC CONTINUOUS_WITHIN_SUBSET, sufficient3;
      end;
    qed by MATCH_MP_TAC CONTINUOUS_WITHIN_COMPOSE, sufficient2;
    cacs o (\x. Cx ((f x dot g x) / (norm (f x) * norm (g x)))) continuous
    at x within s
    ==> (\x.
             Cx
             (if f x = vec 0 \/ g x = vec 0
              then pi / &2
              else acs ((f x dot g x) / (norm (f x) * norm (g x))))) continuous
        at x within s [second]
    proof
      eventually (\y. ~(f y = vec 0) /\ ~(g y = vec 0)) (at x within s) [first2]
      proof
        eventually (\y. ~(f y = vec 0)) (at x within s) /\
        eventually (\y. ~(g y = vec 0)) (at x within s) [sufficient13]
        proof
          thus eventually (\y. ~(f y = vec 0)) (at x within s)
          proof
            forall x'.
                (\x'. dist (f x',f x) < norm (f x)) x' ==> (\y. ~(f y = vec 0)) x' [sufficient23] by (REWRITE_TAC [] THEN CONV_TAC NORM_ARITH), hyp, case_hyp2;
            eventually (\x'. dist (f x',f x) < norm (f x)) (at x within s)
            ==> eventually (\y. ~(f y = vec 0)) (at x within s) [sufficient22] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] EVENTUALLY_MONO), sufficient23;
            (&0 < norm (f x)
             ==> eventually (\x'. dist (f x',f x) < norm (f x)) (at x within s))
            ==> eventually (\y. ~(f y = vec 0)) (at x within s) [sufficient21] by ASM_REWRITE_TAC [NORM_POS_LT], hyp, case_hyp2, sufficient22;
            (forall e.
                 &0 < e ==> eventually (\x'. dist (f x',f x) < e) (at x within s))
            ==> eventually (\y. ~(f y = vec 0)) (at x within s) [sufficient20] by DISCH_THEN ((o) MP_TAC (SPEC `norm((f:real^M->real^N) x)`)), hyp, case_hyp2, sufficient21;
            f continuous at x within s
            ==> eventually (\y. ~(f y = vec 0)) (at x within s) [sufficient19] by REWRITE_TAC [CONTINUOUS_WITHIN; tendsto], sufficient20;
          qed by MATCH_MP_TAC, sufficient19, hyp;
          thus eventually (\y. ~(g y = vec 0)) (at x within s)
          proof
            forall x'.
                (\x'. dist (g x',g x) < norm (g x)) x' ==> (\y. ~(g y = vec 0)) x' [sufficient18] by (REWRITE_TAC [] THEN CONV_TAC NORM_ARITH), hyp, case_hyp2;
            eventually (\x'. dist (g x',g x) < norm (g x)) (at x within s)
            ==> eventually (\y. ~(g y = vec 0)) (at x within s) [sufficient17] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] EVENTUALLY_MONO), sufficient18;
            (&0 < norm (g x)
             ==> eventually (\x'. dist (g x',g x) < norm (g x)) (at x within s))
            ==> eventually (\y. ~(g y = vec 0)) (at x within s) [sufficient16] by ASM_REWRITE_TAC [NORM_POS_LT], hyp, case_hyp2, sufficient17;
            (forall e.
                 &0 < e ==> eventually (\x'. dist (g x',g x) < e) (at x within s))
            ==> eventually (\y. ~(g y = vec 0)) (at x within s) [sufficient15] by DISCH_THEN ((o) MP_TAC (SPEC `norm((g:real^M->real^N) x)`)), hyp, case_hyp2, sufficient16;
            g continuous at x within s
            ==> eventually (\y. ~(g y = vec 0)) (at x within s) [sufficient14] by REWRITE_TAC [CONTINUOUS_WITHIN; tendsto], sufficient15;
          qed by MATCH_MP_TAC, sufficient14, hyp;
        end;
      qed by REWRITE_TAC [EVENTUALLY_AND], sufficient13;
      eventually (\y. ~(f y = vec 0) /\ ~(g y = vec 0)) (at x within s)
      ==> eventually
          (\x.
               (\x. cacs (Cx ((f x dot g x) / (norm (f x) * norm (g x))))) x =
               (\x.
                    Cx
                    (if f x = vec 0 \/ g x = vec 0
                     then pi / &2
                     else acs ((f x dot g x) / (norm (f x) * norm (g x)))))
               x)
          (at x within s) [second2]
      proof
        forall x.
            (\y. ~(f y = vec 0) /\ ~(g y = vec 0)) x
            ==> (\x.
                     (\x.
                          cacs (Cx ((f x dot g x) / (norm (f x) * norm (g x)))))
                     x =
                     (\x.
                          Cx
                          (if f x = vec 0 \/ g x = vec 0
                           then pi / &2
                           else acs ((f x dot g x) / (norm (f x) * norm (g x)))))
                     x)
                x [sufficient24] by SIMP_TAC [CX_ACS; NORM_CAUCHY_SCHWARZ_DIV];
      qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] EVENTUALLY_MONO), sufficient24;
      eventually
      (\x.
           (\x. cacs (Cx ((f x dot g x) / (norm (f x) * norm (g x))))) x =
           (\x.
                Cx
                (if f x = vec 0 \/ g x = vec 0
                 then pi / &2
                 else acs ((f x dot g x) / (norm (f x) * norm (g x)))))
           x)
      (at x within s) [sufficient12] by SUBGOAL_THEN
        `eventually (\y. ~((f:real^M->real^N) y = vec 0) /\
                             ~((g:real^M->real^N) y = vec 0))
                        (at x within s)`
        MP_TAC, hyp, case_hyp2, first2, second2;
      ((\x. cacs (Cx ((f x dot g x) / (norm (f x) * norm (g x))))) -->
       cacs (Cx ((f x dot g x) / (norm (f x) * norm (g x)))))
      (at x within s)
      ==> ((\x.
                Cx
                (if f x = vec 0 \/ g x = vec 0
                 then pi / &2
                 else acs ((f x dot g x) / (norm (f x) * norm (g x))))) -->
           cacs (Cx ((f x dot g x) / (norm (f x) * norm (g x)))))
          (at x within s) [sufficient11] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] LIM_TRANSFORM_EVENTUALLY), sufficient12;
    qed by ASM_SIMP_TAC [CONTINUOUS_WITHIN; CX_ACS; o_DEF; NORM_CAUCHY_SCHWARZ_DIV], hyp, case_hyp2, sufficient11;
    (\x.
         Cx
         (if f x = vec 0 \/ g x = vec 0
          then pi / &2
          else acs ((f x dot g x) / (norm (f x) * norm (g x))))) continuous
    at x within s [sufficient] by SUBGOAL_THEN
      `(cacs o (\x. Cx(((f x:real^N) dot g x) / (norm(f x) * norm(g x)))))
        continuous (at (x:real^M) within s)`
      MP_TAC, hyp, case_hyp2, first, second;
  qed by ASM_SIMP_TAC [CONTINUOUS_TRIVIAL_LIMIT; vector_angle], hyp, case_hyp2, sufficient;
end;
|miz}));;

let CONTINUOUS_AT_CX_VECTOR_ANGLE = Miz3_inline.prove
 (`!c x:real^N. ~(x = vec 0) ==> (Cx o vector_angle c) continuous (at x)`,
  ("@binding:Multivariate/geom.ml:262:4:CONTINUOUS_AT_CX_VECTOR_ANGLE:0", {miz|!(c:real^N) x. (~(x = vec 0) ==> Cx o vector_angle c continuous at x)
proof
  let c x be real^N;
  assume ~(x = vec 0) [hyp];
  (\x.
       Cx
       (if c = vec 0 \/ x = vec 0
        then pi / &2
        else acs ((c dot x) / (norm c * norm x)))) continuous
  at x [sufficient]
  proof
    cases;
    suppose c = vec 0 [case_hyp];
    qed by ASM_REWRITE_TAC [CONTINUOUS_CONST], case_hyp;
    suppose ~(c = vec 0) [case_hyp2];
      (forall x'.
           dist (x',x) < norm x
           ==> cacs (Cx ((c dot x') / (norm c * norm x'))) =
               Cx
               (if x' = vec 0
                then pi / &2
                else acs ((c dot x') / (norm c * norm x')))) /\
      (\x. cacs (Cx ((c dot x) / (norm c * norm x)))) continuous at x [sufficient5]
      proof
        thus forall x'.
            dist (x',x) < norm x
            ==> cacs (Cx ((c dot x') / (norm c * norm x'))) =
                Cx
                (if x' = vec 0
                 then pi / &2
                 else acs ((c dot x') / (norm c * norm x')))
        proof
          now [sufficient14]
            let z be real^N;
            thus dist (z,x) < norm x
            ==> cacs (Cx ((c dot z) / (norm c * norm z))) =
                Cx
                (if z = vec 0 then pi / &2 else acs ((c dot z) / (norm c * norm z)))
            proof
              assume dist (z,x) < norm x [hyp2];
              cases;
              suppose z = vec 0 [case_hyp3];
                cacs (Cx ((c dot z) / (norm c * norm z))) = Cx (pi / &2) [reduced] by ASM_MESON_TAC [NORM_ARITH `~(dist(vec 0,x) < norm x)`], hyp, case_hyp2, hyp2, case_hyp3;
              qed by REWRITE_TAC, case_hyp3, reduced;
              suppose ~(z = vec 0) [case_hyp4];
                abs ((c dot z) / (norm c * norm z)) <= &1 [sufficient15] by REWRITE_TAC [NORM_CAUCHY_SCHWARZ_DIV];
                cacs (Cx ((c dot z) / (norm c * norm z))) =
                Cx (acs ((c dot z) / (norm c * norm z))) [reduced2] by MATCH_MP_TAC (GSYM CX_ACS), sufficient15;
              qed by REWRITE_TAC, case_hyp4, reduced2;
            end;
          end;
        qed by X_GEN_TAC `z:real^N`, hyp, case_hyp2, sufficient14;
        thus (\x. cacs (Cx ((c dot x) / (norm c * norm x)))) continuous at x
        proof
          (\x. Cx ((c dot x) / (norm c * norm x))) continuous
          at x within (:real^N) /\
          cacs continuous
          at (Cx ((c dot x) / (norm c * norm x))) within
          IMAGE (\x. Cx ((c dot x) / (norm c * norm x))) (:real^N) [sufficient7]
          proof
            thus (\x. Cx ((c dot x) / (norm c * norm x))) continuous
            at x within (:real^N)
            proof
              (\x. Cx (c dot x)) continuous at x /\
              (\x. Cx (norm c) * Cx (norm x)) continuous at x [sufficient13] by SIMP_TAC
                [CONTINUOUS_COMPLEX_MUL;
                CONTINUOUS_CONST;
                CONTINUOUS_AT_CX_NORM;
                CONTINUOUS_AT_CX_DOT];
              (\x. Cx (c dot x)) continuous at x /\
              (\x. Cx (norm c) * Cx (norm x)) continuous at x /\
              ~(Cx (norm c) * Cx (norm (netlimit (at x))) = Cx (&0)) [sufficient12] by ASM_REWRITE_TAC [NETLIMIT_AT; COMPLEX_ENTIRE; CX_INJ; NORM_EQ_0], hyp, case_hyp2, sufficient13;
              (\x. Cx (c dot x) / (Cx (norm c) * Cx (norm x))) continuous at x [sufficient11] by MATCH_MP_TAC CONTINUOUS_COMPLEX_DIV, sufficient12;
              (\x. Cx (c dot x) / (Cx (norm c) * Cx (norm x))) continuous
              at x within (:real^N) [sufficient10] by REWRITE_TAC [WITHIN_UNIV], sufficient11;
            qed by REWRITE_TAC [CX_DIV; CX_MUL], sufficient10;
            thus cacs continuous
            at (Cx ((c dot x) / (norm c * norm x))) within
            IMAGE (\x. Cx ((c dot x) / (norm c * norm x))) (:real^N)
            proof
              exists s.
                  cacs continuous at (Cx ((c dot x) / (norm c * norm x))) within s /\
                  IMAGE (\x. Cx ((c dot x) / (norm c * norm x))) (:real^N) SUBSET s [sufficient8]
              proof
                take {z | real z /\ abs (Re z) <= &1};
                IMAGE (\x. Cx ((c dot x) / (norm c * norm x))) (:real^N) SUBSET
                {z | real z /\ abs (Re z) <= &1} [sufficient9] by REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_ELIM_THM; REAL_CX; RE_CX; NORM_CAUCHY_SCHWARZ_DIV];
              qed by REWRITE_TAC [CONTINUOUS_WITHIN_CACS_REAL], sufficient9;
            qed by MATCH_MP_TAC CONTINUOUS_WITHIN_SUBSET, sufficient8;
          end;
          (\x. cacs (Cx ((c dot x) / (norm c * norm x)))) continuous
          at x within (:real^N) [sufficient6] by MATCH_MP_TAC (REWRITE_RULE [o_DEF] CONTINUOUS_WITHIN_COMPOSE), sufficient7;
        qed by ONCE_REWRITE_TAC [GSYM WITHIN_UNIV], sufficient6;
      end;
      &0 < norm x /\
      (forall x'.
           dist (x',x) < norm x
           ==> (\x. cacs (Cx ((c dot x) / (norm c * norm x)))) x' =
               (\x.
                    Cx
                    (if x = vec 0
                     then pi / &2
                     else acs ((c dot x) / (norm c * norm x))))
               x') /\
      (\x. cacs (Cx ((c dot x) / (norm c * norm x)))) continuous at x [sufficient4] by ASM_REWRITE_TAC [NORM_POS_LT], hyp, case_hyp2, sufficient5;
      exists f d.
          &0 < d /\
          (forall x'.
               dist (x',x) < d
               ==> f x' =
                   (\x.
                        Cx
                        (if x = vec 0
                         then pi / &2
                         else acs ((c dot x) / (norm c * norm x))))
                   x') /\
          f continuous at x [sufficient3] by MAP_EVERY EXISTS_TAC
        [`\x:real^N. cacs(Cx((c dot x) / (norm c * norm x)))`;
        `norm(x:real^N)`], hyp, case_hyp2, sufficient4;
      (\x.
           Cx
           (if x = vec 0
            then pi / &2
            else acs ((c dot x) / (norm c * norm x)))) continuous
      at x [sufficient2] by MATCH_MP_TAC CONTINUOUS_TRANSFORM_AT, sufficient3;
    qed by ASM_REWRITE_TAC [CONTINUOUS_CONST], hyp, case_hyp2, sufficient2;
  end;
qed by REWRITE_TAC [o_DEF; vector_angle], sufficient;
|miz}));;

let CONTINUOUS_WITHIN_CX_VECTOR_ANGLE = Miz3_inline.prove
 (`!c x:real^N s.
     ~(x = vec 0) ==> (Cx o vector_angle c) continuous (at x within s)`,
  ("@binding:Multivariate/geom.ml:288:4:CONTINUOUS_WITHIN_CX_VECTOR_ANGLE:0", {miz|!(c:real^N) x s. (~(x = vec 0) ==> Cx o vector_angle c continuous at x within s) by SIMP_TAC [CONTINUOUS_AT_WITHIN; CONTINUOUS_AT_CX_VECTOR_ANGLE];
|miz}));;

let REAL_CONTINUOUS_AT_VECTOR_ANGLE = Miz3_inline.prove
 (`!c x:real^N. ~(x = vec 0) ==> (vector_angle c) real_continuous (at x)`,
  ("@binding:Multivariate/geom.ml:293:4:REAL_CONTINUOUS_AT_VECTOR_ANGLE:0", {miz|!(c:real^N) x. (~(x = vec 0) ==> vector_angle c real_continuous at x) by REWRITE_TAC [REAL_CONTINUOUS_CONTINUOUS; CONTINUOUS_AT_CX_VECTOR_ANGLE];
|miz}));;

let REAL_CONTINUOUS_WITHIN_VECTOR_ANGLE = Miz3_inline.prove
 (`!c s x:real^N. ~(x = vec 0)
                  ==> (vector_angle c) real_continuous (at x within s)`,
  ("@binding:Multivariate/geom.ml:297:4:REAL_CONTINUOUS_WITHIN_VECTOR_ANGLE:0", {miz|!(c:real^N) s x. (~(x = vec 0) ==> vector_angle c real_continuous at x within s) by REWRITE_TAC [REAL_CONTINUOUS_CONTINUOUS; CONTINUOUS_WITHIN_CX_VECTOR_ANGLE];
|miz}));;

let CONTINUOUS_ON_CX_VECTOR_ANGLE = Miz3_inline.prove
 (`!s. ~(vec 0 IN s) ==> (Cx o vector_angle c) continuous_on s`,
  ("@binding:Multivariate/geom.ml:302:4:CONTINUOUS_ON_CX_VECTOR_ANGLE:0", {miz|parameter c be real^?1829105;
forall s. ~(vec 0 IN s) ==> Cx o vector_angle c continuous_on s
proof
  let s be real^?1829105->bool;
  assume ~(vec 0 IN s) [hyp];
qed by (REWRITE_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN ASM_MESON_TAC [CONTINUOUS_WITHIN_CX_VECTOR_ANGLE]), hyp;
|miz}));;

let VECTOR_ANGLE_EQ = Miz3_inline.prove
 (`!u v x y. ~(u = vec 0) /\  ~(v = vec 0) /\ ~(x = vec 0) /\ ~(y = vec 0)
             ==> (vector_angle u v = vector_angle x y <=>
                        (x dot y) * norm(u) * norm(v) =
                        (u dot v) * norm(x) * norm(y))`,
  ("@binding:Multivariate/geom.ml:307:4:VECTOR_ANGLE_EQ:0", {miz|!(u:real^?1829206) v (x:real^?1829220) y. (~(u = vec 0) /\ ~(v = vec 0) /\ ~(x = vec 0) /\ ~(y = vec 0)
==> (vector_angle u v = vector_angle x y <=>
     (x dot y) * norm u * norm v = (u dot v) * norm x * norm y))
proof
  forall (u :real^?1829206) v (x :real^?1829220) y.
      ~((u :real^?1829206) = vec 0) /\
      ~(v = vec 0) /\
      ~((x :real^?1829220) = vec 0) /\
      ~(y = vec 0)
      ==> (acs
           (((u :real^?1829206) dot v) /
            (norm (u :real^?1829206) * norm v)) =
           acs
           (((x :real^?1829220) dot y) /
            (norm (x :real^?1829220) * norm y)) <=>
           ((x :real^?1829220) dot y) /
           (norm (x :real^?1829220) * norm y) =
           ((u :real^?1829206) dot v) /
           (norm (u :real^?1829206) * norm v)) [sufficient]
  proof
    let u v be real^?1829206;
    let x y be real^?1829220;
    assume ~(u = vec 0) /\ ~(v = vec 0) /\ ~(x = vec 0) /\ ~(y = vec 0) [hyp];
    acs ((u dot v) / (norm u * norm v)) =
    acs ((x dot y) / (norm x * norm y))
    ==> (x dot y) / (norm x * norm y) = (u dot v) / (norm u * norm v) [forward] by (DISCH_THEN ((o) MP_TAC (AP_TERM `cos`)) THEN SIMP_TAC [COS_ACS; NORM_CAUCHY_SCHWARZ_DIV; REAL_BOUNDS_LE]), hyp;
    (x dot y) / (norm x * norm y) = (u dot v) / (norm u * norm v)
    ==> acs ((u dot v) / (norm u * norm v)) =
        acs ((x dot y) / (norm x * norm y)) [backward] by SIMP_TAC [];
  qed by EQ_TAC, forward, backward;
qed by SIMP_TAC
  [vector_angle;
  NORM_EQ_0;
  REAL_FIELD
    `~(u = &0) /\ ~(v = &0) /\ ~(x = &0) /\ ~(y = &0)
    ==> (a * u * v = b * x * y <=> a / (x * y) = b / (u * v))`], sufficient;
|miz}));;

let COS_VECTOR_ANGLE_EQ = Miz3_inline.prove
 (`!u v x y.
        cos(vector_angle u v) = cos(vector_angle x y) <=>
        vector_angle u v = vector_angle x y`,
  ("@binding:Multivariate/geom.ml:319:4:COS_VECTOR_ANGLE_EQ:0", {miz|!(u:real^?1829294) v (x:real^?1829298) y. (cos (vector_angle u v) = cos (vector_angle x y) <=>
vector_angle u v = vector_angle x y) by MESON_TAC [ACS_COS; VECTOR_ANGLE_RANGE];
|miz}));;

let COLLINEAR_VECTOR_ANGLE = Miz3_inline.prove
 (`!x y. ~(x = vec 0) /\ ~(y = vec 0)
         ==> (collinear {vec 0,x,y} <=>
                vector_angle x y = &0 \/ vector_angle x y = pi)`,
  ("@binding:Multivariate/geom.ml:325:4:COLLINEAR_VECTOR_ANGLE:0", {miz|!(x:real^?1829332) y. (~(x = vec 0) /\ ~(y = vec 0)
==> (collinear {vec 0, x, y} <=>
     vector_angle x y = &0 \/ vector_angle x y = pi))
proof
  forall (x :real^?1829332) y.
      ~((x :real^?1829332) = vec 0) /\ ~(y = vec 0)
      ==> (norm (x :real^?1829332) % y = norm y % (x :real^?1829332) \/
           norm (x :real^?1829332) % y = --norm y % (x :real^?1829332) <=>
           ~((x :real^?1829332) = vec 0) /\
           ~(y = vec 0) /\
           norm (x :real^?1829332) % y = norm y % (x :real^?1829332) \/
           ~((x :real^?1829332) = vec 0) /\
           ~(y = vec 0) /\
           norm (x :real^?1829332) % y + norm y % (x :real^?1829332) =
           vec 0) [sufficient]
  proof
    let x y be real^?1829332;
    assume ~(x = vec 0) /\ ~(y = vec 0) [hyp];
    norm x % y = norm y % x <=> norm x % y = norm y % x [first] by VECTOR_ARITH_TAC, hyp;
    norm x % y = --norm y % x <=> norm x % y + norm y % x = vec 0 [second] by VECTOR_ARITH_TAC, hyp;
    norm x % y = norm y % x \/ norm x % y = --norm y % x <=>
    norm x % y = norm y % x \/ norm x % y + norm y % x = vec 0 [sufficient2] by BINOP_TAC, hyp, first, second;
  qed by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by REWRITE_TAC
  [GSYM NORM_CAUCHY_SCHWARZ_EQUAL;
  NORM_CAUCHY_SCHWARZ_ABS_EQ;
  VECTOR_ANGLE_EQ_0;
  VECTOR_ANGLE_EQ_PI], sufficient;
|miz}));;

let COLLINEAR_SIN_VECTOR_ANGLE = Miz3_inline.prove
 (`!x y. ~(x = vec 0) /\ ~(y = vec 0)
         ==> (collinear {vec 0,x,y} <=> sin(vector_angle x y) = &0)`,
  ("@binding:Multivariate/geom.ml:334:4:COLLINEAR_SIN_VECTOR_ANGLE:0", {miz|!(x:real^?1829389) y. (~(x = vec 0) /\ ~(y = vec 0)
==> (collinear {vec 0, x, y} <=> sin (vector_angle x y) = &0)) by REWRITE_TAC [SIN_VECTOR_ANGLE_EQ_0; COLLINEAR_VECTOR_ANGLE];
|miz}));;

let COLLINEAR_SIN_VECTOR_ANGLE_IMP = Miz3_inline.prove
 (`!x y. sin(vector_angle x y) = &0
         ==> ~(x = vec 0) /\ ~(y = vec 0) /\ collinear {vec 0,x,y}`,
  ("@binding:Multivariate/geom.ml:339:4:COLLINEAR_SIN_VECTOR_ANGLE_IMP:0", {miz|!(x:real^?1829450) (y:real^?1829450).
    (sin:real->real)
    ((vector_angle:real^?1829450->real^?1829450->real)
     (x:real^?1829450)
    (y:real^?1829450)) =
    (real_of_num:num->real)0
    ==> ~((x:real^?1829450) = (vec:num->real^?1829450) 0) /\
        ~((y:real^?1829450) = (vec:num->real^?1829450) 0) /\
        (collinear:(real^?1829450->bool)->bool)
        {(vec:num->real^?1829450) 0, (x:real^?1829450),
         (y:real^?1829450)} [1] by MESON_TAC
  [COLLINEAR_SIN_VECTOR_ANGLE;
  SIN_VECTOR_ANGLE_EQ_0;
  VECTOR_ANGLE_EQ_0_DIST;
  VECTOR_ANGLE_EQ_PI_DIST];
|miz}));;

let VECTOR_ANGLE_EQ_0_RIGHT = Miz3_inline.prove
 (`!x y z:real^N. vector_angle x y = &0
                  ==> (vector_angle x z = vector_angle y z)`,
  ("@binding:Multivariate/geom.ml:345:4:VECTOR_ANGLE_EQ_0_RIGHT:0", {miz|!(x:real^N) y z. (vector_angle x y = &0 ==> vector_angle x z = vector_angle y z)
proof
  forall (x :real^N) y z.
      ~((x :real^N) = vec 0) /\
      ~(y = vec 0) /\
      norm (x :real^N) % y = norm y % (x :real^N)
      ==> vector_angle (x :real^N) z = vector_angle y z [sufficient]
  proof
    let x y z be real^N;
    assume ~(x = vec 0) /\ ~(y = vec 0) /\ norm x % y = norm y % x [hyp];
    exists y'. vector_angle x z = y' /\ y' = vector_angle y z [sufficient2]
    proof
      take vector_angle (norm x % y) z;
      thus vector_angle x z = vector_angle (norm x % y) z by (ASM_REWRITE_TAC [] THEN ASM_REWRITE_TAC [VECTOR_ANGLE_LMUL; NORM_EQ_0; NORM_POS_LE]), hyp;
      thus vector_angle (norm x % y) z = vector_angle y z by (REWRITE_TAC [VECTOR_ANGLE_LMUL] THEN ASM_REWRITE_TAC [NORM_EQ_0; NORM_POS_LE]), hyp;
    end;
  qed by MATCH_MP_TAC EQ_TRANS, sufficient2;
qed by REWRITE_TAC [VECTOR_ANGLE_EQ_0], sufficient;
|miz}));;

let VECTOR_ANGLE_EQ_0_LEFT = Miz3_inline.prove
 (`!x y z:real^N. vector_angle x y = &0
                  ==> (vector_angle z x = vector_angle z y)`,
  ("@binding:Multivariate/geom.ml:356:4:VECTOR_ANGLE_EQ_0_LEFT:0", {miz|!(x:real^N) y z. (vector_angle x y = &0 ==> vector_angle z x = vector_angle z y) by MESON_TAC [VECTOR_ANGLE_EQ_0_RIGHT; VECTOR_ANGLE_SYM];
|miz}));;

let VECTOR_ANGLE_EQ_PI_RIGHT = Miz3_inline.prove
 (`!x y z:real^N. vector_angle x y = pi
                  ==> (vector_angle x z = pi - vector_angle y z)`,
  ("@binding:Multivariate/geom.ml:361:4:VECTOR_ANGLE_EQ_PI_RIGHT:0", {miz|!(x:real^N) y z. (vector_angle x y = pi ==> vector_angle x z = pi - vector_angle y z)
proof
  let x y z be real^N;
  assume vector_angle x y = pi [hyp];
  (vector_angle (--x) y = &0 ==> vector_angle (--x) z = vector_angle y z)
  ==> vector_angle x z = pi - vector_angle y z [sufficient] by (ASM_REWRITE_TAC [VECTOR_ANGLE_LNEG] THEN REAL_ARITH_TAC), hyp;
qed by MP_TAC
  (ISPECL
     [`--x:real^N`; `y:real^N`; `z:real^N`]
     VECTOR_ANGLE_EQ_0_RIGHT), hyp, sufficient;
|miz}));;

let VECTOR_ANGLE_EQ_PI_LEFT = Miz3_inline.prove
 (`!x y z:real^N. vector_angle x y = pi
                  ==> (vector_angle z x = pi - vector_angle z y)`,
  ("@binding:Multivariate/geom.ml:369:4:VECTOR_ANGLE_EQ_PI_LEFT:0", {miz|!(x:real^N) y z. (vector_angle x y = pi ==> vector_angle z x = pi - vector_angle z y) by MESON_TAC [VECTOR_ANGLE_EQ_PI_RIGHT; VECTOR_ANGLE_SYM];
|miz}));;

let COS_VECTOR_ANGLE = Miz3_inline.prove
 (`!x y:real^N.
        cos(vector_angle x y) = if x = vec 0 \/ y = vec 0 then &0
                                else (x dot y) / (norm x * norm y)`,
  ("@binding:Multivariate/geom.ml:374:4:COS_VECTOR_ANGLE:0", {miz|!(x:real^N) y. (cos (vector_angle x y) =
(if x = vec 0 \/ y = vec 0 then &0 else (x dot y) / (norm x * norm y)))
proof
  let x y be real^N;
  cases;
  suppose x = vec 0 [case_hyp];
  qed by ASM_REWRITE_TAC [vector_angle; COS_PI2], case_hyp;
  suppose ~(x = vec 0) [case_hyp2];
    cases;
    suppose y = vec 0 [case_hyp3];
    qed by ASM_REWRITE_TAC [vector_angle; COS_PI2], case_hyp3;
    suppose ~(y = vec 0) [case_hyp4];
    qed by (ASM_SIMP_TAC [REAL_EQ_RDIV_EQ; REAL_LT_MUL; NORM_POS_LT; VECTOR_ANGLE] THEN REAL_ARITH_TAC), case_hyp2, case_hyp4;
  end;
end;
|miz}));;

let SIN_VECTOR_ANGLE = Miz3_inline.prove
 (`!x y:real^N.
        sin(vector_angle x y) =
            if x = vec 0 \/ y = vec 0 then &1
            else sqrt(&1 - ((x dot y) / (norm x * norm y)) pow 2)`,
  ("@binding:Multivariate/geom.ml:386:4:SIN_VECTOR_ANGLE:0", {miz|!(x:real^N) y. (sin (vector_angle x y) =
(if x = vec 0 \/ y = vec 0
 then &1
 else sqrt (&1 - ((x dot y) / (norm x * norm y)) pow 2)))
proof
  forall (x :real^N) y.
      sqrt
      (&1 -
       (if (x :real^N) = vec 0 \/ y = vec 0
        then &0
        else ((x :real^N) dot y) / (norm (x :real^N) * norm y)) pow
       2) =
      (if (x :real^N) = vec 0 \/ y = vec 0
       then &1
       else sqrt
            (&1 -
             (((x :real^N) dot y) / (norm (x :real^N) * norm y)) pow 2)) [sufficient]
  proof
    let x y be real^N;
    cases;
    suppose x = vec 0 \/ y = vec 0 [case_hyp];
      sqrt (&1 - &0 pow 2) = &1 [sufficient2] by (CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC [SQRT_1]), case_hyp;
      sqrt (&1 - &0 pow 2) =
      (if true then &1 else sqrt (&1 - ((x dot y) / (norm x * norm y)) pow 2)) [reduced] by ASM_REWRITE_TAC [], case_hyp, sufficient2;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~(x = vec 0 \/ y = vec 0) [case_hyp2];
    qed by REWRITE_TAC, case_hyp2;
  end;
qed by SIMP_TAC [SIN_COS_SQRT; SIN_VECTOR_ANGLE_POS; COS_VECTOR_ANGLE], sufficient;
|miz}));;

let SIN_SQUARED_VECTOR_ANGLE = Miz3_inline.prove
 (`!x y:real^N.
        sin(vector_angle x y) pow 2 =
            if x = vec 0 \/ y = vec 0 then &1
            else &1 - ((x dot y) / (norm x * norm y)) pow 2`,
  ("@binding:Multivariate/geom.ml:395:4:SIN_SQUARED_VECTOR_ANGLE:0", {miz|!(x:real^N) y. (sin (vector_angle x y) pow 2 =
(if x = vec 0 \/ y = vec 0
 then &1
 else &1 - ((x dot y) / (norm x * norm y)) pow 2))
proof
  let x y be real^N;
  &1 - cos (vector_angle x y) pow 2 =
  (if x = vec 0 \/ y = vec 0
   then &1
   else &1 - ((x dot y) / (norm x * norm y)) pow 2) [sufficient] by (REWRITE_TAC [COS_VECTOR_ANGLE] THEN REAL_ARITH_TAC);
qed by REWRITE_TAC
  [REWRITE_RULE [REAL_ARITH `s + c = &1 <=> s = &1 - c`]
     SIN_CIRCLE], sufficient;
|miz}));;

let VECTOR_ANGLE_COMPLEX_LMUL = Miz3_inline.prove
 (`!a. ~(a = Cx(&0))
       ==> vector_angle (a * x) (a * y) = vector_angle x y`,
  ("@binding:Multivariate/geom.ml:404:4:VECTOR_ANGLE_COMPLEX_LMUL:0", {miz|parameter x y be real^2;
forall a.
    ~(a = Cx (&0)) ==> vector_angle (a * x) (a * y) = vector_angle x y
proof
  let a be real^2;
  assume ~(a = Cx (&0)) [hyp];
  cases;
  suppose x = Cx (&0) [case_hyp];
  qed by ASM_REWRITE_TAC [COMPLEX_MUL_RZERO; vector_angle; COMPLEX_VEC_0], case_hyp;
  suppose ~(x = Cx (&0)) [case_hyp2];
    cases;
    suppose y = Cx (&0) [case_hyp3];
    qed by ASM_REWRITE_TAC [COMPLEX_MUL_RZERO; vector_angle; COMPLEX_VEC_0], case_hyp3;
    suppose ~(y = Cx (&0)) [case_hyp4];
      (a dot a) * (x dot y) = (a * x) dot (a * y) [sufficient6] by (REWRITE_TAC [DOT_2; complex_mul; GSYM RE_DEF; GSYM IM_DEF; RE; IM] THEN REAL_ARITH_TAC), hyp, case_hyp2, case_hyp4;
      norm a pow 2 * (x dot y) = (a * x) dot (a * y) [sufficient5] by REWRITE_TAC [NORM_POW_2], sufficient6;
      (x dot y) * (norm a * norm x) * norm a * norm y =
      ((a * x) dot (a * y)) * norm x * norm y [sufficient4] by MATCH_MP_TAC
        (REAL_RING
           `a pow 2 * xy:real = d ==> xy * (a * x) * (a * y) = d * x * y`), sufficient5;
      (x dot y) * norm (a * x) * norm (a * y) =
      ((a * x) dot (a * y)) * norm x * norm y [sufficient3] by REWRITE_TAC [COMPLEX_NORM_MUL], sufficient4;
      (vector_angle (a * x) (a * y) = vector_angle x y <=>
       (x dot y) * norm (a * x) * norm (a * y) =
       ((a * x) dot (a * y)) * norm x * norm y)
      ==> vector_angle (a * x) (a * y) = vector_angle x y [sufficient2] by DISCH_THEN SUBST1_TAC, hyp, case_hyp2, case_hyp4, sufficient3;
      (~(a * x = vec 0) /\ ~(a * y = vec 0) /\ ~(x = vec 0) /\ ~(y = vec 0)
       ==> (vector_angle (a * x) (a * y) = vector_angle x y <=>
            (x dot y) * norm (a * x) * norm (a * y) =
            ((a * x) dot (a * y)) * norm x * norm y))
      ==> vector_angle (a * x) (a * y) = vector_angle x y [sufficient] by ASM_REWRITE_TAC [COMPLEX_VEC_0; COMPLEX_ENTIRE], hyp, case_hyp2, case_hyp4, sufficient2;
    qed by MP_TAC
      (ISPECL
         [`a * x:complex`;
         `a * y:complex`;
         `x:complex`;
         `y:complex`] VECTOR_ANGLE_EQ), hyp, case_hyp2, case_hyp4, sufficient;
  end;
end;
|miz}));;

let VECTOR_ANGLE_1 = Miz3_inline.prove
 (`!x. vector_angle x (Cx(&1)) = acs(Re x / norm x)`,
  ("@binding:Multivariate/geom.ml:425:4:VECTOR_ANGLE_1:0", {miz|forall x. vector_angle x (Cx (&1)) = acs (Re x / norm x)
proof
  let x be real^2;
  (if x = Cx (&0)
   then pi / &2
   else acs ((x dot Cx (&1)) / (norm x * norm (Cx (&1))))) =
  acs (Re x / norm x) [sufficient]
  proof
    cases;
    suppose x = Cx (&0) [case_hyp];
    qed by ASM_REWRITE_TAC [real_div; RE_CX; ACS_0; REAL_MUL_LZERO], case_hyp;
    suppose ~(x = Cx (&0)) [case_hyp2];
      acs ((Re x * &1 + Im x * &0) / norm x) = acs (Re x / norm x) [sufficient3] by (AP_TERM_TAC THEN REAL_ARITH_TAC), case_hyp2;
      acs ((x dot Cx (&1)) / norm x) = acs (Re x / norm x) [sufficient2] by REWRITE_TAC [DOT_2; GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX], sufficient3;
      acs ((x dot Cx (&1)) / (norm x * norm (Cx (&1)))) = acs (Re x / norm x) [reduced] by REWRITE_TAC [COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_MUL_RID], sufficient2;
    qed by REWRITE_TAC, case_hyp2, reduced;
  end;
qed by SIMP_TAC [vector_angle; COMPLEX_VEC_0; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ], sufficient;
|miz}));;

let ARG_EQ_VECTOR_ANGLE_1 = Miz3_inline.prove
 (`!z. ~(z = Cx(&0)) /\ &0 <= Im z ==> Arg z = vector_angle z (Cx(&1))`,
  ("@binding:Multivariate/geom.ml:435:4:ARG_EQ_VECTOR_ANGLE_1:0", {miz|forall z.
    ~(z = Cx (&0)) /\ &0 <= Im z ==> Arg z = vector_angle z (Cx (&1))
proof
  let z be real^2;
  assume ~(z = Cx (&0)) /\ &0 <= Im z [hyp];
  &0 <= Arg z /\ Arg z <= pi [sufficient7] by ASM_REWRITE_TAC [ARG; ARG_LE_PI], hyp;
  acs (cos (Arg z)) = Arg z [sufficient6] by MATCH_MP_TAC ACS_COS, sufficient7;
  Arg z = acs (cos (Arg z)) [sufficient5] by CONV_TAC SYM_CONV, hyp, sufficient6;
  Arg z = acs ((norm z * cos (Arg z)) / norm z) [sufficient4] by ASM_SIMP_TAC
    [COMPLEX_NORM_ZERO;
    REAL_FIELD `~(z = &0) ==> (z * x) / z = x`], hyp, sufficient5;
  Arg z = acs ((norm z * exp (&0 * Arg z) * cos (Arg z)) / norm z) [sufficient3] by REWRITE_TAC [REAL_MUL_LZERO; REAL_EXP_0; REAL_MUL_LID], sufficient4;
  Arg z = acs (Re (Cx (norm z) * cexp (ii * Cx (Arg z))) / norm z) [sufficient2] by REWRITE_TAC [RE_MUL_CX; RE_CEXP; RE_II; IM_MUL_II; IM_CX; RE_CX], sufficient3;
  Arg z = acs (Re z / norm z) [sufficient] by GEN_REWRITE_TAC ((o) ((o) ((o) RAND_CONV RAND_CONV) LAND_CONV) RAND_CONV)
    [ARG], hyp, sufficient2;
qed by REWRITE_TAC [VECTOR_ANGLE_1], sufficient;
|miz}));;

let VECTOR_ANGLE_ARG = Miz3_inline.prove
 (`!w z. ~(w = Cx(&0)) /\ ~(z = Cx(&0))
         ==> vector_angle w z = if &0 <= Im(z / w) then Arg(z / w)
                                else &2 * pi - Arg(z / w)`,
  ("@binding:Multivariate/geom.ml:446:4:VECTOR_ANGLE_ARG:0", {miz|!(w:real^2) (z:real^2).
    ~((w:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0)) /\
    ~((z:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0))
    ==> (vector_angle:real^2->real^2->real) (w:real^2) (z:real^2) =
        (if (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((Im:real^2->real)
            ((complex_div:real^2->real^2->real^2) (z:real^2)
            (w:real^2)))
         then (Arg:real^2->real)
              ((complex_div:real^2->real^2->real^2) (z:real^2)
              (w:real^2))
         else (real_sub:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              (pi:real))
              ((Arg:real^2->real)
              ((complex_div:real^2->real^2->real^2) (z:real^2)
              (w:real^2)))) [1]
proof
  !(z:real^2) (w:real^2).
      ~((z:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0))
      ==> ~((w:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0))
      ==> (vector_angle:real^2->real^2->real) (w:real^2) (z:real^2) =
          (if (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((Im:real^2->real)
              ((complex_div:real^2->real^2->real^2) (z:real^2)
              (w:real^2)))
           then (Arg:real^2->real)
                ((complex_div:real^2->real^2->real^2) (z:real^2)
                (w:real^2))
           else (real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                (pi:real))
                ((Arg:real^2->real)
                ((complex_div:real^2->real^2->real^2) (z:real^2)
                (w:real^2)))) [2]
  proof
    let z w be real^2;
    assume ~((z:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0)) [3];
    assume ~((w:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0)) [4];
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((Im:real^2->real)
    ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)))
    ==> (vector_angle:real^2->real^2->real) (w:real^2) (z:real^2) =
    (Arg:real^2->real)
    ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)) [5]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((Im:real^2->real)
             ((complex_div:real^2->real^2->real^2) (z:real^2)
             (w:real^2))) [6];
      ~((w:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0))
      ==> ~((z:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0))
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((Im:real^2->real)
          ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)))
      ==> (z:real^2) =
          (complex_mul:real^2->real^2->real^2) (w:real^2)
          ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)) /\
          (w:real^2) =
          (complex_mul:real^2->real^2->real^2) (w:real^2)
          ((Cx:real->real^2) ((real_of_num:num->real)1)) [7]
        from CONV_TAC COMPLEX_FIELD;
      (z:real^2) =
      (complex_mul:real^2->real^2->real^2) (w:real^2)
      ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)) /\
      (w:real^2) =
      (complex_mul:real^2->real^2->real^2) (w:real^2)
      ((Cx:real->real^2) ((real_of_num:num->real)1)) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,3,6,7;
      ~((w:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0))
      ==> ~((z:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0))
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((Im:real^2->real)
          ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)))
      ==> ~((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2) =
            (Cx:real->real^2) ((real_of_num:num->real)0)) [9]
        from CONV_TAC COMPLEX_FIELD;
      ~((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2) =
        (Cx:real->real^2) ((real_of_num:num->real)0)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,3,6,9;
      ~((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2) =
        (Cx:real->real^2) ((real_of_num:num->real)0)) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((Im:real^2->real)
      ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2))) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,10;
      (Arg:real^2->real)
      ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)) =
      (vector_angle:real^2->real^2->real)
      ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2))
      ((Cx:real->real^2) ((real_of_num:num->real)1)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC ARG_EQ_VECTOR_ANGLE_1),4,3,6,11;
      (vector_angle:real^2->real^2->real)
      ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2))
      ((Cx:real->real^2) ((real_of_num:num->real)1)) =
      (Arg:real^2->real)
      ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC SYM_CONV),4,3,6,12;
      (vector_angle:real^2->real^2->real)
      ((Cx:real->real^2) ((real_of_num:num->real)1))
      ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)) =
      (Arg:real^2->real)
      ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [VECTOR_ANGLE_SYM]),4,3,6,13;
      (vector_angle:real^2->real^2->real)
      ((complex_mul:real^2->real^2->real^2) (w:real^2)
      ((Cx:real->real^2) ((real_of_num:num->real)1)))
      ((complex_mul:real^2->real^2->real^2) (w:real^2)
      ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2))) =
      (Arg:real^2->real)
      ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [VECTOR_ANGLE_COMPLEX_LMUL]),4,3,6,14;
      (z:real^2) =
      (complex_mul:real^2->real^2->real^2) (w:real^2)
      ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)) /\
      (w:real^2) =
      (complex_mul:real^2->real^2->real^2) (w:real^2)
      ((Cx:real->real^2) ((real_of_num:num->real)1))
      ==> (vector_angle:real^2->real^2->real) (w:real^2) (z:real^2) =
          (Arg:real^2->real)
          ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [th])),4,3,6,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "z = w * (z / w) /\\ w = w * Cx(&1)") MP_TAC),4,3,6,8,16;
    ~(real_le:real->real->bool) ((real_of_num:num->real)0)
    ((Im:real^2->real)
    ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)))
    ==> (vector_angle:real^2->real^2->real) (w:real^2) (z:real^2) =
    (real_sub:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (pi:real))
    ((Arg:real^2->real)
    ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2))) [17]
    proof
      assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
              ((Im:real^2->real)
              ((complex_div:real^2->real^2->real^2) (z:real^2)
              (w:real^2))) [18];
      ~((w:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0))
      ==> ~((z:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0))
      ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
           ((Im:real^2->real)
           ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)))
      ==> (w:real^2) =
          (complex_mul:real^2->real^2->real^2) (z:real^2)
          ((complex_div:real^2->real^2->real^2) (w:real^2) (z:real^2)) /\
          (z:real^2) =
          (complex_mul:real^2->real^2->real^2) (z:real^2)
          ((Cx:real->real^2) ((real_of_num:num->real)1)) [19]
        from CONV_TAC COMPLEX_FIELD;
      (w:real^2) =
      (complex_mul:real^2->real^2->real^2) (z:real^2)
      ((complex_div:real^2->real^2->real^2) (w:real^2) (z:real^2)) /\
      (z:real^2) =
      (complex_mul:real^2->real^2->real^2) (z:real^2)
      ((Cx:real->real^2) ((real_of_num:num->real)1)) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,3,18,19;
      ~((real:real^2->bool)
        ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((Re:real^2->real)
        ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)))) [21]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [real; REAL_LE_REFL]),4,3,18;
      ~((w:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0))
      ==> ~((z:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0))
      ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
           ((Im:real^2->real)
           ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)))
      ==> ~((complex_div:real^2->real^2->real^2) (w:real^2) (z:real^2) =
            (Cx:real->real^2) ((real_of_num:num->real)0)) [22]
        from CONV_TAC COMPLEX_FIELD;
      ~((complex_div:real^2->real^2->real^2) (w:real^2) (z:real^2) =
        (Cx:real->real^2) ((real_of_num:num->real)0)) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,3,18,22;
      (real_le:real->real->bool)
      ((Im:real^2->real)
      ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)))
      ((real_of_num:num->real)0) [24]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REAL_ARITH_TAC),4,3,18;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((Im:real^2->real)
      ((complex_inv:real^2->real^2)
      ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)))) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IM_COMPLEX_INV_GE_0]),4,3,18,24;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((Im:real^2->real)
      ((complex_div:real^2->real^2->real^2) (w:real^2) (z:real^2))) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM COMPLEX_INV_DIV]),4,3,18,25;
      ~((complex_div:real^2->real^2->real^2) (w:real^2) (z:real^2) =
        (Cx:real->real^2) ((real_of_num:num->real)0)) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((Im:real^2->real)
      ((complex_div:real^2->real^2->real^2) (w:real^2) (z:real^2))) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,3,18,23,26;
      (Arg:real^2->real)
      ((complex_div:real^2->real^2->real^2) (w:real^2) (z:real^2)) =
      (vector_angle:real^2->real^2->real)
      ((complex_div:real^2->real^2->real^2) (w:real^2) (z:real^2))
      ((Cx:real->real^2) ((real_of_num:num->real)1)) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC ARG_EQ_VECTOR_ANGLE_1),4,3,18,27;
      (vector_angle:real^2->real^2->real)
      ((complex_div:real^2->real^2->real^2) (w:real^2) (z:real^2))
      ((Cx:real->real^2) ((real_of_num:num->real)1)) =
      (Arg:real^2->real)
      ((complex_div:real^2->real^2->real^2) (w:real^2) (z:real^2)) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC SYM_CONV),4,3,18,28;
      (vector_angle:real^2->real^2->real)
      ((complex_div:real^2->real^2->real^2) (w:real^2) (z:real^2))
      ((Cx:real->real^2) ((real_of_num:num->real)1)) =
      (Arg:real^2->real)
      ((complex_inv:real^2->real^2)
      ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2))) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COMPLEX_INV_DIV]),4,3,18,29;
      (Arg:real^2->real)
      ((complex_inv:real^2->real^2)
      ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2))) =
      (real_sub:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      (pi:real))
      ((Arg:real^2->real)
      ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)))
      ==> (vector_angle:real^2->real^2->real)
          ((complex_div:real^2->real^2->real^2) (w:real^2) (z:real^2))
          ((Cx:real->real^2) ((real_of_num:num->real)1)) =
          (real_sub:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (pi:real))
          ((Arg:real^2->real)
          ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2))) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),4,3,18,30;
      (~((real:real^2->bool)
         ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2)) /\
         (real_le:real->real->bool) ((real_of_num:num->real)0)
         ((Re:real^2->real)
         ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2))))
       ==> (Arg:real^2->real)
           ((complex_inv:real^2->real^2)
           ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2))) =
           (real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           (pi:real))
           ((Arg:real^2->real)
           ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2))))
      ==> (vector_angle:real^2->real^2->real)
          ((complex_div:real^2->real^2->real^2) (w:real^2) (z:real^2))
          ((Cx:real->real^2) ((real_of_num:num->real)1)) =
          (real_sub:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (pi:real))
          ((Arg:real^2->real)
          ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2))) [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),4,3,18,21,31;
      (vector_angle:real^2->real^2->real)
      ((complex_div:real^2->real^2->real^2) (w:real^2) (z:real^2))
      ((Cx:real->real^2) ((real_of_num:num->real)1)) =
      (real_sub:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      (pi:real))
      ((Arg:real^2->real)
      ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2))) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "z / w:complex") ARG_INV)),4,3,18,32;
      (vector_angle:real^2->real^2->real)
      ((complex_mul:real^2->real^2->real^2) (z:real^2)
      ((complex_div:real^2->real^2->real^2) (w:real^2) (z:real^2)))
      ((complex_mul:real^2->real^2->real^2) (z:real^2)
      ((Cx:real->real^2) ((real_of_num:num->real)1))) =
      (real_sub:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      (pi:real))
      ((Arg:real^2->real)
      ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2))) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [VECTOR_ANGLE_COMPLEX_LMUL]),4,3,18,33;
      (w:real^2) =
      (complex_mul:real^2->real^2->real^2) (z:real^2)
      ((complex_div:real^2->real^2->real^2) (w:real^2) (z:real^2)) /\
      (z:real^2) =
      (complex_mul:real^2->real^2->real^2) (z:real^2)
      ((Cx:real->real^2) ((real_of_num:num->real)1))
      ==> (vector_angle:real^2->real^2->real) (w:real^2) (z:real^2) =
          (real_sub:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (pi:real))
          ((Arg:real^2->real)
          ((complex_div:real^2->real^2->real^2) (z:real^2) (w:real^2))) [35]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [th])),4,3,18,34;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "w = z * (w / z) /\\ z = z * Cx(&1)") MP_TAC),4,3,18,20,35;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,3,5,17;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let VECTOR_ANGLE_PRESERVING_EQ_SIMILARITY = Miz3_inline.prove
 (`!f:real^N->real^N.
      linear f /\ (!x y. vector_angle (f x) (f y) = vector_angle x y) <=>
      ?c g. ~(c = &0) /\ orthogonal_transformation g /\ f = \z. c % g z`,
  ("@binding:Multivariate/geom.ml:468:4:VECTOR_ANGLE_PRESERVING_EQ_SIMILARITY:0", {miz|!(f:real^N->real^N).
    ((linear:(real^N->real^N)->bool) (f:real^N->real^N) /\
     (!(x:real^N) (y:real^N).
          (vector_angle:real^N->real^N->real)
          ((f:real^N->real^N) (x:real^N))
          ((f:real^N->real^N) (y:real^N)) =
          (vector_angle:real^N->real^N->real) (x:real^N) (y:real^N))) =
    (?(c:real) (g:real^N->real^N).
         ~((c:real) = (real_of_num:num->real)0) /\
         (orthogonal_transformation:(real^N->real^N)->bool)
         (g:real^N->real^N) /\
         (f:real^N->real^N) =
         (\(z:real^N). (c:real) % (g:real^N->real^N) (z:real^N))) [1]
proof
  let f be real^N->real^N;
  (!(x:real^N) (y:real^N).
       (vector_angle:real^N->real^N->real)
       ((f:real^N->real^N) (x:real^N))
       ((f:real^N->real^N) (y:real^N)) =
       (vector_angle:real^N->real^N->real) (x:real^N) (y:real^N))
  ==> (linear:(real^N->real^N)->bool) (f:real^N->real^N)
  ==> (?(c:real) (g:real^N->real^N).
           ~((c:real) = (real_of_num:num->real)0) /\
           (orthogonal_transformation:(real^N->real^N)->bool)
           (g:real^N->real^N) /\
           (f:real^N->real^N) =
           (\(z:real^N). (c:real) % (g:real^N->real^N) (z:real^N))) [2]
  proof
    assume !(x:real^N) (y:real^N).
               (vector_angle:real^N->real^N->real)
               ((f:real^N->real^N) (x:real^N))
               ((f:real^N->real^N) (y:real^N)) =
               (vector_angle:real^N->real^N->real) (x:real^N)
               (y:real^N) [3];
    assume (linear:(real^N->real^N)->bool) (f:real^N->real^N) [4];
    !(c:real).
    (?(g:real^N->real^N).
    (orthogonal_transformation:(real^N->real^N)->bool)
    (g:real^N->real^N) /\
    (f:real^N->real^N) =
    (\(z:real^N). (c:real) % (g:real^N->real^N) (z:real^N)))
    ==> (?(g:real^N->real^N).
       ~((c:real) = (real_of_num:num->real)0) /\
       (orthogonal_transformation:(real^N->real^N)->bool)
       (g:real^N->real^N) /\
       (f:real^N->real^N) =
       (\(z:real^N). (c:real) % (g:real^N->real^N) (z:real^N))) [5]
    proof
      let c be real;
      !(g:real^N->real^N).
          (orthogonal_transformation:(real^N->real^N)->bool)
          (g:real^N->real^N) /\
          (f:real^N->real^N) =
          (\(z:real^N). (c:real) % (g:real^N->real^N) (z:real^N))
          ==> ~((c:real) = (real_of_num:num->real)0) /\
              (orthogonal_transformation:(real^N->real^N)->bool)
              (g:real^N->real^N) /\
              (f:real^N->real^N) =
              (\(z:real^N). (c:real) % (g:real^N->real^N) (z:real^N)) [6]
      proof
        let g be real^N->real^N;
        (c:real) = (real_of_num:num->real)0
        ==> (f:real^N->real^N) =
            (\(z:real^N). (c:real) % (g:real^N->real^N) (z:real^N))
        ==> (orthogonal_transformation:(real^N->real^N)->bool)
            (g:real^N->real^N)
        ==> (F:bool) [7]
        proof
          assume (c:real) = (real_of_num:num->real)0 [8];
          assume (f:real^N->real^N) =
                 (\(z:real^N).
                      (c:real) % (g:real^N->real^N) (z:real^N)) [9];
          assume (orthogonal_transformation:(real^N->real^N)->bool)
                 (g:real^N->real^N) [10];
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (pi:real)
          ==> ~((real_div:real->real->real) (pi:real)
                ((real_of_num:num->real)2) =
                (real_of_num:num->real)0) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),4,10,9,8;
          ~((real_div:real->real->real) (pi:real)
            ((real_of_num:num->real)2) =
            (real_of_num:num->real)0) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC PI_POS),4,10,9,8,11;
          ~((real_div:real->real->real) (pi:real)
            ((real_of_num:num->real)2) =
            (if (basis:num->real^N) 1 = (vec:num->real^N) 0
             then (real_div:real->real->real) (pi:real)
                  ((real_of_num:num->real)2)
             else (real_of_num:num->real)0)) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [BASIS_NONZERO; DIMINDEX_GE_1; LE_REFL]),4,10,9,8,12;
          (vector_angle:real^N->real^N->real)
          ((f:real^N->real^N) ((basis:num->real^N) 1))
          ((f:real^N->real^N) ((basis:num->real^N) 1)) =
          (vector_angle:real^N->real^N->real) ((basis:num->real^N) 1)
          ((basis:num->real^N) 1)
          ==> (F:bool) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_ANGLE_REFL; VECTOR_MUL_LZERO]),4,10,9,8,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL [parse_term "basis 1:real^N"; parse_term "basis 1:real^N"]))),4,3,10,9,8,14;
        (f:real^N->real^N) =
        (\(z:real^N). (c:real) % (g:real^N->real^N) (z:real^N))
        ==> (orthogonal_transformation:(real^N->real^N)->bool)
            (g:real^N->real^N)
        ==> (orthogonal_transformation:(real^N->real^N)->bool)
            (g:real^N->real^N) [15]
        proof
          assume (f:real^N->real^N) =
                 (\(z:real^N).
                      (c:real) % (g:real^N->real^N) (z:real^N)) [16];
          assume (orthogonal_transformation:(real^N->real^N)->bool)
                 (g:real^N->real^N) [17];
        qed by ACCEPT_TAC,17;
        (f:real^N->real^N) =
        (\(z:real^N). (c:real) % (g:real^N->real^N) (z:real^N))
        ==> (orthogonal_transformation:(real^N->real^N)->bool)
            (g:real^N->real^N)
        ==> (f:real^N->real^N) =
            (\(z:real^N). (c:real) % (g:real^N->real^N) (z:real^N)) [18]
        proof
          assume (f:real^N->real^N) =
                 (\(z:real^N).
                      (c:real) % (g:real^N->real^N) (z:real^N)) [19];
          assume (orthogonal_transformation:(real^N->real^N)->bool)
                 (g:real^N->real^N) [20];
        qed by ACCEPT_TAC,19;
      qed by MIZ3_HOL_BRANCHES [""; ""] 3 (REPEAT STRIP_TAC),4,3,7,15,18;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,3,6;
    (?(c:real) (g:real^N->real^N).
    (orthogonal_transformation:(real^N->real^N)->bool) (g:real^N->real^N) /\
    (f:real^N->real^N) =
    (\(z:real^N). (c:real) % (g:real^N->real^N) (z:real^N)))
    ==> (?(c:real) (g:real^N->real^N).
    ~((c:real) = (real_of_num:num->real)0) /\
    (orthogonal_transformation:(real^N->real^N)->bool)
    (g:real^N->real^N) /\
    (f:real^N->real^N) =
    (\(z:real^N). (c:real) % (g:real^N->real^N) (z:real^N))) [21]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,3,5;
    ((linear:(real^N->real^N)->bool) (f:real^N->real^N) /\
    (!(x:real^N) (y:real^N).
    (orthogonal:real^N->real^N->bool) (x:real^N) (y:real^N)
    ==> (orthogonal:real^N->real^N->bool) ((f:real^N->real^N) (x:real^N))
    ((f:real^N->real^N) (y:real^N)))) =
    (?(c:real) (g:real^N->real^N).
    (orthogonal_transformation:(real^N->real^N)->bool) (g:real^N->real^N) /\
    (f:real^N->real^N) =
    (\(z:real^N). (c:real) % (g:real^N->real^N) (z:real^N)))
    ==> (?(c:real) (g:real^N->real^N).
    ~((c:real) = (real_of_num:num->real)0) /\
    (orthogonal_transformation:(real^N->real^N)->bool)
    (g:real^N->real^N) /\
    (f:real^N->real^N) =
    (\(z:real^N). (c:real) % (g:real^N->real^N) (z:real^N))) [22]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ORTHOGONAL_VECTOR_ANGLE]),4,3,21;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPEC (parse_term "f:real^N->real^N")
     ORTHOGONALITY_PRESERVING_EQ_SIMILARITY)),4,3,22;
  (linear:(real^N->real^N)->bool) (f:real^N->real^N) /\
  (!(x:real^N) (y:real^N).
       (vector_angle:real^N->real^N->real)
       ((f:real^N->real^N) (x:real^N))
       ((f:real^N->real^N) (y:real^N)) =
       (vector_angle:real^N->real^N->real) (x:real^N) (y:real^N))
  ==> (?(c:real) (g:real^N->real^N).
           ~((c:real) = (real_of_num:num->real)0) /\
           (orthogonal_transformation:(real^N->real^N)->bool)
           (g:real^N->real^N) /\
           (f:real^N->real^N) =
           (\(z:real^N). (c:real) % (g:real^N->real^N) (z:real^N))) [23]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  !(g:real^N->real^N) (c:real).
      (f:real^N->real^N) =
      (\(z:real^N). (c:real) % (g:real^N->real^N) (z:real^N))
      ==> (orthogonal_transformation:(real^N->real^N)->bool)
          (g:real^N->real^N)
      ==> ~((c:real) = (real_of_num:num->real)0)
      ==> (linear:(real^N->real^N)->bool) (f:real^N->real^N) /\
          (!(x:real^N) (y:real^N).
               (vector_angle:real^N->real^N->real)
               ((f:real^N->real^N) (x:real^N))
               ((f:real^N->real^N) (y:real^N)) =
               (vector_angle:real^N->real^N->real) (x:real^N)
               (y:real^N)) [24]
  proof
    let g be real^N->real^N;
    let c be real;
    assume (f:real^N->real^N) =
           (\(z:real^N). (c:real) % (g:real^N->real^N) (z:real^N)) [25];
    assume (orthogonal_transformation:(real^N->real^N)->bool)
           (g:real^N->real^N) [26];
    assume ~((c:real) = (real_of_num:num->real)0) [27];
    !(x:real^N) (y:real^N).
    (vector_angle:real^N->real^N->real) ((g:real^N->real^N) (x:real^N))
    ((g:real^N->real^N) (y:real^N)) =
    (vector_angle:real^N->real^N->real) (x:real^N) (y:real^N) [28]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [VECTOR_ANGLE_ORTHOGONAL_TRANSFORMATION]),27,26,25;
    !(x:real^N) (y:real^N).
    (if (real_le:real->real->bool) ((real_of_num:num->real)0) (c:real)
     then (vector_angle:real^N->real^N->real) ((g:real^N->real^N) (x:real^N))
    ((g:real^N->real^N) (y:real^N))
     else (real_sub:real->real->real) (pi:real)
    ((real_sub:real->real->real) (pi:real)
    ((vector_angle:real^N->real^N->real)
     ((g:real^N->real^N) (x:real^N))
    ((g:real^N->real^N) (y:real^N))))) =
    (vector_angle:real^N->real^N->real) (x:real^N) (y:real^N) [29]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "pi - (pi - x) = x"); COND_ID]),27,26,25,28;
    !(x:real^N) (y:real^N).
    (vector_angle:real^N->real^N->real)
    ((c:real) % (g:real^N->real^N) (x:real^N))
    ((c:real) % (g:real^N->real^N) (y:real^N)) =
    (vector_angle:real^N->real^N->real) (x:real^N) (y:real^N) [30]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [VECTOR_ANGLE_LMUL; VECTOR_ANGLE_RMUL]),27,26,25,29;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [ORTHOGONAL_TRANSFORMATION_LINEAR; LINEAR_COMPOSE_CMUL]),27,26,25,30;
  (?(c:real) (g:real^N->real^N).
       ~((c:real) = (real_of_num:num->real)0) /\
       (orthogonal_transformation:(real^N->real^N)->bool)
       (g:real^N->real^N) /\
       (f:real^N->real^N) =
       (\(z:real^N). (c:real) % (g:real^N->real^N) (z:real^N)))
  ==> (linear:(real^N->real^N)->bool) (f:real^N->real^N) /\
      (!(x:real^N) (y:real^N).
           (vector_angle:real^N->real^N->real)
           ((f:real^N->real^N) (x:real^N))
           ((f:real^N->real^N) (y:real^N)) =
           (vector_angle:real^N->real^N->real) (x:real^N) (y:real^N)) [31]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),24;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),23,31;
|miz}));;

let VECTOR_ANGLE_PRESERVING_EQ_SIMILARITY_ALT = Miz3_inline.prove
 (`!f:real^N->real^N.
      linear f /\ (!x y. vector_angle (f x) (f y) = vector_angle x y) <=>
      ?c g. &0 < c /\ orthogonal_transformation g /\ f = \z. c % g z`,
  ("@binding:Multivariate/geom.ml:488:4:VECTOR_ANGLE_PRESERVING_EQ_SIMILARITY_ALT:0", {miz|!(f:real^N->real^N). (linear f /\ (forall x y. vector_angle (f x) (f y) = vector_angle x y) <=>
(exists c g.
     &0 < c /\ orthogonal_transformation g /\ f = (\z. c % g z)))
proof
  let f be real^N->real^N;
  (exists c g.
       ~(c = &0) /\ orthogonal_transformation g /\ f = (\z. c % g z))
  ==> (exists c g.
           &0 < c /\ orthogonal_transformation g /\ f = (\z. c % g z)) [forward]
  proof
    forall c g.
        ~(c = &0) /\ orthogonal_transformation g /\ f = (\z. c % g z)
        ==> (exists c g.
                 &0 < c /\ orthogonal_transformation g /\ f = (\z. c % g z)) [sufficient2]
    proof
      let c be real;
      let g be real^N->real^N;
      assume ~(c = &0) /\ orthogonal_transformation g /\ f = (\z. c % g z) [hyp];
      ~(c = &0) [part] by MESON_TAC, hyp;
      orthogonal_transformation g [part2] by MESON_TAC, hyp;
      f = (\z. c % g z) [part3] by MESON_TAC, hyp;
      now [first]
        assume &0 < c [hyp2];
        thus exists c g. &0 < c /\ orthogonal_transformation g /\ f = (\z. c % g z) by ASM_MESON_TAC [], part2, part3, hyp2;
      end;
      now [second]
        assume &0 < --c [hyp3];
        thus exists c g. &0 < c /\ orthogonal_transformation g /\ f = (\z. c % g z)
        proof
          &0 < --c /\
          orthogonal_transformation (\x. --g x) /\
          f = (\z. --c % (\x. --g x) z) [sufficient3] by (ASM_REWRITE_TAC [ORTHOGONAL_TRANSFORMATION_NEG] THEN REWRITE_TAC [VECTOR_MUL_LNEG; VECTOR_MUL_RNEG; VECTOR_NEG_NEG]), part2, part3, hyp3;
        qed by MAP_EVERY EXISTS_TAC
          [`--c:real`; `\x. --((g:real^N->real^N) x)`], part2, part3, hyp3, sufficient3;
      end;
    qed by FIRST_X_ASSUM
      ((o) DISJ_CASES_TAC
         (MATCH_MP (REAL_ARITH `~(c = &0) ==> &0 < c \/ &0 < --c`))), part, part2, part3, first, second;
  qed by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient2;
  (exists c g.
       &0 < c /\ orthogonal_transformation g /\ f = (\z. c % g z))
  ==> (exists c g.
           ~(c = &0) /\ orthogonal_transformation g /\ f = (\z. c % g z)) [backward] by MESON_TAC [REAL_LT_REFL];
  (exists c g.
       ~(c = &0) /\ orthogonal_transformation g /\ f = (\z. c % g z)) <=>
  (exists c g.
       &0 < c /\ orthogonal_transformation g /\ f = (\z. c % g z)) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [VECTOR_ANGLE_PRESERVING_EQ_SIMILARITY], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Traditional geometric notion of angle (always 0 <= theta <= pi).          *)
(* ------------------------------------------------------------------------- *)

let angle = new_definition
 `angle(a,b,c) = vector_angle (a - b) (c - b)`;;

let ANGLE_LINEAR_IMAGE_EQ = Miz3_inline.prove
 (`!f a b c.
        linear f /\ (!x. norm(f x) = norm x)
        ==> angle(f a,f b,f c) = angle(a,b,c)`,
  ("@binding:Multivariate/geom.ml:509:4:ANGLE_LINEAR_IMAGE_EQ:0", {miz|!(f:real^?1830328->real^?1830329) a b c. (linear f /\ (forall x. norm (f x) = norm x)
==> angle (f a,f b,f c) = angle (a,b,c)) by SIMP_TAC [angle; GSYM LINEAR_SUB; VECTOR_ANGLE_LINEAR_IMAGE_EQ];
|miz}));;

add_linear_invariants [ANGLE_LINEAR_IMAGE_EQ];;

let ANGLE_TRANSLATION_EQ = Miz3_inline.prove
 (`!a b c d. angle(a + b,a + c,a + d) = angle(b,c,d)`,
  ("@binding:Multivariate/geom.ml:517:4:ANGLE_TRANSLATION_EQ:0", {miz|!(a:real^?1830423) b c d. (angle (a + b,a + c,a + d) = angle (b,c,d))
proof
  let a b c d be real^?1830423;
  (a + b) - (a + c) = b - c [first] by VECTOR_ARITH_TAC;
  (a + d) - (a + c) = d - c [second] by VECTOR_ARITH_TAC;
  vector_angle ((a + b) - (a + c)) ((a + d) - (a + c)) =
  vector_angle (b - c) (d - c) [sufficient] by BINOP_TAC, first, second;
qed by REWRITE_TAC [angle], sufficient;
|miz}));;

add_translation_invariants [ANGLE_TRANSLATION_EQ];;

let VECTOR_ANGLE_ANGLE = Miz3_inline.prove
 (`vector_angle x y = angle(x,vec 0,y)`,
  ("@binding:Multivariate/geom.ml:524:4:VECTOR_ANGLE_ANGLE:0", {miz|parameter x y be real^?1830445;
vector_angle x y = angle (x,vec 0,y) by REWRITE_TAC [angle; VECTOR_SUB_RZERO];
|miz}));;

let ANGLE_EQ_PI_DIST = Miz3_inline.prove
 (`!A B C:real^N.
        angle(A,B,C) = pi <=>
        ~(A = B) /\ ~(C = B) /\ dist(A,C) = dist(A,B) + dist(B,C)`,
  ("@binding:Multivariate/geom.ml:528:4:ANGLE_EQ_PI_DIST:0", {miz|!(A:real^N) B C. (angle (A,B,C) = pi <=>
~(A = B) /\ ~(C = B) /\ dist (A,C) = dist (A,B) + dist (B,C)) by (REWRITE_TAC [angle; VECTOR_ANGLE_EQ_PI_DIST] THEN NORM_ARITH_TAC);
|miz}));;

let SIN_ANGLE_POS = Miz3_inline.prove
 (`!A B C. &0 <= sin(angle(A,B,C))`,
  ("@binding:Multivariate/geom.ml:534:4:SIN_ANGLE_POS:0", {miz|!(A:real^?1830538) B C. (&0 <= sin (angle (A,B,C))) by REWRITE_TAC [angle; SIN_VECTOR_ANGLE_POS];
|miz}));;

let ANGLE = Miz3_inline.prove
 (`!A B C. (A - C) dot (B - C) = dist(A,C) * dist(B,C) * cos(angle(A,C,B))`,
  ("@binding:Multivariate/geom.ml:538:4:ANGLE:0", {miz|!(A:real^?1830602) B C. ((A - C) dot (B - C) = dist (A,C) * dist (B,C) * cos (angle (A,C,B))) by REWRITE_TAC [angle; dist; GSYM VECTOR_ANGLE];
|miz}));;

let ANGLE_REFL = Miz3_inline.prove
 (`!A B. angle(A,A,B) = pi / &2 /\ angle(B,A,A) = pi / &2`,
  ("@binding:Multivariate/geom.ml:542:4:ANGLE_REFL:0", {miz|!(A:real^?1830624) B. (angle (A,A,B) = pi / &2 /\ angle (B,A,A) = pi / &2) by REWRITE_TAC [angle; vector_angle; VECTOR_SUB_REFL];
|miz}));;

let ANGLE_REFL_MID = Miz3_inline.prove
 (`!A B. ~(A = B) ==> angle(A,B,A) = &0`,
  ("@binding:Multivariate/geom.ml:546:4:ANGLE_REFL_MID:0", {miz|!(A:real^?1830675) B. (~(A = B) ==> angle (A,B,A) = &0) by SIMP_TAC
  [angle;
  vector_angle;
  VECTOR_SUB_EQ;
  GSYM NORM_POW_2;
  ARITH;
  GSYM REAL_POW_2;
  REAL_DIV_REFL;
  ACS_1;
  REAL_POW_EQ_0;
  NORM_EQ_0];
|miz}));;

let ANGLE_SYM = Miz3_inline.prove
 (`!A B C. angle(A,B,C) = angle(C,B,A)`,
  ("@binding:Multivariate/geom.ml:551:4:ANGLE_SYM:0", {miz|!(A:real^?1830703) B C. (angle (A,B,C) = angle (C,B,A)) by REWRITE_TAC
  [angle; vector_angle; VECTOR_SUB_EQ; DISJ_SYM; REAL_MUL_SYM; DOT_SYM];
|miz}));;

let ANGLE_RANGE = Miz3_inline.prove
 (`!A B C. &0 <= angle(A,B,C) /\ angle(A,B,C) <= pi`,
  ("@binding:Multivariate/geom.ml:556:4:ANGLE_RANGE:0", {miz|!(A:real^?1830743) B C. (&0 <= angle (A,B,C) /\ angle (A,B,C) <= pi) by REWRITE_TAC [angle; VECTOR_ANGLE_RANGE];
|miz}));;

let COS_ANGLE_EQ = Miz3_inline.prove
 (`!a b c a' b' c'.
        cos(angle(a,b,c)) = cos(angle(a',b',c')) <=>
        angle(a,b,c) = angle(a',b',c')`,
  ("@binding:Multivariate/geom.ml:560:4:COS_ANGLE_EQ:0", {miz|!(a:real^?1830797) b c (a':real^?1830808) b' c'. (cos (angle (a,b,c)) = cos (angle (a',b',c')) <=>
angle (a,b,c) = angle (a',b',c')) by REWRITE_TAC [angle; COS_VECTOR_ANGLE_EQ];
|miz}));;

let ANGLE_EQ = Miz3_inline.prove
 (`!a b c a' b' c'.
        ~(a = b) /\ ~(c = b) /\ ~(a' = b') /\ ~(c' = b')
        ==> (angle(a,b,c) = angle(a',b',c') <=>
                ((a' - b') dot (c' - b')) * norm (a - b) * norm (c - b) =
                ((a - b) dot (c - b)) * norm (a' - b') * norm (c' - b'))`,
  ("@binding:Multivariate/geom.ml:566:4:ANGLE_EQ:0", {miz|!(a:real^?1830974) b c (a':real^?1830978) b' c'. (~(a = b) /\ ~(c = b) /\ ~(a' = b') /\ ~(c' = b')
==> (angle (a,b,c) = angle (a',b',c') <=>
     ((a' - b') dot (c' - b')) * norm (a - b) * norm (c - b) =
     ((a - b) dot (c - b)) * norm (a' - b') * norm (c' - b'))) by SIMP_TAC [angle; VECTOR_ANGLE_EQ; VECTOR_SUB_EQ];
|miz}));;

let SIN_ANGLE_EQ_0 = Miz3_inline.prove
 (`!A B C. sin(angle(A,B,C)) = &0 <=> angle(A,B,C) = &0 \/ angle(A,B,C) = pi`,
  ("@binding:Multivariate/geom.ml:574:4:SIN_ANGLE_EQ_0:0", {miz|!(A:real^?1831011) B C. (sin (angle (A,B,C)) = &0 <=> angle (A,B,C) = &0 \/ angle (A,B,C) = pi) by REWRITE_TAC [angle; SIN_VECTOR_ANGLE_EQ_0];
|miz}));;

let SIN_ANGLE_EQ = Miz3_inline.prove
 (`!A B C A' B' C'. sin(angle(A,B,C)) = sin(angle(A',B',C')) <=>
                        angle(A,B,C) = angle(A',B',C') \/
                        angle(A,B,C) = pi - angle(A',B',C')`,
  ("@binding:Multivariate/geom.ml:578:4:SIN_ANGLE_EQ:0", {miz|!(A:real^?1831084) B C (A':real^?1831095) B' C'. (sin (angle (A,B,C)) = sin (angle (A',B',C')) <=>
angle (A,B,C) = angle (A',B',C') \/
angle (A,B,C) = pi - angle (A',B',C')) by REWRITE_TAC [angle; SIN_VECTOR_ANGLE_EQ];
|miz}));;

let COLLINEAR_ANGLE = Miz3_inline.prove
 (`!A B C. ~(A = B) /\ ~(B = C)
           ==> (collinear {A,B,C} <=> angle(A,B,C) = &0 \/ angle(A,B,C) = pi)`,
  ("@binding:Multivariate/geom.ml:584:4:COLLINEAR_ANGLE:0", {miz|!(A:real^?1831185) B C. (~(A = B) /\ ~(B = C)
==> (collinear {A, B, C} <=> angle (A,B,C) = &0 \/ angle (A,B,C) = pi)) by (ONCE_REWRITE_TAC [COLLINEAR_3] THEN SIMP_TAC [COLLINEAR_VECTOR_ANGLE; VECTOR_SUB_EQ; angle]);
|miz}));;

let COLLINEAR_SIN_ANGLE = Miz3_inline.prove
 (`!A B C. ~(A = B) /\ ~(B = C)
           ==> (collinear {A,B,C} <=> sin(angle(A,B,C)) = &0)`,
  ("@binding:Multivariate/geom.ml:590:4:COLLINEAR_SIN_ANGLE:0", {miz|!(A:real^?1831254) B C. (~(A = B) /\ ~(B = C)
==> (collinear {A, B, C} <=> sin (angle (A,B,C)) = &0)) by REWRITE_TAC [SIN_ANGLE_EQ_0; COLLINEAR_ANGLE];
|miz}));;

let COLLINEAR_SIN_ANGLE_IMP = Miz3_inline.prove
 (`!A B C. sin(angle(A,B,C)) = &0
           ==> ~(A = B) /\ ~(B = C) /\ collinear {A,B,C}`,
  ("@binding:Multivariate/geom.ml:595:4:COLLINEAR_SIN_ANGLE_IMP:0", {miz|!(A:real^?1831301) B C. (sin (angle (A,B,C)) = &0
==> ~(A = B) /\ ~(B = C) /\ collinear {A, B, C})
proof
  let A B C be real^?1831301;
  sin (vector_angle (A - B) (C - B)) = &0
  ==> ~(A = B) /\ ~(B = C) /\ collinear {vec 0, A - B, C - B} [sufficient2] by (DISCH_THEN ((o) MP_TAC (MATCH_MP COLLINEAR_SIN_VECTOR_ANGLE_IMP)) THEN SIMP_TAC [VECTOR_SUB_EQ]);
  sin (angle (A,B,C)) = &0
  ==> ~(A = B) /\ ~(B = C) /\ collinear {vec 0, A - B, C - B} [sufficient] by REWRITE_TAC [angle], sufficient2;
qed by ONCE_REWRITE_TAC [COLLINEAR_3], sufficient;
|miz}));;

let ANGLE_EQ_0_RIGHT = Miz3_inline.prove
 (`!A B C. angle(A,B,C) = &0 ==> angle(A,B,D) = angle(C,B,D)`,
  ("@binding:Multivariate/geom.ml:603:4:ANGLE_EQ_0_RIGHT:0", {miz|parameter D be real^?1831355;
forall A B C. angle (A,B,C) = &0 ==> angle (A,B,D) = angle (C,B,D) by REWRITE_TAC [VECTOR_ANGLE_EQ_0_RIGHT; angle];
|miz}));;

let ANGLE_EQ_0_LEFT = Miz3_inline.prove
 (`!A B C. angle(A,B,C) = &0 ==> angle(D,B,A) = angle(D,B,C)`,
  ("@binding:Multivariate/geom.ml:607:4:ANGLE_EQ_0_LEFT:0", {miz|parameter D be real^?1831408;
forall A B C. angle (A,B,C) = &0 ==> angle (D,B,A) = angle (D,B,C) by MESON_TAC [ANGLE_EQ_0_RIGHT; ANGLE_SYM];
|miz}));;

let ANGLE_EQ_PI_RIGHT = Miz3_inline.prove
 (`!A B C. angle(A,B,C) = pi ==> angle(D,B,A) = pi - angle(D,B,C)`,
  ("@binding:Multivariate/geom.ml:611:4:ANGLE_EQ_PI_RIGHT:0", {miz|parameter D be real^?1831461;
forall A B C. angle (A,B,C) = pi ==> angle (D,B,A) = pi - angle (D,B,C) by REWRITE_TAC [VECTOR_ANGLE_EQ_PI_LEFT; angle];
|miz}));;

let ANGLE_EQ_PI_LEFT = Miz3_inline.prove
 (`!A B C. angle(A,B,C) = pi ==> angle(A,B,D) = pi - angle(C,B,D)`,
  ("@binding:Multivariate/geom.ml:615:4:ANGLE_EQ_PI_LEFT:0", {miz|parameter D be real^?1831517;
forall A B C. angle (A,B,C) = pi ==> angle (A,B,D) = pi - angle (C,B,D) by MESON_TAC [ANGLE_EQ_PI_RIGHT; ANGLE_SYM];
|miz}));;

let COS_ANGLE = Miz3_inline.prove
 (`!a b c. cos(angle(a,b,c)) = if a = b \/ c = b then &0
                               else ((a - b) dot (c - b)) /
                                    (norm(a - b) * norm(c - b))`,
  ("@binding:Multivariate/geom.ml:619:4:COS_ANGLE:0", {miz|!(a:real^?1831625) b c. (cos (angle (a,b,c)) =
(if a = b \/ c = b
 then &0
 else ((a - b) dot (c - b)) / (norm (a - b) * norm (c - b)))) by REWRITE_TAC [angle; COS_VECTOR_ANGLE; VECTOR_SUB_EQ];
|miz}));;

let SIN_ANGLE = Miz3_inline.prove
 (`!a b c. sin(angle(a,b,c)) =
             if a = b \/ c = b then &1
             else sqrt(&1 - (((a - b) dot (c - b)) /
                             (norm(a - b) * norm(c - b))) pow 2)`,
  ("@binding:Multivariate/geom.ml:625:4:SIN_ANGLE:0", {miz|!(a:real^?1831713) b c. (sin (angle (a,b,c)) =
(if a = b \/ c = b
 then &1
 else sqrt
      (&1 -
       (((a - b) dot (c - b)) / (norm (a - b) * norm (c - b))) pow 2))) by REWRITE_TAC [angle; SIN_VECTOR_ANGLE; VECTOR_SUB_EQ];
|miz}));;

let SIN_SQUARED_ANGLE = Miz3_inline.prove
 (`!a b c. sin(angle(a,b,c)) pow 2 =
             if a = b \/ c = b then &1
             else &1 - (((a - b) dot (c - b)) /
                        (norm(a - b) * norm(c - b))) pow 2`,
  ("@binding:Multivariate/geom.ml:632:4:SIN_SQUARED_ANGLE:0", {miz|!(a:real^?1831804) b c. (sin (angle (a,b,c)) pow 2 =
(if a = b \/ c = b
 then &1
 else &1 -
      (((a - b) dot (c - b)) / (norm (a - b) * norm (c - b))) pow 2)) by REWRITE_TAC [angle; SIN_SQUARED_VECTOR_ANGLE; VECTOR_SUB_EQ];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The basic right angle triangles of elementary trigonometry.               *)
(* ------------------------------------------------------------------------- *)

let COS_ADJACENT_HYPOTENUSE = Miz3_inline.prove
 (`!A B C:real^N.
        orthogonal (A - B) (C - B)
        ==> dist(A,C) * cos(angle(B,A,C)) = dist(A,B)`,
  ("@binding:Multivariate/geom.ml:643:4:COS_ADJACENT_HYPOTENUSE:0", {miz|!(A:real^N) B C. (orthogonal (A - B) (C - B)
==> dist (A,C) * cos (angle (B,A,C)) = dist (A,B))
proof
  forall (B :real^N) C.
      orthogonal (vec 0 - (B :real^N)) (C - (B :real^N))
      ==> dist (vec 0,C) * cos (angle ((B :real^N),vec 0,C)) =
          dist (vec 0,(B :real^N)) [sufficient]
  proof
    let B C be real^N;
    orthogonal B (C - B) ==> norm C * cos (vector_angle B C) = norm B [sufficient3]
    proof
      assume orthogonal B (C - B) [hyp];
      cases;
      suppose B = vec 0 [case_hyp];
      qed by ASM_REWRITE_TAC [vector_angle; COS_PI2; NORM_0; REAL_MUL_RZERO], case_hyp;
      suppose ~(B = vec 0) [case_hyp2];
        B dot (C - B) = &0 ==> B dot C = norm B pow 2 [sufficient6] by (REWRITE_TAC [DOT_RSUB; NORM_POW_2] THEN REAL_ARITH_TAC), case_hyp2;
        B dot C = norm B pow 2 [sufficient5] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [orthogonal])), hyp, case_hyp2, sufficient6;
        ~(norm B = &0) /\
        norm B * norm C * cos (vector_angle B C) = norm B pow 2 [sufficient4] by ASM_REWRITE_TAC [NORM_EQ_0; GSYM VECTOR_ANGLE], hyp, case_hyp2, sufficient5;
      qed by MATCH_MP_TAC
        (REAL_RING `~(b = &0) /\ b * x = b pow 2 ==> x = b`), sufficient4;
    end;
    orthogonal (vec 0 - B) (C - B)
    ==> norm C * cos (vector_angle B C) = norm B [sufficient2] by REWRITE_TAC [ORTHOGONAL_LNEG; VECTOR_SUB_LZERO], sufficient3;
  qed by REWRITE_TAC [DIST_0; angle; VECTOR_SUB_RZERO], sufficient2;
qed by GEOM_ORIGIN_TAC `A:real^N`, sufficient;
|miz}));;

let COS_ADJACENT_OVER_HYPOTENUSE = Miz3_inline.prove
 (`!A B C:real^N.
        orthogonal (A - B) (C - B)
        ==> cos(angle(B,A,C)) = dist(A,B) / dist(A,C)`,
  ("@binding:Multivariate/geom.ml:657:4:COS_ADJACENT_OVER_HYPOTENUSE:0", {miz|!(A:real^N) B C. (orthogonal (A - B) (C - B)
==> cos (angle (B,A,C)) = dist (A,B) / dist (A,C))
proof
  let A B C be real^N;
  cases;
  suppose A = C [case_hyp];
    orthogonal (C - B) (C - B) ==> cos (pi * inv (&2)) = dist (C,B) * &0 [sufficient] by REWRITE_TAC [GSYM real_div; COS_PI2; REAL_MUL_RZERO];
  qed by ASM_REWRITE_TAC
    [DIST_REFL; real_div; REAL_INV_0; angle; VECTOR_SUB_REFL; vector_angle], case_hyp, sufficient;
  suppose ~(A = C) [case_hyp2];
    orthogonal (A - B) (C - B)
    ==> cos (angle (B,A,C)) * dist (A,C) = dist (A,B) [sufficient2] by (ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN REWRITE_TAC [COS_ADJACENT_HYPOTENUSE]), case_hyp2;
  qed by ASM_SIMP_TAC [REAL_EQ_RDIV_EQ; DIST_POS_LT], case_hyp2, sufficient2;
end;
|miz}));;

let SIN_OPPOSITE_HYPOTENUSE = Miz3_inline.prove
 (`!A B C:real^N.
        orthogonal (A - B) (C - B)
        ==> dist(A,C) * sin(angle(B,A,C)) = dist(C,B)`,
  ("@binding:Multivariate/geom.ml:669:4:SIN_OPPOSITE_HYPOTENUSE:0", {miz|!(A:real^N) B C. (orthogonal (A - B) (C - B)
==> dist (A,C) * sin (angle (B,A,C)) = dist (C,B))
proof
  let A B C be real^N;
  cases;
  suppose A = C [case_hyp];
  qed by ASM_SIMP_TAC [ORTHOGONAL_REFL; VECTOR_SUB_EQ; DIST_REFL; REAL_MUL_LZERO], case_hyp;
  suppose ~(A = C) [case_hyp2];
    assume orthogonal (A - B) (C - B) [hyp];
    dist (A,C) * cos (angle (B,A,C)) = dist (A,B) [fact] by MATCH_MP COS_ADJACENT_HYPOTENUSE, hyp;
    norm (C - A) pow 2 = norm (B - A) pow 2 + norm (C - B) pow 2 [fact2] by MATCH_MP PYTHAGORAS, hyp;
    norm (C - A) pow 2 = norm (B - A) pow 2 + norm (C - B) pow 2
    ==> dist (A,B) pow 2 + dist (C,B) pow 2 = dist (A,C) pow 2 [sufficient9] by (REWRITE_TAC [GSYM dist; DIST_SYM] THEN REAL_ARITH_TAC), case_hyp2, hyp;
    dist (A,B) pow 2 + dist (C,B) pow 2 = dist (A,C) pow 2 [sufficient8] by MATCH_MP_TAC, sufficient9, fact2;
    dist (A,B) pow 2 + dist (C,B) pow 2 = dist (A,C) pow 2 /\
    sin (angle (B,A,C)) pow 2 + cos (angle (B,A,C)) pow 2 = &1 /\
    ~(dist (A,C) pow 2 = &0) [sufficient7] by ASM_REWRITE_TAC [SIN_CIRCLE; REAL_POW_EQ_0; DIST_EQ_0], case_hyp2, hyp, sufficient8;
    dist (A,C) pow 2 * cos (angle (B,A,C)) pow 2 = dist (A,B) pow 2
    ==> dist (C,B) pow 2 = dist (A,C) pow 2 * sin (angle (B,A,C)) pow 2 [sufficient6] by MATCH_MP_TAC
      (REAL_RING
         `d + e = h /\ s + c = &1 /\ ~(h = &0) ==> h * c = d ==> e = h * s`), sufficient7;
    (dist (A,C) * cos (angle (B,A,C))) pow 2 = dist (A,B) pow 2
    ==> (C - B) dot (C - B) = (norm (A - C) * sin (angle (B,A,C))) pow 2 [sufficient5] by REWRITE_TAC [REAL_POW_MUL; GSYM NORM_POW_2; GSYM dist], sufficient6;
    dist (A,C) * cos (angle (B,A,C)) = dist (A,B)
    ==> (C - B) dot (C - B) = (norm (A - C) * sin (angle (B,A,C))) pow 2 [sufficient4] by DISCH_THEN
      ((o) MP_TAC
         (MATCH_MP (REAL_RING `x:real = y ==> x pow 2 = y pow 2`))), case_hyp2, hyp, sufficient5;
    (C - B) dot (C - B) = (norm (A - C) * sin (angle (B,A,C))) pow 2 [sufficient3] by MATCH_MP_TAC, sufficient4, fact;
    &0 <= norm (A - C) * sin (angle (B,A,C)) /\
    (C - B) dot (C - B) = (norm (A - C) * sin (angle (B,A,C))) pow 2 [sufficient2] by SIMP_TAC [REAL_LE_MUL; SIN_ANGLE_POS; NORM_POS_LE], case_hyp2, hyp, sufficient3;
    dist (C,B) = dist (A,C) * sin (angle (B,A,C)) [sufficient] by REWRITE_TAC [dist; NORM_EQ_SQUARE], sufficient2;
  qed by CONV_TAC SYM_CONV, case_hyp2, hyp, sufficient;
end;
|miz}));;

let SIN_OPPOSITE_OVER_HYPOTENUSE = Miz3_inline.prove
 (`!A B C:real^N.
        orthogonal (A - B) (C - B) /\ ~(A = C)
        ==> sin(angle(B,A,C)) = dist(C,B) / dist(A,C)`,
  ("@binding:Multivariate/geom.ml:688:4:SIN_OPPOSITE_OVER_HYPOTENUSE:0", {miz|!(A:real^N) B C. (orthogonal (A - B) (C - B) /\ ~(A = C)
==> sin (angle (B,A,C)) = dist (C,B) / dist (A,C))
proof
  forall (A :real^N) B C.
      orthogonal ((A :real^N) - B) (C - B) /\ ~((A :real^N) = C)
      ==> sin (angle (B,(A :real^N),C)) * dist ((A :real^N),C) =
          dist (C,B) [sufficient] by (ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN SIMP_TAC [SIN_OPPOSITE_HYPOTENUSE]);
qed by SIMP_TAC [REAL_EQ_RDIV_EQ; DIST_POS_LT], sufficient;
|miz}));;

let TAN_OPPOSITE_ADJACENT = Miz3_inline.prove
 (`!A B C:real^N.
        orthogonal (A - B) (C - B) /\ ~(A = B)
        ==> dist(A,B) * tan(angle(B,A,C)) = dist(C,B)`,
  ("@binding:Multivariate/geom.ml:696:4:TAN_OPPOSITE_ADJACENT:0", {miz|!(A:real^N) B C. (orthogonal (A - B) (C - B) /\ ~(A = B)
==> dist (A,B) * tan (angle (B,A,C)) = dist (C,B))
proof
  let A B C be real^N;
  assume orthogonal (A - B) (C - B) /\ ~(A = B) [hyp];
  orthogonal (A - B) (C - B) [part] by MESON_TAC, hyp;
  ~(A = B) [part2] by MESON_TAC, hyp;
  dist (A,C) * cos (angle (B,A,C)) = dist (A,B) [fact] by MATCH_MP COS_ADJACENT_HYPOTENUSE, part;
  dist (A,C) * sin (angle (B,A,C)) = dist (C,B) [fact2] by MATCH_MP SIN_OPPOSITE_HYPOTENUSE, part;
  dist (A,C) * sin (angle (B,A,C)) = dist (C,B)
  ==> dist (A,C) * cos (angle (B,A,C)) = dist (A,B)
  ==> dist (A,B) * sin (angle (B,A,C)) / cos (angle (B,A,C)) = dist (C,B) [sufficient3]
  proof
    cases;
    suppose cos (angle (B,A,C)) = &0 [case_hyp];
    qed by (ASM_REWRITE_TAC [REAL_MUL_RZERO; real_div; REAL_MUL_RZERO; REAL_INV_0] THEN ASM_MESON_TAC [DIST_EQ_0]), part, part2, case_hyp;
    suppose ~(cos (angle (B,A,C)) = &0) [case_hyp2];
      ~(cos (angle (B,A,C)) = &0)
      ==> dist (A,C) * sin (angle (B,A,C)) = dist (C,B)
      ==> dist (A,C) * cos (angle (B,A,C)) = dist (A,B)
      ==> dist (A,B) * sin (angle (B,A,C)) / cos (angle (B,A,C)) = dist (C,B) [sufficient4] by CONV_TAC REAL_FIELD, part, part2;
    qed by MATCH_MP_TAC, sufficient4, case_hyp2;
  end;
  dist (A,C) * cos (angle (B,A,C)) = dist (A,B)
  ==> dist (A,B) * sin (angle (B,A,C)) / cos (angle (B,A,C)) = dist (C,B) [sufficient2] by MATCH_MP_TAC, sufficient3, fact2;
  dist (A,B) * sin (angle (B,A,C)) / cos (angle (B,A,C)) = dist (C,B) [sufficient] by MATCH_MP_TAC, sufficient2, fact;
qed by REWRITE_TAC [tan], sufficient;
|miz}));;

let TAN_OPPOSITE_OVER_ADJACENT = Miz3_inline.prove
 (`!A B C:real^N.
        orthogonal (A - B) (C - B)
        ==> tan(angle(B,A,C)) = dist(C,B) / dist(A,B)`,
  ("@binding:Multivariate/geom.ml:708:4:TAN_OPPOSITE_OVER_ADJACENT:0", {miz|!(A:real^N) B C. (orthogonal (A - B) (C - B)
==> tan (angle (B,A,C)) = dist (C,B) / dist (A,B))
proof
  let A B C be real^N;
  assume orthogonal (A - B) (C - B) [hyp];
  cases;
  suppose A = B [case_hyp];
  qed by (ASM_REWRITE_TAC [angle; VECTOR_SUB_REFL; vector_angle] THEN REWRITE_TAC [tan; COS_PI2; DIST_REFL; real_div; REAL_INV_0; REAL_MUL_RZERO]), hyp, case_hyp;
  suppose ~(A = B) [case_hyp2];
    tan (angle (B,A,C)) * dist (A,B) = dist (C,B) [sufficient] by (ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN ASM_SIMP_TAC [TAN_OPPOSITE_ADJACENT]), hyp, case_hyp2;
  qed by ASM_SIMP_TAC [REAL_EQ_RDIV_EQ; DIST_POS_LT], hyp, case_hyp2, sufficient;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The law of cosines.                                                       *)
(* ------------------------------------------------------------------------- *)

let LAW_OF_COSINES = Miz3_inline.prove
 (`!A B C:real^N.
        dist(B,C) pow 2 = (dist(A,B) pow 2 + dist(A,C) pow 2) -
                          &2 * dist(A,B) * dist(A,C) * cos(angle(B,A,C))`,
  ("@binding:Multivariate/geom.ml:723:4:LAW_OF_COSINES:0", {miz|!(A:real^N) B C. (dist (B,C) pow 2 =
(dist (A,B) pow 2 + dist (A,C) pow 2) -
&2 * dist (A,B) * dist (A,C) * cos (angle (B,A,C)))
proof
  let A B C be real^N;
qed by (REWRITE_TAC
  [angle; ONCE_REWRITE_RULE [NORM_SUB] dist; GSYM VECTOR_ANGLE; NORM_POW_2] THEN VECTOR_ARITH_TAC);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The law of sines.                                                         *)
(* ------------------------------------------------------------------------- *)

let LAW_OF_SINES = Miz3_inline.prove
 (`!A B C:real^N.
      sin(angle(A,B,C)) * dist(B,C) = sin(angle(B,A,C)) * dist(A,C)`,
  ("@binding:Multivariate/geom.ml:736:4:LAW_OF_SINES:0", {miz|!(A:real^N) (B:real^N) (C:real^N).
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
(* The sum of the angles of a triangle.                                      *)
(* ------------------------------------------------------------------------- *)

let TRIANGLE_ANGLE_SUM_LEMMA = Miz3_inline.prove
 (`!A B C:real^N. ~(A = B) /\ ~(A = C) /\ ~(B = C)
                  ==> cos(angle(B,A,C) + angle(A,B,C) + angle(B,C,A)) = -- &1`,
  ("@binding:Multivariate/geom.ml:761:4:TRIANGLE_ANGLE_SUM_LEMMA:0", {miz|!(A:real^N) B C. (~(A = B) /\ ~(A = C) /\ ~(B = C)
==> cos (angle (B,A,C) + angle (A,B,C) + angle (B,C,A)) = -- &1)
proof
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
      (norm (B - C) pow 2 + norm (A - C) pow 2) -
      &2 * norm (B - C) * norm (A - C) * cos (angle (B,C,A))
  ==> norm (A - C) pow 2 =
      (norm (A - B) pow 2 + norm (B - C) pow 2) -
      &2 * norm (A - B) * norm (B - C) * cos (angle (A,B,C))
  ==> norm (B - C) pow 2 =
      (norm (A - B) pow 2 + norm (A - C) pow 2) -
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
      (norm (B - C) pow 2 + norm (A - C) pow 2) -
      &2 * norm (B - C) * norm (A - C) * cos (angle (B,C,A))
  ==> norm (A - C) pow 2 =
      (norm (A - B) pow 2 + norm (B - C) pow 2) -
      &2 * norm (A - B) * norm (B - C) * cos (angle (A,B,C))
  ==> norm (B - C) pow 2 =
      (norm (A - B) pow 2 + norm (A - C) pow 2) -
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
      (dist (C,B) pow 2 + dist (C,A) pow 2) -
      &2 * dist (C,B) * dist (C,A) * cos (angle (B,C,A))
  ==> dist (A,C) pow 2 =
      (dist (B,A) pow 2 + dist (B,C) pow 2) -
      &2 * dist (B,A) * dist (B,C) * cos (angle (A,B,C))
  ==> dist (B,C) pow 2 =
      (dist (A,B) pow 2 + dist (A,C) pow 2) -
      &2 * dist (A,B) * dist (A,C) * cos (angle (B,A,C))
  ==> ~(norm (A - B) = &0) /\
      ~(norm (A - C) = &0) /\
      ~(norm (B - C) = &0)
  ==> cos (angle (B,A,C) + angle (A,B,C) + angle (B,C,A)) = -- &1 [sufficient8] by REWRITE_TAC [COS_ADD; SIN_ADD; dist; NORM_SUB], sufficient9;
  sin (angle (B,A,C)) * dist (A,C) = sin (angle (A,B,C)) * dist (B,C)
  ==> sin (angle (A,B,C)) * dist (B,C) = sin (angle (B,A,C)) * dist (A,C)
  ==> dist (B,A) pow 2 =
      (dist (C,B) pow 2 + dist (C,A) pow 2) -
      &2 * dist (C,B) * dist (C,A) * cos (angle (B,C,A))
  ==> dist (A,C) pow 2 =
      (dist (B,A) pow 2 + dist (B,C) pow 2) -
      &2 * dist (B,A) * dist (B,C) * cos (angle (A,B,C))
  ==> dist (B,C) pow 2 =
      (dist (A,B) pow 2 + dist (A,C) pow 2) -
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
      (dist (C,B) pow 2 + dist (C,A) pow 2) -
      &2 * dist (C,B) * dist (C,A) * cos (angle (B,C,A))
  ==> dist (A,C) pow 2 =
      (dist (B,A) pow 2 + dist (B,C) pow 2) -
      &2 * dist (B,A) * dist (B,C) * cos (angle (A,B,C))
  ==> dist (B,C) pow 2 =
      (dist (A,B) pow 2 + dist (A,C) pow 2) -
      &2 * dist (A,B) * dist (A,C) * cos (angle (B,A,C))
  ==> ~(norm (A - B) = &0) /\
      ~(norm (A - C) = &0) /\
      ~(norm (B - C) = &0)
  ==> cos (angle (B,A,C) + angle (A,B,C) + angle (B,C,A)) = -- &1 [sufficient6] by MP_TAC
    (ISPECL
       [`B:real^N`; `A:real^N`; `C:real^N`]
       LAW_OF_SINES), sufficient7;
  dist (B,A) pow 2 =
  (dist (C,B) pow 2 + dist (C,A) pow 2) -
  &2 * dist (C,B) * dist (C,A) * cos (angle (B,C,A))
  ==> dist (A,C) pow 2 =
      (dist (B,A) pow 2 + dist (B,C) pow 2) -
      &2 * dist (B,A) * dist (B,C) * cos (angle (A,B,C))
  ==> dist (B,C) pow 2 =
      (dist (A,B) pow 2 + dist (A,C) pow 2) -
      &2 * dist (A,B) * dist (A,C) * cos (angle (B,A,C))
  ==> ~(norm (A - B) = &0) /\
      ~(norm (A - C) = &0) /\
      ~(norm (B - C) = &0)
  ==> cos (angle (B,A,C) + angle (A,B,C) + angle (B,C,A)) = -- &1 [sufficient5] by MP_TAC
    (ISPECL
       [`A:real^N`; `B:real^N`; `C:real^N`]
       LAW_OF_SINES), sufficient6;
  dist (A,C) pow 2 =
  (dist (B,A) pow 2 + dist (B,C) pow 2) -
  &2 * dist (B,A) * dist (B,C) * cos (angle (A,B,C))
  ==> dist (B,C) pow 2 =
      (dist (A,B) pow 2 + dist (A,C) pow 2) -
      &2 * dist (A,B) * dist (A,C) * cos (angle (B,A,C))
  ==> ~(norm (A - B) = &0) /\
      ~(norm (A - C) = &0) /\
      ~(norm (B - C) = &0)
  ==> cos (angle (B,A,C) + angle (A,B,C) + angle (B,C,A)) = -- &1 [sufficient4] by MP_TAC
    (ISPECL
       [`C:real^N`; `B:real^N`; `A:real^N`]
       LAW_OF_COSINES), sufficient5;
  dist (B,C) pow 2 =
  (dist (A,B) pow 2 + dist (A,C) pow 2) -
  &2 * dist (A,B) * dist (A,C) * cos (angle (B,A,C))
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
  ("@binding:Multivariate/geom.ml:777:4:COS_MINUS1_LEMMA:0", {miz|!(x:real).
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

let TRIANGLE_ANGLE_SUM = Miz3_inline.prove
 (`!A B C:real^N. ~(A = B /\ B = C /\ A = C)
                  ==> angle(B,A,C) + angle(A,B,C) + angle(B,C,A) = pi`,
  ("@binding:Multivariate/geom.ml:799:4:TRIANGLE_ANGLE_SUM:0", {miz|!(A:real^N) (B:real^N) (C:real^N).
    ~((A:real^N) = (B:real^N) /\
      (B:real^N) = (C:real^N) /\
      (A:real^N) = (C:real^N))
    ==> (real_add:real->real->real)
        ((angle:real^N#real^N#real^N->real)
        ((B:real^N),(A:real^N),(C:real^N)))
        ((real_add:real->real->real)
         ((angle:real^N#real^N#real^N->real)
         ((A:real^N),(B:real^N),(C:real^N)))
        ((angle:real^N#real^N#real^N->real)
        ((B:real^N),(C:real^N),(A:real^N)))) =
        (pi:real) [1]
proof
  !(B:real^N) (C:real^N) (A:real^N).
      ~((A:real^N) = (B:real^N) /\
        (B:real^N) = (C:real^N) /\
        (A:real^N) = (C:real^N))
      ==> (real_add:real->real->real)
          ((angle:real^N#real^N#real^N->real)
          ((B:real^N),(A:real^N),(C:real^N)))
          ((real_add:real->real->real)
           ((angle:real^N#real^N#real^N->real)
           ((A:real^N),(B:real^N),(C:real^N)))
          ((angle:real^N#real^N#real^N->real)
          ((B:real^N),(C:real^N),(A:real^N)))) =
          (pi:real) [2]
  proof
    let B C A be real^N;
    (A:real^N) = (C:real^N)
    ==> (B:real^N) = (C:real^N)
    ==> (A:real^N) = (B:real^N)
    ==> ~((A:real^N) = (B:real^N) /\
    (B:real^N) = (C:real^N) /\
    (A:real^N) = (C:real^N))
    ==> (real_add:real->real->real)
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(A:real^N),(C:real^N)))
    ((real_add:real->real->real)
    ((angle:real^N#real^N#real^N->real) ((A:real^N),(B:real^N),(C:real^N)))
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(C:real^N),(A:real^N)))) =
    (pi:real) [3]
    proof
      assume (A:real^N) = (C:real^N) [4];
      assume (B:real^N) = (C:real^N) [5];
      assume (A:real^N) = (B:real^N) [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [ANGLE_REFL_MID; ANGLE_REFL; REAL_HALF; REAL_ADD_RID]),6,5,4;
    ~((A:real^N) = (C:real^N))
    ==> (B:real^N) = (C:real^N)
    ==> (A:real^N) = (B:real^N)
    ==> ~((A:real^N) = (B:real^N) /\
    (B:real^N) = (C:real^N) /\
    (A:real^N) = (C:real^N))
    ==> (real_add:real->real->real)
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(A:real^N),(C:real^N)))
    ((real_add:real->real->real)
    ((angle:real^N#real^N#real^N->real) ((A:real^N),(B:real^N),(C:real^N)))
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(C:real^N),(A:real^N)))) =
    (pi:real) [7]
    proof
      assume ~((A:real^N) = (C:real^N)) [8];
      assume (B:real^N) = (C:real^N) [9];
      assume (A:real^N) = (B:real^N) [10];
      ~((C:real^N) = (C:real^N))
      ==> (real_add:real->real->real)
          ((real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2))
          (pi:real) =
          (pi:real) [11]
      proof
        assume ~((C:real^N) = (C:real^N)) [12];
        ~((C:real^N) = (C:real^N))
        ==> (real_add:real->real->real)
            ((real_div:real->real->real) (pi:real)
            ((real_of_num:num->real)2))
            (pi:real) =
            (pi:real) [13] from REWRITE_TAC [REAL_ADD_LID; REAL_HALF];
      qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (POP_ASSUM MP_TAC)),12,13;
      (real_add:real->real->real)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2))
      (pi:real) =
      (pi:real) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),10,9,8,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [ANGLE_REFL_MID; ANGLE_REFL; REAL_HALF; REAL_ADD_RID]),10,9,8,14;
    (A:real^N) = (C:real^N)
    ==> ~((B:real^N) = (C:real^N))
    ==> (A:real^N) = (B:real^N)
    ==> ~((A:real^N) = (B:real^N) /\
    (B:real^N) = (C:real^N) /\
    (A:real^N) = (C:real^N))
    ==> (real_add:real->real->real)
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(A:real^N),(C:real^N)))
    ((real_add:real->real->real)
    ((angle:real^N#real^N#real^N->real) ((A:real^N),(B:real^N),(C:real^N)))
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(C:real^N),(A:real^N)))) =
    (pi:real) [15]
    proof
      assume (A:real^N) = (C:real^N) [16];
      assume ~((B:real^N) = (C:real^N)) [17];
      assume (A:real^N) = (B:real^N) [18];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [ANGLE_REFL_MID; ANGLE_REFL; REAL_HALF; REAL_ADD_RID]),18,17,16;
    ~((A:real^N) = (C:real^N))
    ==> ~((B:real^N) = (C:real^N))
    ==> (A:real^N) = (B:real^N)
    ==> ~((A:real^N) = (B:real^N) /\
    (B:real^N) = (C:real^N) /\
    (A:real^N) = (C:real^N))
    ==> (real_add:real->real->real)
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(A:real^N),(C:real^N)))
    ((real_add:real->real->real)
    ((angle:real^N#real^N#real^N->real) ((A:real^N),(B:real^N),(C:real^N)))
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(C:real^N),(A:real^N)))) =
    (pi:real) [19]
    proof
      assume ~((A:real^N) = (C:real^N)) [20];
      assume ~((B:real^N) = (C:real^N)) [21];
      assume (A:real^N) = (B:real^N) [22];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [ANGLE_REFL_MID; ANGLE_REFL; REAL_HALF; REAL_ADD_RID]),22,21,20;
    (A:real^N) = (C:real^N)
    ==> (B:real^N) = (C:real^N)
    ==> ~((A:real^N) = (B:real^N))
    ==> ~((A:real^N) = (B:real^N) /\
    (B:real^N) = (C:real^N) /\
    (A:real^N) = (C:real^N))
    ==> (real_add:real->real->real)
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(A:real^N),(C:real^N)))
    ((real_add:real->real->real)
    ((angle:real^N#real^N#real^N->real) ((A:real^N),(B:real^N),(C:real^N)))
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(C:real^N),(A:real^N)))) =
    (pi:real) [23]
    proof
      assume (A:real^N) = (C:real^N) [24];
      assume (B:real^N) = (C:real^N) [25];
      assume ~((A:real^N) = (B:real^N)) [26];
      ~((C:real^N) = (C:real^N))
      ==> (real_add:real->real->real)
          ((real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2))
          (pi:real) =
          (pi:real) [27]
      proof
        assume ~((C:real^N) = (C:real^N)) [28];
        ~((C:real^N) = (C:real^N))
        ==> (real_add:real->real->real)
            ((real_div:real->real->real) (pi:real)
            ((real_of_num:num->real)2))
            (pi:real) =
            (pi:real) [29] from REWRITE_TAC [REAL_ADD_LID; REAL_HALF];
      qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (POP_ASSUM MP_TAC)),28,29;
      (real_add:real->real->real)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2))
      (pi:real) =
      (pi:real) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),26,25,24,27;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [ANGLE_REFL_MID; ANGLE_REFL; REAL_HALF; REAL_ADD_RID]),26,25,24,30;
    ~((A:real^N) = (C:real^N))
    ==> (B:real^N) = (C:real^N)
    ==> ~((A:real^N) = (B:real^N))
    ==> ~((A:real^N) = (B:real^N) /\
    (B:real^N) = (C:real^N) /\
    (A:real^N) = (C:real^N))
    ==> (real_add:real->real->real)
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(A:real^N),(C:real^N)))
    ((real_add:real->real->real)
    ((angle:real^N#real^N#real^N->real) ((A:real^N),(B:real^N),(C:real^N)))
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(C:real^N),(A:real^N)))) =
    (pi:real) [31]
    proof
      assume ~((A:real^N) = (C:real^N)) [32];
      assume (B:real^N) = (C:real^N) [33];
      assume ~((A:real^N) = (B:real^N)) [34];
      ~((A:real^N) = (C:real^N))
      ==> ~((A:real^N) = (C:real^N))
      ==> (real_add:real->real->real) ((real_of_num:num->real)0)
          (pi:real) =
          (pi:real) [35] from REWRITE_TAC [REAL_ADD_LID; REAL_HALF];
      (real_add:real->real->real) ((real_of_num:num->real)0) (pi:real) =
      (pi:real) [36]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),32,32,35;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [ANGLE_REFL_MID; ANGLE_REFL; REAL_HALF; REAL_ADD_RID]),34,33,32,36;
    (A:real^N) = (C:real^N)
    ==> ~((B:real^N) = (C:real^N))
    ==> ~((A:real^N) = (B:real^N))
    ==> ~((A:real^N) = (B:real^N) /\
    (B:real^N) = (C:real^N) /\
    (A:real^N) = (C:real^N))
    ==> (real_add:real->real->real)
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(A:real^N),(C:real^N)))
    ((real_add:real->real->real)
    ((angle:real^N#real^N#real^N->real) ((A:real^N),(B:real^N),(C:real^N)))
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(C:real^N),(A:real^N)))) =
    (pi:real) [37]
    proof
      assume (A:real^N) = (C:real^N) [38];
      assume ~((B:real^N) = (C:real^N)) [39];
      assume ~((A:real^N) = (B:real^N)) [40];
      ~((B:real^N) = (C:real^N))
      ==> ~((C:real^N) = (B:real^N))
      ==> (real_add:real->real->real)
          ((real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2))
          ((real_add:real->real->real) ((real_of_num:num->real)0)
          ((real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2))) =
          (pi:real) [41]
      proof
        assume ~((B:real^N) = (C:real^N)) [42];
        assume ~((C:real^N) = (B:real^N)) [43];
        ~((C:real^N) = (B:real^N))
        ==> ~((B:real^N) = (C:real^N))
        ==> (real_add:real->real->real)
            ((real_div:real->real->real) (pi:real)
            ((real_of_num:num->real)2))
            ((real_add:real->real->real) ((real_of_num:num->real)0)
            ((real_div:real->real->real) (pi:real)
            ((real_of_num:num->real)2))) =
            (pi:real) [44] from REWRITE_TAC [REAL_ADD_LID; REAL_HALF];
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),43,42,44;
      (real_add:real->real->real)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2))
      ((real_add:real->real->real) ((real_of_num:num->real)0)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2))) =
      (pi:real) [45]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),40,39,38,41;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [ANGLE_REFL_MID; ANGLE_REFL; REAL_HALF; REAL_ADD_RID]),40,39,38,45;
    ~((A:real^N) = (C:real^N))
    ==> ~((B:real^N) = (C:real^N))
    ==> ~((A:real^N) = (B:real^N))
    ==> ~((A:real^N) = (B:real^N) /\
    (B:real^N) = (C:real^N) /\
    (A:real^N) = (C:real^N))
    ==> (real_add:real->real->real)
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(A:real^N),(C:real^N)))
    ((real_add:real->real->real)
    ((angle:real^N#real^N#real^N->real) ((A:real^N),(B:real^N),(C:real^N)))
    ((angle:real^N#real^N#real^N->real) ((B:real^N),(C:real^N),(A:real^N)))) =
    (pi:real) [46]
    proof
      assume ~((A:real^N) = (C:real^N)) [47];
      assume ~((B:real^N) = (C:real^N)) [48];
      assume ~((A:real^N) = (B:real^N)) [49];
      ~((A:real^N) = (C:real^N))
      ==> ~((B:real^N) = (C:real^N))
      ==> ~((A:real^N) = (B:real^N))
      ==> (real_add:real->real->real)
          ((angle:real^N#real^N#real^N->real)
          ((B:real^N),(A:real^N),(C:real^N)))
          ((real_add:real->real->real)
           ((angle:real^N#real^N#real^N->real)
           ((A:real^N),(B:real^N),(C:real^N)))
          ((angle:real^N#real^N#real^N->real)
          ((B:real^N),(C:real^N),(A:real^N)))) =
          (pi:real) [50]
      proof
        assume ~((A:real^N) = (C:real^N)) [51];
        assume ~((B:real^N) = (C:real^N)) [52];
        assume ~((A:real^N) = (B:real^N)) [53];
        (angle:real^N#real^N#real^N->real)
        ((B:real^N),(C:real^N),(A:real^N)) =
        (pi:real)
        ==> (angle:real^N#real^N#real^N->real)
            ((A:real^N),(B:real^N),(C:real^N)) =
            (pi:real)
        ==> (angle:real^N#real^N#real^N->real)
            ((B:real^N),(A:real^N),(C:real^N)) =
            (pi:real)
        ==> (F:bool) [54]
        proof
          assume (angle:real^N#real^N#real^N->real)
                 ((B:real^N),(C:real^N),(A:real^N)) =
                 (pi:real) [55];
          assume (angle:real^N#real^N#real^N->real)
                 ((A:real^N),(B:real^N),(C:real^N)) =
                 (pi:real) [56];
          assume (angle:real^N#real^N#real^N->real)
                 ((B:real^N),(A:real^N),(C:real^N)) =
                 (pi:real) [57];
          ~((vector_norm:real^N->real)
            ((vector_sub:real^N->real^N->real^N) (A:real^N) (B:real^N)) =
            (real_of_num:num->real)0)
          ==> ~((vector_norm:real^N->real)
                ((vector_sub:real^N->real^N->real^N) (B:real^N)
                (C:real^N)) =
                (real_of_num:num->real)0)
          ==> ~((vector_norm:real^N->real)
                ((vector_sub:real^N->real^N->real^N) (A:real^N)
                (C:real^N)) =
                (real_of_num:num->real)0)
          ==> ~((B:real^N) = (A:real^N)) /\
              ~((C:real^N) = (A:real^N)) /\
              (vector_norm:real^N->real)
              ((vector_sub:real^N->real^N->real^N) (B:real^N)
              (C:real^N)) =
              (real_add:real->real->real)
              ((vector_norm:real^N->real)
              ((vector_sub:real^N->real^N->real^N) (A:real^N)
              (B:real^N)))
              ((vector_norm:real^N->real)
              ((vector_sub:real^N->real^N->real^N) (A:real^N)
              (C:real^N)))
          ==> ~((A:real^N) = (B:real^N)) /\
              ~((C:real^N) = (B:real^N)) /\
              (vector_norm:real^N->real)
              ((vector_sub:real^N->real^N->real^N) (A:real^N)
              (C:real^N)) =
              (real_add:real->real->real)
              ((vector_norm:real^N->real)
              ((vector_sub:real^N->real^N->real^N) (A:real^N)
              (B:real^N)))
              ((vector_norm:real^N->real)
              ((vector_sub:real^N->real^N->real^N) (B:real^N)
              (C:real^N)))
          ==> ~(~((B:real^N) = (C:real^N)) /\
                ~((A:real^N) = (C:real^N)) /\
                (vector_norm:real^N->real)
                ((vector_sub:real^N->real^N->real^N) (A:real^N)
                (B:real^N)) =
                (real_add:real->real->real)
                ((vector_norm:real^N->real)
                ((vector_sub:real^N->real^N->real^N) (B:real^N)
                (C:real^N)))
                ((vector_norm:real^N->real)
                ((vector_sub:real^N->real^N->real^N) (A:real^N)
                (C:real^N)))) [58] from REAL_ARITH_TAC;
          ~((vector_sub:real^N->real^N->real^N) (A:real^N) (B:real^N) =
            (vec:num->real^N) 0)
          ==> ~((vector_sub:real^N->real^N->real^N) (B:real^N)
                (C:real^N) =
                (vec:num->real^N) 0)
          ==> ~((vector_sub:real^N->real^N->real^N) (A:real^N)
                (C:real^N) =
                (vec:num->real^N) 0)
          ==> ~((B:real^N) = (A:real^N)) /\
              ~((C:real^N) = (A:real^N)) /\
              (distance:real^N#real^N->real) ((B:real^N),(C:real^N)) =
              (real_add:real->real->real)
              ((distance:real^N#real^N->real) ((B:real^N),(A:real^N)))
              ((distance:real^N#real^N->real) ((A:real^N),(C:real^N)))
          ==> ~((A:real^N) = (B:real^N)) /\
              ~((C:real^N) = (B:real^N)) /\
              (distance:real^N#real^N->real) ((A:real^N),(C:real^N)) =
              (real_add:real->real->real)
              ((distance:real^N#real^N->real) ((A:real^N),(B:real^N)))
              ((distance:real^N#real^N->real) ((B:real^N),(C:real^N)))
          ==> ~((B:real^N) = (C:real^N)) /\
              ~((A:real^N) = (C:real^N)) /\
              (distance:real^N#real^N->real) ((B:real^N),(A:real^N)) =
              (real_add:real->real->real)
              ((distance:real^N#real^N->real) ((B:real^N),(C:real^N)))
              ((distance:real^N#real^N->real) ((C:real^N),(A:real^N)))
          ==> (F:bool) [59]
            by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM NORM_EQ_0; dist; NORM_SUB]),58;
          ~((B:real^N) = (A:real^N)) /\
          ~((C:real^N) = (A:real^N)) /\
          (distance:real^N#real^N->real) ((B:real^N),(C:real^N)) =
          (real_add:real->real->real)
          ((distance:real^N#real^N->real) ((B:real^N),(A:real^N)))
          ((distance:real^N#real^N->real) ((A:real^N),(C:real^N)))
          ==> ~((A:real^N) = (B:real^N)) /\
              ~((C:real^N) = (B:real^N)) /\
              (distance:real^N#real^N->real) ((A:real^N),(C:real^N)) =
              (real_add:real->real->real)
              ((distance:real^N#real^N->real) ((A:real^N),(B:real^N)))
              ((distance:real^N#real^N->real) ((B:real^N),(C:real^N)))
          ==> ~((B:real^N) = (C:real^N)) /\
              ~((A:real^N) = (C:real^N)) /\
              (distance:real^N#real^N->real) ((B:real^N),(A:real^N)) =
              (real_add:real->real->real)
              ((distance:real^N#real^N->real) ((B:real^N),(C:real^N)))
              ((distance:real^N#real^N->real) ((C:real^N),(A:real^N)))
          ==> (F:bool) [60]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [GSYM VECTOR_SUB_EQ])))),53,52,51,59;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [ANGLE_EQ_PI_DIST])))),53,52,51,57,56,55,60;
        ~((angle:real^N#real^N#real^N->real)
          ((B:real^N),(A:real^N),(C:real^N)) =
          (pi:real) /\
          (angle:real^N#real^N#real^N->real)
          ((A:real^N),(B:real^N),(C:real^N)) =
          (pi:real) /\
          (angle:real^N#real^N#real^N->real)
          ((B:real^N),(C:real^N),(A:real^N)) =
          (pi:real)) [61]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),53,52,51,54;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((angle:real^N#real^N#real^N->real)
        ((B:real^N),(A:real^N),(C:real^N))) /\
        (real_le:real->real->bool)
        ((angle:real^N#real^N#real^N->real)
        ((B:real^N),(A:real^N),(C:real^N)))
        (pi:real) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((angle:real^N#real^N#real^N->real)
        ((A:real^N),(B:real^N),(C:real^N))) /\
        (real_le:real->real->bool)
        ((angle:real^N#real^N#real^N->real)
        ((A:real^N),(B:real^N),(C:real^N)))
        (pi:real) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((angle:real^N#real^N#real^N->real)
        ((B:real^N),(C:real^N),(A:real^N))) /\
        (real_le:real->real->bool)
        ((angle:real^N#real^N#real^N->real)
        ((B:real^N),(C:real^N),(A:real^N)))
        (pi:real) /\
        ~((angle:real^N#real^N#real^N->real)
          ((B:real^N),(A:real^N),(C:real^N)) =
          (pi:real) /\
          (angle:real^N#real^N#real^N->real)
          ((A:real^N),(B:real^N),(C:real^N)) =
          (pi:real) /\
          (angle:real^N#real^N#real^N->real)
          ((B:real^N),(C:real^N),(A:real^N)) =
          (pi:real)) [62]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [ANGLE_RANGE]),53,52,51,61;
        (real_lt:real->real->bool)
        ((real_add:real->real->real)
         ((angle:real^N#real^N#real^N->real)
         ((B:real^N),(A:real^N),(C:real^N)))
        ((real_add:real->real->real)
         ((angle:real^N#real^N#real^N->real)
         ((A:real^N),(B:real^N),(C:real^N)))
        ((angle:real^N#real^N#real^N->real)
        ((B:real^N),(C:real^N),(A:real^N)))))
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        (pi:real)) [63]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "&0 <= x /\\ x <= p /\\ &0 <= y /\\ y <= p /\\ &0 <= z /\\ z <= p /\\\n    ~(x = p /\\ y = p /\\ z = p)\n    ==> x + y + z < &3 * p"))),53,52,51,62;
        (cos:real->real)
        ((real_add:real->real->real)
         ((angle:real^N#real^N#real^N->real)
         ((B:real^N),(A:real^N),(C:real^N)))
        ((real_add:real->real->real)
         ((angle:real^N#real^N#real^N->real)
         ((A:real^N),(B:real^N),(C:real^N)))
        ((angle:real^N#real^N#real^N->real)
        ((B:real^N),(C:real^N),(A:real^N))))) =
        (real_neg:real->real) ((real_of_num:num->real)1) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_add:real->real->real)
         ((angle:real^N#real^N#real^N->real)
         ((B:real^N),(A:real^N),(C:real^N)))
        ((real_add:real->real->real)
         ((angle:real^N#real^N#real^N->real)
         ((A:real^N),(B:real^N),(C:real^N)))
        ((angle:real^N#real^N#real^N->real)
        ((B:real^N),(C:real^N),(A:real^N))))) /\
        (real_lt:real->real->bool)
        ((real_add:real->real->real)
         ((angle:real^N#real^N#real^N->real)
         ((B:real^N),(A:real^N),(C:real^N)))
        ((real_add:real->real->real)
         ((angle:real^N#real^N#real^N->real)
         ((A:real^N),(B:real^N),(C:real^N)))
        ((angle:real^N#real^N#real^N->real)
        ((B:real^N),(C:real^N),(A:real^N)))))
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        (pi:real)) [64]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [TRIANGLE_ANGLE_SUM_LEMMA; REAL_LE_ADD; ANGLE_RANGE]),53,52,51,63;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC COS_MINUS1_LEMMA),53,52,51,64;
      ~((A:real^N) = (B:real^N))
      ==> ~((B:real^N) = (C:real^N))
      ==> ~((A:real^N) = (C:real^N))
      ==> (real_add:real->real->real)
          ((angle:real^N#real^N#real^N->real)
          ((B:real^N),(A:real^N),(C:real^N)))
          ((real_add:real->real->real)
           ((angle:real^N#real^N#real^N->real)
           ((A:real^N),(B:real^N),(C:real^N)))
          ((angle:real^N#real^N#real^N->real)
          ((B:real^N),(C:real^N),(A:real^N)))) =
          (pi:real) [65] by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),50;
      (real_add:real->real->real)
      ((angle:real^N#real^N#real^N->real)
      ((B:real^N),(A:real^N),(C:real^N)))
      ((real_add:real->real->real)
       ((angle:real^N#real^N#real^N->real)
       ((A:real^N),(B:real^N),(C:real^N)))
      ((angle:real^N#real^N#real^N->real)
      ((B:real^N),(C:real^N),(A:real^N)))) =
      (pi:real) [66]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),49,48,47,65;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [ANGLE_REFL_MID; ANGLE_REFL; REAL_HALF; REAL_ADD_RID]),49,48,47,66;
  qed by MIZ3_HOL_BRANCHES [] 8 (MAP_EVERY ASM_CASES_TAC
  [parse_term "A:real^N = B";
  parse_term "B:real^N = C";
  parse_term "A:real^N = C"]),3,7,15,19,23,31,37,46;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A few more lemmas about angles.                                           *)
(* ------------------------------------------------------------------------- *)

let ANGLE_EQ_PI_OTHERS = Miz3_inline.prove
 (`!A B C:real^N.
        angle(A,B,C) = pi
        ==> angle(B,C,A) = &0 /\ angle(A,C,B) = &0 /\
            angle(B,A,C) = &0 /\ angle(C,A,B) = &0`,
  ("@binding:Multivariate/geom.ml:823:4:ANGLE_EQ_PI_OTHERS:0", {miz|!(A:real^N) B C. (angle (A,B,C) = pi
==> angle (B,C,A) = &0 /\
    angle (A,C,B) = &0 /\
    angle (B,A,C) = &0 /\
    angle (C,A,B) = &0)
proof
  let A B C be real^N;
  assume angle (A,B,C) = pi [hyp];
  now [sufficient]
    assume ~(A = B) [hyp2];
    assume ~(C = B) [hyp3];
    assume dist (A,C) = dist (A,B) + dist (B,C) [hyp4];
    thus angle (B,C,A) = &0 /\
    angle (A,C,B) = &0 /\
    angle (B,A,C) = &0 /\
    angle (C,A,B) = &0
    proof
      (&0 <= angle (B,A,C) /\ &0 <= angle (B,C,A)
       ==> angle (B,A,C) = &0 /\ angle (B,C,A) = &0)
      ==> angle (B,C,A) = &0 /\
          angle (A,C,B) = &0 /\
          angle (B,A,C) = &0 /\
          angle (C,A,B) = &0 [sufficient4] by SIMP_TAC [ANGLE_RANGE; ANGLE_SYM];
      angle (B,A,C) + pi + angle (B,C,A) = pi
      ==> angle (B,C,A) = &0 /\
          angle (A,C,B) = &0 /\
          angle (B,A,C) = &0 /\
          angle (C,A,B) = &0 [sufficient3] by DISCH_THEN
        ((o) MP_TAC
           (MATCH_MP
              (REAL_ARITH
                 `x + p + y = p ==> &0 <= x /\ &0 <= y ==> x = &0 /\ y = &0`))), hyp, hyp2, hyp3, hyp4, sufficient4;
      (~(A = B /\ B = C /\ A = C)
       ==> angle (B,A,C) + angle (A,B,C) + angle (B,C,A) = pi)
      ==> angle (B,C,A) = &0 /\
          angle (A,C,B) = &0 /\
          angle (B,A,C) = &0 /\
          angle (C,A,B) = &0 [sufficient2] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, sufficient3;
    qed by MP_TAC
      (ISPECL
         [`A:real^N`; `B:real^N`; `C:real^N`]
         TRIANGLE_ANGLE_SUM), hyp, hyp2, hyp3, hyp4, sufficient2;
  end;
qed by FIRST_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [ANGLE_EQ_PI_DIST])), hyp, sufficient;
|miz}));;

let ANGLE_EQ_0_DIST = Miz3_inline.prove
 (`!A B C:real^N. angle(A,B,C) = &0 <=>
                  ~(A = B) /\ ~(C = B) /\
                  (dist(A,B) = dist(A,C) + dist(C,B) \/
                   dist(B,C) = dist(A,C) + dist(A,B))`,
  ("@binding:Multivariate/geom.ml:835:4:ANGLE_EQ_0_DIST:0", {miz|!(A:real^N) B C. (angle (A,B,C) = &0 <=>
~(A = B) /\
~(C = B) /\
(dist (A,B) = dist (A,C) + dist (C,B) \/
 dist (B,C) = dist (A,C) + dist (A,B)))
proof
  let A B C be real^N;
  cases;
  suppose A = B [case_hyp];
  qed by ASM_REWRITE_TAC [angle; VECTOR_ANGLE_EQ_0; VECTOR_SUB_EQ], case_hyp;
  suppose ~(A = B) [case_hyp2];
    cases;
    suppose B = C [case_hyp3];
    qed by ASM_REWRITE_TAC [angle; VECTOR_ANGLE_EQ_0; VECTOR_SUB_EQ], case_hyp3;
    suppose ~(B = C) [case_hyp4];
      cases;
      suppose A = C [case_hyp5];
      qed by ASM_SIMP_TAC [ANGLE_REFL_MID; DIST_REFL; REAL_ADD_LID], case_hyp4, case_hyp5;
      suppose ~(A = C) [case_hyp6];
        angle (A,B,C) = &0
        ==> ~(A = B) /\
            ~(C = B) /\
            (dist (A,B) = dist (A,C) + dist (C,B) \/
             dist (B,C) = dist (A,C) + dist (A,B)) [forward]
        proof
          now [branch]
            assume norm (A - B) = norm (C - B) [hyp];
            thus norm (A - B) % (C - B) = norm (C - B) % (A - B)
            ==> dist (A,B) = dist (A,C) + dist (C,B) \/
                dist (B,C) = dist (A,C) + dist (A,B) by ASM_REWRITE_TAC
              [VECTOR_MUL_LCANCEL;
              NORM_EQ_0;
              VECTOR_SUB_EQ;
              VECTOR_ARITH `c - b:real^N = a - b <=> a = c`], case_hyp4, case_hyp6, hyp;
          end;
          now [branch2]
            assume norm (A - B) < norm (C - B) [hyp2];
            thus norm (A - B) % (C - B) = norm (C - B) % (A - B)
            ==> dist (A,B) = dist (A,C) + dist (C,B) \/
                dist (B,C) = dist (A,C) + dist (A,B)
            proof
              norm (C - A) % (A - B) = norm (A - B) % (C - A)
              ==> dist (A,B) = dist (A,C) + dist (C,B) \/
                  dist (B,C) = dist (A,C) + dist (A,B) [sufficient4] by SIMP_TAC [GSYM DIST_TRIANGLE_EQ; DIST_SYM];
              (&0 < norm (C - B) - norm (A - B)
               ==> &0 < norm (A - B)
               ==> norm (C - A) % (A - B) = norm (A - B) % (C - A))
              ==> dist (A,B) = dist (A,C) + dist (C,B) \/
                  dist (B,C) = dist (A,C) + dist (A,B) [sufficient3] by ASM_SIMP_TAC [REAL_SUB_LT; NORM_POS_LT; VECTOR_SUB_EQ], case_hyp2, case_hyp4, case_hyp6, hyp2, sufficient4;
              (norm (C - B) - norm (A - B)) % (A - B) = norm (A - B) % (C - A)
              ==> dist (A,B) = dist (A,C) + dist (C,B) \/
                  dist (B,C) = dist (A,C) + dist (A,B) [sufficient2] by DISCH_THEN
                ((o) MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] NORM_CROSS_MULTIPLY))), case_hyp2, case_hyp4, case_hyp6, hyp2, sufficient3;
            qed by ONCE_REWRITE_TAC
              [VECTOR_ARITH
                 `norm(A - B) % (C - B) = norm(C - B) % (A - B) <=>
                  (norm(C - B) - norm(A - B)) % (A - B) = norm(A - B) % (C - A)`], sufficient2;
          end;
          now [branch3]
            assume norm (C - B) < norm (A - B) [hyp3];
            thus norm (A - B) % (C - B) = norm (C - B) % (A - B)
            ==> dist (A,B) = dist (A,C) + dist (C,B) \/
                dist (B,C) = dist (A,C) + dist (A,B)
            proof
              (&0 < norm (A - B) - norm (C - B)
               ==> &0 < norm (C - B)
               ==> norm (A - C) % (C - B) = norm (C - B) % (A - C))
              ==> dist (A,B) = dist (A,C) + dist (C,B) \/
                  dist (B,C) = dist (A,C) + dist (A,B) [sufficient6] by (ASM_SIMP_TAC [REAL_SUB_LT; NORM_POS_LT; VECTOR_SUB_EQ] THEN SIMP_TAC [GSYM DIST_TRIANGLE_EQ]), case_hyp2, case_hyp4, case_hyp6, hyp3;
              (norm (A - B) - norm (C - B)) % (C - B) = norm (C - B) % (A - C)
              ==> dist (A,B) = dist (A,C) + dist (C,B) \/
                  dist (B,C) = dist (A,C) + dist (A,B) [sufficient5] by DISCH_THEN
                ((o) MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] NORM_CROSS_MULTIPLY))), case_hyp2, case_hyp4, case_hyp6, hyp3, sufficient6;
            qed by ONCE_REWRITE_TAC
              [VECTOR_ARITH
                 `norm(A - B) % (C - B) = norm(C - B) % (A - B) <=>
                  (norm(A - B) - norm(C - B)) % (C - B) = norm(C - B) % (A - C)`], sufficient5;
          end;
          norm (A - B) % (C - B) = norm (C - B) % (A - B)
          ==> dist (A,B) = dist (A,C) + dist (C,B) \/
              dist (B,C) = dist (A,C) + dist (A,B) [sufficient] by REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
            (ISPECL [`norm(A - B:real^N)`; `norm(C - B:real^N)`]
               REAL_LT_TOTAL), case_hyp2, case_hyp4, case_hyp6, branch, branch2, branch3;
        qed by ASM_REWRITE_TAC [angle; VECTOR_ANGLE_EQ_0; VECTOR_SUB_EQ], case_hyp2, case_hyp4, case_hyp6, sufficient;
        ~(A = B) /\
        ~(C = B) /\
        (dist (A,B) = dist (A,C) + dist (C,B) \/
         dist (B,C) = dist (A,C) + dist (A,B))
        ==> angle (A,B,C) = &0 [backward]
        proof
          now [first]
            assume ~(C = B) [hyp4];
            assume dist (A,B) = dist (A,C) + dist (C,B) [hyp5];
            thus angle (A,B,C) = &0
            proof
              angle (A,C,B) = pi ==> angle (A,B,C) = &0 [sufficient8] by (DISCH_THEN ((o) MP_TAC (MATCH_MP ANGLE_EQ_PI_OTHERS)) THEN SIMP_TAC []), case_hyp2, case_hyp4, case_hyp6, hyp4, hyp5;
              (angle (A,C,B) = pi <=>
               ~(A = C) /\ ~(B = C) /\ dist (A,B) = dist (A,C) + dist (C,B))
              ==> angle (A,B,C) = &0 [sufficient7] by ASM_REWRITE_TAC [], case_hyp2, case_hyp4, case_hyp6, hyp4, hyp5, sufficient8;
            qed by MP_TAC
              (ISPECL
                 [`A:real^N`; `C:real^N`; `B:real^N`]
                 ANGLE_EQ_PI_DIST), case_hyp2, case_hyp4, case_hyp6, hyp4, hyp5, sufficient7;
          end;
          now [second]
            assume ~(C = B) [hyp6];
            assume dist (B,C) = dist (A,C) + dist (A,B) [hyp7];
            thus angle (A,B,C) = &0
            proof
              angle (B,A,C) = pi ==> angle (A,B,C) = &0 [sufficient11] by (DISCH_THEN ((o) MP_TAC (MATCH_MP ANGLE_EQ_PI_OTHERS)) THEN SIMP_TAC []), case_hyp2, case_hyp4, case_hyp6, hyp6, hyp7;
              (angle (B,A,C) = pi <=>
               dist (A,C) + dist (A,B) = dist (B,A) + dist (A,C))
              ==> angle (A,B,C) = &0 [sufficient10] by REWRITE_TAC [DIST_SYM; REAL_ADD_AC], sufficient11;
              (angle (B,A,C) = pi <=>
               ~(B = A) /\ ~(C = A) /\ dist (B,C) = dist (B,A) + dist (A,C))
              ==> angle (A,B,C) = &0 [sufficient9] by ASM_REWRITE_TAC [], case_hyp2, case_hyp4, case_hyp6, hyp6, hyp7, sufficient10;
            qed by MP_TAC
              (ISPECL
                 [`B:real^N`; `A:real^N`; `C:real^N`]
                 ANGLE_EQ_PI_DIST), case_hyp2, case_hyp4, case_hyp6, hyp6, hyp7, sufficient9;
          end;
        qed by STRIP_TAC, case_hyp2, case_hyp4, case_hyp6, first, second;
      qed by EQ_TAC, forward, backward;
    end;
  end;
end;
|miz}));;

let ANGLE_EQ_0_DIST_ABS = Miz3_inline.prove
 (`!A B C:real^N. angle(A,B,C) = &0 <=>
                  ~(A = B) /\ ~(C = B) /\
                   dist(A,C) = abs(dist(A,B) - dist(C,B))`,
  ("@binding:Multivariate/geom.ml:872:4:ANGLE_EQ_0_DIST_ABS:0", {miz|!(A:real^N) B C. (angle (A,B,C) = &0 <=>
~(A = B) /\ ~(C = B) /\ dist (A,C) = abs (dist (A,B) - dist (C,B)))
proof
  let A B C be real^N;
  &0 <= dist (A,C)
  ==> (dist (A,B) = dist (A,C) + dist (C,B) \/
       dist (B,C) = dist (A,C) + dist (A,B) <=>
       dist (A,C) = abs (dist (A,B) - dist (C,B))) [sufficient4] by (REWRITE_TAC [DIST_SYM] THEN REAL_ARITH_TAC);
  dist (A,B) = dist (A,C) + dist (C,B) \/
  dist (B,C) = dist (A,C) + dist (A,B) <=>
  dist (A,C) = abs (dist (A,B) - dist (C,B)) [sufficient3] by MP_TAC (ISPECL [`A:real^N`; `C:real^N`] DIST_POS_LE), sufficient4;
  ~(C = B) /\
  (dist (A,B) = dist (A,C) + dist (C,B) \/
   dist (B,C) = dist (A,C) + dist (A,B)) <=>
  ~(C = B) /\ dist (A,C) = abs (dist (A,B) - dist (C,B)) [sufficient2] by AP_TERM_TAC, sufficient3;
  ~(A = B) /\
  ~(C = B) /\
  (dist (A,B) = dist (A,C) + dist (C,B) \/
   dist (B,C) = dist (A,C) + dist (A,B)) <=>
  ~(A = B) /\ ~(C = B) /\ dist (A,C) = abs (dist (A,B) - dist (C,B)) [sufficient] by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [ANGLE_EQ_0_DIST], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some rules for congruent triangles (not necessarily in the same real^N).  *)
(* ------------------------------------------------------------------------- *)

let CONGRUENT_TRIANGLES_SSS = Miz3_inline.prove
 (`!A B C:real^M A' B' C':real^N.
        dist(A,B) = dist(A',B') /\
        dist(B,C) = dist(B',C') /\
        dist(C,A) = dist(C',A')
        ==> angle(A,B,C) = angle(A',B',C')`,
  ("@binding:Multivariate/geom.ml:885:4:CONGRUENT_TRIANGLES_SSS:0", {miz|!(A:real^M) (B:real^M) (C:real^M) (A':real^N) (B':real^N) (C':real^N).
    (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
    (distance:real^N#real^N->real) ((A':real^N),(B':real^N)) /\
    (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
    (distance:real^N#real^N->real) ((B':real^N),(C':real^N)) /\
    (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
    (distance:real^N#real^N->real) ((C':real^N),(A':real^N))
    ==> (angle:real^M#real^M#real^M->real)
        ((A:real^M),(B:real^M),(C:real^M)) =
        (angle:real^N#real^N#real^N->real)
        ((A':real^N),(B':real^N),(C':real^N)) [1]
proof
  let A B C be real^M;
  let A' B' C' be real^N;
  (distance:real^N#real^N->real) ((B':real^N),(C':real^N)) =
  (real_of_num:num->real)0
  ==> (distance:real^N#real^N->real) ((A':real^N),(B':real^N)) =
      (real_of_num:num->real)0
  ==> (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
      (distance:real^N#real^N->real) ((A':real^N),(B':real^N)) /\
      (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
      (distance:real^N#real^N->real) ((B':real^N),(C':real^N)) /\
      (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
      (distance:real^N#real^N->real) ((C':real^N),(A':real^N))
  ==> (angle:real^M#real^M#real^M->real)
      ((A:real^M),(B:real^M),(C:real^M)) =
      (angle:real^N#real^N#real^N->real)
      ((A':real^N),(B':real^N),(C':real^N)) [2]
  proof
    assume (distance:real^N#real^N->real) ((B':real^N),(C':real^N)) =
           (real_of_num:num->real)0 [3];
    assume (distance:real^N#real^N->real) ((A':real^N),(B':real^N)) =
           (real_of_num:num->real)0 [4];
    (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
    (distance:real^N#real^N->real) ((C':real^N),(A':real^N))
    ==> (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
    (real_of_num:num->real)0
    ==> (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
    (real_of_num:num->real)0
    ==> (angle:real^M#real^M#real^M->real) ((A:real^M),(B:real^M),(C:real^M)) =
    (angle:real^N#real^N#real^N->real) ((A':real^N),(B':real^N),(C':real^N)) [5]
    proof
      assume (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
             (distance:real^N#real^N->real) ((C':real^N),(A':real^N)) [6];
      assume (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
             (real_of_num:num->real)0 [7];
      assume (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
             (real_of_num:num->real)0 [8];
      (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
      (distance:real^N#real^N->real) ((C':real^N),(A':real^N))
      ==> (B:real^M) = (C:real^M)
      ==> (A:real^M) = (B:real^M)
      ==> (B':real^N) = (C':real^N)
      ==> (A':real^N) = (B':real^N)
      ==> (angle:real^M#real^M#real^M->real)
          ((A:real^M),(B:real^M),(C:real^M)) =
          (angle:real^N#real^N#real^N->real)
          ((A':real^N),(B':real^N),(C':real^N)) [9]
      proof
        assume (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
               (distance:real^N#real^N->real) ((C':real^N),(A':real^N)) [10];
        assume (B:real^M) = (C:real^M) [11];
        assume (A:real^M) = (B:real^M) [12];
        assume (B':real^N) = (C':real^N) [13];
        assume (A':real^N) = (B':real^N) [14];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [ANGLE_REFL_MID; ANGLE_REFL]),14,13,12,11,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DIST_EQ_0])),4,3,8,7,6,9;
    (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
    (real_of_num:num->real)0 /\
    (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
    (real_of_num:num->real)0 /\
    (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
    (distance:real^N#real^N->real) ((C':real^N),(A':real^N))
    ==> (angle:real^M#real^M#real^M->real) ((A:real^M),(B:real^M),(C:real^M)) =
    (angle:real^N#real^N#real^N->real) ((A':real^N),(B':real^N),(C':real^N)) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,15;
  ~((distance:real^N#real^N->real) ((B':real^N),(C':real^N)) =
    (real_of_num:num->real)0)
  ==> (distance:real^N#real^N->real) ((A':real^N),(B':real^N)) =
      (real_of_num:num->real)0
  ==> (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
      (distance:real^N#real^N->real) ((A':real^N),(B':real^N)) /\
      (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
      (distance:real^N#real^N->real) ((B':real^N),(C':real^N)) /\
      (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
      (distance:real^N#real^N->real) ((C':real^N),(A':real^N))
  ==> (angle:real^M#real^M#real^M->real)
      ((A:real^M),(B:real^M),(C:real^M)) =
      (angle:real^N#real^N#real^N->real)
      ((A':real^N),(B':real^N),(C':real^N)) [16]
  proof
    assume ~((distance:real^N#real^N->real) ((B':real^N),(C':real^N)) =
             (real_of_num:num->real)0) [17];
    assume (distance:real^N#real^N->real) ((A':real^N),(B':real^N)) =
           (real_of_num:num->real)0 [18];
    (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
    (distance:real^N#real^N->real) ((C':real^N),(A':real^N))
    ==> (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
    (distance:real^N#real^N->real) ((B':real^N),(C':real^N))
    ==> (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
    (real_of_num:num->real)0
    ==> (angle:real^M#real^M#real^M->real) ((A:real^M),(B:real^M),(C:real^M)) =
    (angle:real^N#real^N#real^N->real) ((A':real^N),(B':real^N),(C':real^N)) [19]
    proof
      assume (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
             (distance:real^N#real^N->real) ((C':real^N),(A':real^N)) [20];
      assume (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
             (distance:real^N#real^N->real) ((B':real^N),(C':real^N)) [21];
      assume (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
             (real_of_num:num->real)0 [22];
      (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
      (distance:real^N#real^N->real) ((C':real^N),(A':real^N))
      ==> (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
          (distance:real^N#real^N->real) ((B':real^N),(C':real^N))
      ==> (A:real^M) = (B:real^M)
      ==> ~((B':real^N) = (C':real^N))
      ==> (A':real^N) = (B':real^N)
      ==> (angle:real^M#real^M#real^M->real)
          ((A:real^M),(B:real^M),(C:real^M)) =
          (angle:real^N#real^N#real^N->real)
          ((A':real^N),(B':real^N),(C':real^N)) [23]
      proof
        assume (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
               (distance:real^N#real^N->real) ((C':real^N),(A':real^N)) [24];
        assume (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
               (distance:real^N#real^N->real) ((B':real^N),(C':real^N)) [25];
        assume (A:real^M) = (B:real^M) [26];
        assume ~((B':real^N) = (C':real^N)) [27];
        assume (A':real^N) = (B':real^N) [28];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [ANGLE_REFL_MID; ANGLE_REFL]),28,27,26,25,24;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DIST_EQ_0])),18,17,22,21,20,23;
    (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
    (real_of_num:num->real)0 /\
    (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
    (distance:real^N#real^N->real) ((B':real^N),(C':real^N)) /\
    (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
    (distance:real^N#real^N->real) ((C':real^N),(A':real^N))
    ==> (angle:real^M#real^M#real^M->real) ((A:real^M),(B:real^M),(C:real^M)) =
    (angle:real^N#real^N#real^N->real) ((A':real^N),(B':real^N),(C':real^N)) [29]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),18,17,19;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),18,17,29;
  (distance:real^N#real^N->real) ((B':real^N),(C':real^N)) =
  (real_of_num:num->real)0
  ==> ~((distance:real^N#real^N->real) ((A':real^N),(B':real^N)) =
        (real_of_num:num->real)0)
  ==> (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
      (distance:real^N#real^N->real) ((A':real^N),(B':real^N)) /\
      (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
      (distance:real^N#real^N->real) ((B':real^N),(C':real^N)) /\
      (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
      (distance:real^N#real^N->real) ((C':real^N),(A':real^N))
  ==> (angle:real^M#real^M#real^M->real)
      ((A:real^M),(B:real^M),(C:real^M)) =
      (angle:real^N#real^N#real^N->real)
      ((A':real^N),(B':real^N),(C':real^N)) [30]
  proof
    assume (distance:real^N#real^N->real) ((B':real^N),(C':real^N)) =
           (real_of_num:num->real)0 [31];
    assume ~((distance:real^N#real^N->real) ((A':real^N),(B':real^N)) =
             (real_of_num:num->real)0) [32];
    (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
    (distance:real^N#real^N->real) ((C':real^N),(A':real^N))
    ==> (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
    (real_of_num:num->real)0
    ==> (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
    (distance:real^N#real^N->real) ((A':real^N),(B':real^N))
    ==> (angle:real^M#real^M#real^M->real) ((A:real^M),(B:real^M),(C:real^M)) =
    (angle:real^N#real^N#real^N->real) ((A':real^N),(B':real^N),(C':real^N)) [33]
    proof
      assume (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
             (distance:real^N#real^N->real) ((C':real^N),(A':real^N)) [34];
      assume (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
             (real_of_num:num->real)0 [35];
      assume (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
             (distance:real^N#real^N->real) ((A':real^N),(B':real^N)) [36];
      (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
      (distance:real^N#real^N->real) ((C':real^N),(A':real^N))
      ==> (B:real^M) = (C:real^M)
      ==> (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
          (distance:real^N#real^N->real) ((A':real^N),(B':real^N))
      ==> (B':real^N) = (C':real^N)
      ==> ~((A':real^N) = (B':real^N))
      ==> (angle:real^M#real^M#real^M->real)
          ((A:real^M),(B:real^M),(C:real^M)) =
          (angle:real^N#real^N#real^N->real)
          ((A':real^N),(B':real^N),(C':real^N)) [37]
      proof
        assume (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
               (distance:real^N#real^N->real) ((C':real^N),(A':real^N)) [38];
        assume (B:real^M) = (C:real^M) [39];
        assume (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
               (distance:real^N#real^N->real) ((A':real^N),(B':real^N)) [40];
        assume (B':real^N) = (C':real^N) [41];
        assume ~((A':real^N) = (B':real^N)) [42];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [ANGLE_REFL_MID; ANGLE_REFL]),42,41,40,39,38;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DIST_EQ_0])),32,31,36,35,34,37;
    (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
    (distance:real^N#real^N->real) ((A':real^N),(B':real^N)) /\
    (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
    (real_of_num:num->real)0 /\
    (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
    (distance:real^N#real^N->real) ((C':real^N),(A':real^N))
    ==> (angle:real^M#real^M#real^M->real) ((A:real^M),(B:real^M),(C:real^M)) =
    (angle:real^N#real^N#real^N->real) ((A':real^N),(B':real^N),(C':real^N)) [43]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),32,31,33;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),32,31,43;
  ~((distance:real^N#real^N->real) ((B':real^N),(C':real^N)) =
    (real_of_num:num->real)0)
  ==> ~((distance:real^N#real^N->real) ((A':real^N),(B':real^N)) =
        (real_of_num:num->real)0)
  ==> (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
      (distance:real^N#real^N->real) ((A':real^N),(B':real^N)) /\
      (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
      (distance:real^N#real^N->real) ((B':real^N),(C':real^N)) /\
      (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
      (distance:real^N#real^N->real) ((C':real^N),(A':real^N))
  ==> (angle:real^M#real^M#real^M->real)
      ((A:real^M),(B:real^M),(C:real^M)) =
      (angle:real^N#real^N#real^N->real)
      ((A':real^N),(B':real^N),(C':real^N)) [44]
  proof
    assume ~((distance:real^N#real^N->real) ((B':real^N),(C':real^N)) =
             (real_of_num:num->real)0) [45];
    assume ~((distance:real^N#real^N->real) ((A':real^N),(B':real^N)) =
             (real_of_num:num->real)0) [46];
    (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
    (distance:real^N#real^N->real) ((C':real^N),(A':real^N))
    ==> (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
    (distance:real^N#real^N->real) ((B':real^N),(C':real^N))
    ==> (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
    (distance:real^N#real^N->real) ((A':real^N),(B':real^N))
    ==> (angle:real^M#real^M#real^M->real) ((A:real^M),(B:real^M),(C:real^M)) =
    (angle:real^N#real^N#real^N->real) ((A':real^N),(B':real^N),(C':real^N)) [47]
    proof
      assume (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
             (distance:real^N#real^N->real) ((C':real^N),(A':real^N)) [48];
      assume (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
             (distance:real^N#real^N->real) ((B':real^N),(C':real^N)) [49];
      assume (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
             (distance:real^N#real^N->real) ((A':real^N),(B':real^N)) [50];
      (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
      (distance:real^N#real^N->real) ((C':real^N),(A':real^N))
      ==> (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
          (distance:real^N#real^N->real) ((B':real^N),(C':real^N))
      ==> (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
          (distance:real^N#real^N->real) ((A':real^N),(B':real^N))
      ==> ~((B':real^N) = (C':real^N))
      ==> ~((A':real^N) = (B':real^N))
      ==> (angle:real^M#real^M#real^M->real)
          ((A:real^M),(B:real^M),(C:real^M)) =
          (angle:real^N#real^N#real^N->real)
          ((A':real^N),(B':real^N),(C':real^N)) [51]
      proof
        assume (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
               (distance:real^N#real^N->real) ((C':real^N),(A':real^N)) [52];
        assume (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
               (distance:real^N#real^N->real) ((B':real^N),(C':real^N)) [53];
        assume (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
               (distance:real^N#real^N->real) ((A':real^N),(B':real^N)) [54];
        assume ~((B':real^N) = (C':real^N)) [55];
        assume ~((A':real^N) = (B':real^N)) [56];
        ~((distance:real^N#real^N->real) ((A':real^N),(B':real^N)) =
          (real_of_num:num->real)0)
        ==> ~((distance:real^N#real^N->real) ((B':real^N),(C':real^N)) =
              (real_of_num:num->real)0)
        ==> (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
            (distance:real^N#real^N->real) ((A':real^N),(B':real^N))
        ==> (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
            (distance:real^N#real^N->real) ((B':real^N),(C':real^N))
        ==> (distance:real^M#real^M->real) ((A:real^M),(C:real^M)) =
            (distance:real^N#real^N->real) ((A':real^N),(C':real^N))
        ==> (real_pow:real->num->real)
            ((distance:real^N#real^N->real) ((A':real^N),(C':real^N)))
            2 =
            (real_sub:real->real->real)
            ((real_add:real->real->real)
             ((real_pow:real->num->real)
              ((distance:real^N#real^N->real)
              ((A':real^N),(B':real^N)))
             2)
            ((real_pow:real->num->real)
             ((distance:real^N#real^N->real) ((B':real^N),(C':real^N)))
            2))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_mul:real->real->real)
             ((distance:real^N#real^N->real) ((A':real^N),(B':real^N)))
            ((real_mul:real->real->real)
             ((distance:real^N#real^N->real) ((B':real^N),(C':real^N)))
            ((cos:real->real)
            ((angle:real^N#real^N#real^N->real)
            ((A':real^N),(B':real^N),(C':real^N)))))))
        ==> (real_pow:real->num->real)
            ((distance:real^M#real^M->real) ((A:real^M),(C:real^M)))
            2 =
            (real_sub:real->real->real)
            ((real_add:real->real->real)
             ((real_pow:real->num->real)
              ((distance:real^M#real^M->real) ((A:real^M),(B:real^M)))
             2)
            ((real_pow:real->num->real)
             ((distance:real^M#real^M->real) ((B:real^M),(C:real^M)))
            2))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_mul:real->real->real)
             ((distance:real^M#real^M->real) ((A:real^M),(B:real^M)))
            ((real_mul:real->real->real)
             ((distance:real^M#real^M->real) ((B:real^M),(C:real^M)))
            ((cos:real->real)
            ((angle:real^M#real^M#real^M->real)
            ((A:real^M),(B:real^M),(C:real^M)))))))
        ==> (cos:real->real)
            ((angle:real^M#real^M#real^M->real)
            ((A:real^M),(B:real^M),(C:real^M))) =
            (cos:real->real)
            ((angle:real^N#real^N#real^N->real)
            ((A':real^N),(B':real^N),(C':real^N))) [57]
          from CONV_TAC REAL_FIELD;
        ~((A':real^N) = (B':real^N))
        ==> ~((B':real^N) = (C':real^N))
        ==> (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
            (distance:real^N#real^N->real) ((A':real^N),(B':real^N))
        ==> (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
            (distance:real^N#real^N->real) ((B':real^N),(C':real^N))
        ==> (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
            (distance:real^N#real^N->real) ((C':real^N),(A':real^N))
        ==> (real_pow:real->num->real)
            ((distance:real^N#real^N->real) ((A':real^N),(C':real^N)))
            2 =
            (real_sub:real->real->real)
            ((real_add:real->real->real)
             ((real_pow:real->num->real)
              ((distance:real^N#real^N->real)
              ((B':real^N),(A':real^N)))
             2)
            ((real_pow:real->num->real)
             ((distance:real^N#real^N->real) ((B':real^N),(C':real^N)))
            2))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_mul:real->real->real)
             ((distance:real^N#real^N->real) ((B':real^N),(A':real^N)))
            ((real_mul:real->real->real)
             ((distance:real^N#real^N->real) ((B':real^N),(C':real^N)))
            ((cos:real->real)
            ((angle:real^N#real^N#real^N->real)
            ((A':real^N),(B':real^N),(C':real^N)))))))
        ==> (real_pow:real->num->real)
            ((distance:real^M#real^M->real) ((A:real^M),(C:real^M)))
            2 =
            (real_sub:real->real->real)
            ((real_add:real->real->real)
             ((real_pow:real->num->real)
              ((distance:real^M#real^M->real) ((B:real^M),(A:real^M)))
             2)
            ((real_pow:real->num->real)
             ((distance:real^M#real^M->real) ((B:real^M),(C:real^M)))
            2))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_mul:real->real->real)
             ((distance:real^M#real^M->real) ((B:real^M),(A:real^M)))
            ((real_mul:real->real->real)
             ((distance:real^M#real^M->real) ((B:real^M),(C:real^M)))
            ((cos:real->real)
            ((angle:real^M#real^M#real^M->real)
            ((A:real^M),(B:real^M),(C:real^M)))))))
        ==> (cos:real->real)
            ((angle:real^M#real^M#real^M->real)
            ((A:real^M),(B:real^M),(C:real^M))) =
            (cos:real->real)
            ((angle:real^N#real^N#real^N->real)
            ((A':real^N),(B':real^N),(C':real^N))) [58]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM DIST_EQ_0; DIST_SYM]),57;
        (real_pow:real->num->real)
        ((distance:real^N#real^N->real) ((A':real^N),(C':real^N)))
        2 =
        (real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_pow:real->num->real)
          ((distance:real^N#real^N->real) ((B':real^N),(A':real^N)))
         2)
        ((real_pow:real->num->real)
         ((distance:real^N#real^N->real) ((B':real^N),(C':real^N)))
        2))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_mul:real->real->real)
         ((distance:real^N#real^N->real) ((B':real^N),(A':real^N)))
        ((real_mul:real->real->real)
         ((distance:real^N#real^N->real) ((B':real^N),(C':real^N)))
        ((cos:real->real)
        ((angle:real^N#real^N#real^N->real)
        ((A':real^N),(B':real^N),(C':real^N)))))))
        ==> (real_pow:real->num->real)
            ((distance:real^M#real^M->real) ((A:real^M),(C:real^M)))
            2 =
            (real_sub:real->real->real)
            ((real_add:real->real->real)
             ((real_pow:real->num->real)
              ((distance:real^M#real^M->real) ((B:real^M),(A:real^M)))
             2)
            ((real_pow:real->num->real)
             ((distance:real^M#real^M->real) ((B:real^M),(C:real^M)))
            2))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_mul:real->real->real)
             ((distance:real^M#real^M->real) ((B:real^M),(A:real^M)))
            ((real_mul:real->real->real)
             ((distance:real^M#real^M->real) ((B:real^M),(C:real^M)))
            ((cos:real->real)
            ((angle:real^M#real^M#real^M->real)
            ((A:real^M),(B:real^M),(C:real^M)))))))
        ==> (cos:real->real)
            ((angle:real^M#real^M#real^M->real)
            ((A:real^M),(B:real^M),(C:real^M))) =
            (cos:real->real)
            ((angle:real^N#real^N#real^N->real)
            ((A':real^N),(B':real^N),(C':real^N))) [59]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),56,55,54,53,52,58;
        (real_pow:real->num->real)
        ((distance:real^M#real^M->real) ((A:real^M),(C:real^M)))
        2 =
        (real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_pow:real->num->real)
          ((distance:real^M#real^M->real) ((B:real^M),(A:real^M)))
         2)
        ((real_pow:real->num->real)
         ((distance:real^M#real^M->real) ((B:real^M),(C:real^M)))
        2))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_mul:real->real->real)
         ((distance:real^M#real^M->real) ((B:real^M),(A:real^M)))
        ((real_mul:real->real->real)
         ((distance:real^M#real^M->real) ((B:real^M),(C:real^M)))
        ((cos:real->real)
        ((angle:real^M#real^M#real^M->real)
        ((A:real^M),(B:real^M),(C:real^M)))))))
        ==> (cos:real->real)
            ((angle:real^M#real^M#real^M->real)
            ((A:real^M),(B:real^M),(C:real^M))) =
            (cos:real->real)
            ((angle:real^N#real^N#real^N->real)
            ((A':real^N),(B':real^N),(C':real^N))) [60] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "B':real^N"; parse_term "A':real^N"; parse_term "C':real^N"]
     LAW_OF_COSINES)),56,55,54,53,52,59;
        (cos:real->real)
        ((angle:real^M#real^M#real^M->real)
        ((A:real^M),(B:real^M),(C:real^M))) =
        (cos:real->real)
        ((angle:real^N#real^N#real^N->real)
        ((A':real^N),(B':real^N),(C':real^N))) [61] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "B:real^M"; parse_term "A:real^M"; parse_term "C:real^M"]
     LAW_OF_COSINES)),56,55,54,53,52,60;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM COS_ANGLE_EQ]),56,55,54,53,52,61;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DIST_EQ_0])),46,45,50,49,48,51;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),46,45,47;
qed by MIZ3_HOL_BRANCHES [] 4 (MAP_EVERY ASM_CASES_TAC
  [parse_term "dist(A':real^N,B') = &0";
  parse_term "dist(B':real^N,C') = &0"]),2,16,30,44;
|miz}));;

let CONGRUENT_TRIANGLES_SAS = Miz3_inline.prove
 (`!A B C:real^M A' B' C':real^N.
        dist(A,B) = dist(A',B') /\
        angle(A,B,C) = angle(A',B',C') /\
        dist(B,C) = dist(B',C')
        ==> dist(A,C) = dist(A',C')`,
  ("@binding:Multivariate/geom.ml:902:4:CONGRUENT_TRIANGLES_SAS:0", {miz|!(A:real^M) B C (A':real^N) B' C'. (dist (A,B) = dist (A',B') /\
angle (A,B,C) = angle (A',B',C') /\
dist (B,C) = dist (B',C')
==> dist (A,C) = dist (A',C'))
proof
  let A B C be real^M;
  let A' B' C' be real^N;
  assume dist (A,B) = dist (A',B') /\
  angle (A,B,C) = angle (A',B',C') /\
  dist (B,C) = dist (B',C') [hyp];
  dist (B,A) = dist (B',A') [branch] by ASM_MESON_TAC [DIST_SYM], hyp;
  2 = 2 [branch2] by ASM_MESON_TAC [DIST_SYM], hyp;
  2 = 2 [branch3] by ASM_MESON_TAC [DIST_SYM], hyp;
  &2 = &2 [branch4] by ASM_MESON_TAC [DIST_SYM], hyp;
  dist (B,A) = dist (B',A') [branch5] by ASM_MESON_TAC [DIST_SYM], hyp;
  cos (angle (A,B,C)) = cos (angle (A',B',C')) [branch6] by ASM_MESON_TAC [DIST_SYM], hyp;
  (dist (B,A) pow 2 + dist (B,C) pow 2) -
  &2 * dist (B,A) * dist (B,C) * cos (angle (A,B,C)) =
  (dist (B',A') pow 2 + dist (B',C') pow 2) -
  &2 * dist (B',A') * dist (B',C') * cos (angle (A',B',C')) [sufficient4] by REPEAT BINOP_TAC, hyp, branch, branch2, branch3, branch4, branch5, branch6;
  dist (A',C') pow 2 =
  (dist (B',A') pow 2 + dist (B',C') pow 2) -
  &2 * dist (B',A') * dist (B',C') * cos (angle (A',B',C'))
  ==> dist (A,C) pow 2 =
      (dist (B,A) pow 2 + dist (B,C) pow 2) -
      &2 * dist (B,A) * dist (B,C) * cos (angle (A,B,C))
  ==> dist (A,C) pow 2 = dist (A',C') pow 2 [sufficient3] by REPEAT (DISCH_THEN SUBST1_TAC), hyp, sufficient4;
  dist (A,C) pow 2 =
  (dist (B,A) pow 2 + dist (B,C) pow 2) -
  &2 * dist (B,A) * dist (B,C) * cos (angle (A,B,C))
  ==> dist (A,C) pow 2 = dist (A',C') pow 2 [sufficient2] by MP_TAC
    (ISPECL
       [`B':real^N`; `A':real^N`; `C':real^N`]
       LAW_OF_COSINES), hyp, sufficient3;
  dist (A,C) pow 2 = dist (A',C') pow 2 [sufficient] by MP_TAC
    (ISPECL
       [`B:real^M`; `A:real^M`; `C:real^M`]
       LAW_OF_COSINES), hyp, sufficient2;
qed by REWRITE_TAC [DIST_EQ], sufficient;
|miz}));;

let CONGRUENT_TRIANGLES_AAS = Miz3_inline.prove
 (`!A B C:real^M A' B' C':real^N.
        angle(A,B,C) = angle(A',B',C') /\
        angle(B,C,A) = angle(B',C',A') /\
        dist(A,B) = dist(A',B') /\
        ~(collinear {A,B,C})
        ==> dist(A,C) = dist(A',C') /\ dist(B,C) = dist(B',C')`,
  ("@binding:Multivariate/geom.ml:914:4:CONGRUENT_TRIANGLES_AAS:0", {miz|!(A:real^M) B C (A':real^N) B' C'. (angle (A,B,C) = angle (A',B',C') /\
angle (B,C,A) = angle (B',C',A') /\
dist (A,B) = dist (A',B') /\
~collinear {A, B, C}
==> dist (A,C) = dist (A',C') /\ dist (B,C) = dist (B',C'))
proof
  let A B C be real^M;
  let A' B' C' be real^N;
  cases;
  suppose A = B [case_hyp];
    angle (B,B,C) = angle (A',B',C') /\
    angle (B,C,B) = angle (B',C',A') /\
    dist (B,B) = dist (A',B') /\
    ~collinear {B, B, C}
    ==> dist (B,C) = dist (A',C') /\ dist (B,C) = dist (B',C') [sufficient] by REWRITE_TAC [INSERT_AC; COLLINEAR_2];
  qed by FIRST_X_ASSUM SUBST_ALL_TAC, case_hyp, sufficient;
  suppose ~(A = B) [case_hyp2];
    assume angle (A,B,C) = angle (A',B',C') /\
    angle (B,C,A) = angle (B',C',A') /\
    dist (A,B) = dist (A',B') /\
    ~collinear {A, B, C} [hyp];
    ~(A' = B') [fact] by ASM_MESON_TAC [DIST_EQ_0], case_hyp2, hyp;
    angle (C,A,B) = angle (C',A',B') [fact2]
    proof
      angle (B',A',C') + angle (A',B',C') + angle (B',C',A') = pi /\
      angle (B,A,C) + angle (A',B',C') + angle (B',C',A') = pi
      ==> angle (C,A,B) = angle (C',A',B') [sufficient10] by (REWRITE_TAC [ANGLE_SYM] THEN REAL_ARITH_TAC), case_hyp2, hyp, fact;
      (~(A' = B' /\ B' = C' /\ A' = C')
       ==> angle (B',A',C') + angle (A',B',C') + angle (B',C',A') = pi)
      ==> (~(A = B /\ B = C /\ A = C)
           ==> angle (B,A,C) + angle (A,B,C) + angle (B,C,A) = pi)
      ==> angle (C,A,B) = angle (C',A',B') [sufficient9] by ASM_REWRITE_TAC [IMP_IMP], case_hyp2, hyp, fact, sufficient10;
      (~(A = B /\ B = C /\ A = C)
       ==> angle (B,A,C) + angle (A,B,C) + angle (B,C,A) = pi)
      ==> angle (C,A,B) = angle (C',A',B') [sufficient8] by MP_TAC
        (ISPECL
           [`A':real^N`; `B':real^N`; `C':real^N`]
           TRIANGLE_ANGLE_SUM), case_hyp2, hyp, fact, sufficient9;
    qed by MP_TAC
      (ISPECL
         [`A:real^M`; `B:real^M`; `C:real^M`]
         TRIANGLE_ANGLE_SUM), case_hyp2, hyp, fact, sufficient8;
    dist (A,C) = dist (A',C') /\
    (dist (A,C) = dist (A',C') ==> dist (B,C) = dist (B',C')) [sufficient2]
    proof
      thus dist (A,C) = dist (A',C')
      proof
        ~(sin (angle (B',C',A')) = &0) [first] by ASM_MESON_TAC [COLLINEAR_SIN_ANGLE_IMP; INSERT_AC], case_hyp2, hyp, fact, fact2;
        ~(sin (angle (B',C',A')) = &0)
        ==> sin (angle (C',B',A')) * dist (B',A') =
            sin (angle (B',C',A')) * dist (C',A')
        ==> sin (angle (C,B,A)) * dist (B,A) = sin (angle (B,C,A)) * dist (C,A)
        ==> dist (A,C) = dist (A',C') [second]
        proof
          ~(sin (angle (A',C',B')) = &0)
          ==> sin (angle (A',B',C')) * dist (A',B') =
              sin (angle (A',C',B')) * dist (A',C')
          ==> sin (angle (A',B',C')) * dist (A',B') =
              sin (angle (A',C',B')) * dist (A,C)
          ==> dist (C,A) = dist (C',A') [sufficient7] by (REWRITE_TAC [ANGLE_SYM; DIST_SYM] THEN CONV_TAC REAL_FIELD), case_hyp2, hyp, fact, fact2;
          ~(sin (angle (A',C',B')) = &0)
          ==> sin (angle (A',B',C')) * dist (A',B') =
              sin (angle (A',C',B')) * dist (A',C')
          ==> sin (angle (A,B,C)) * dist (A,B) =
              sin (angle (A',C',B')) * dist (A,C)
          ==> dist (C,A) = dist (C',A') [sufficient6] by ASM_REWRITE_TAC [], case_hyp2, hyp, fact, fact2, sufficient7;
          ~(sin (angle (B',C',A')) = &0)
          ==> sin (angle (C',B',A')) * dist (B',A') =
              sin (angle (B',C',A')) * dist (C',A')
          ==> sin (angle (C,B,A)) * dist (B,A) =
              sin (angle (B',C',A')) * dist (C,A)
          ==> dist (A,C) = dist (A',C') [sufficient5] by ONCE_REWRITE_TAC [ANGLE_SYM; DIST_SYM], sufficient6;
        qed by ASM_REWRITE_TAC [], case_hyp2, hyp, fact, fact2, sufficient5;
        sin (angle (C',B',A')) * dist (B',A') =
        sin (angle (B',C',A')) * dist (C',A')
        ==> sin (angle (C,B,A)) * dist (B,A) = sin (angle (B,C,A)) * dist (C,A)
        ==> dist (A,C) = dist (A',C') [sufficient4] by SUBGOAL_THEN `~(sin(angle(B':real^N,C',A')) = &0)` MP_TAC, case_hyp2, hyp, fact, fact2, first, second;
        sin (angle (C,B,A)) * dist (B,A) = sin (angle (B,C,A)) * dist (C,A)
        ==> dist (A,C) = dist (A',C') [sufficient3] by MP_TAC
          (ISPECL
             [`C':real^N`; `B':real^N`; `A':real^N`]
             LAW_OF_SINES), case_hyp2, hyp, fact, fact2, sufficient4;
      qed by MP_TAC
        (ISPECL
           [`C:real^M`; `B:real^M`; `A:real^M`]
           LAW_OF_SINES), case_hyp2, hyp, fact, fact2, sufficient3;
      thus dist (A,C) = dist (A',C') ==> dist (B,C) = dist (B',C') by ASM_MESON_TAC [CONGRUENT_TRIANGLES_SAS; DIST_SYM; ANGLE_SYM], case_hyp2, hyp, fact, fact2;
    end;
  qed by MATCH_MP_TAC (TAUT `a /\ (a ==> b) ==> a /\ b`), sufficient2;
end;
|miz}));;

let CONGRUENT_TRIANGLES_ASA = Miz3_inline.prove
 (`!A B C:real^M A' B' C':real^N.
        angle(A,B,C) = angle(A',B',C') /\
        dist(A,B) = dist(A',B') /\
        angle(B,A,C) = angle(B',A',C') /\
        ~(collinear {A,B,C})
        ==> dist(A,C) = dist(A',C')`,
  ("@binding:Multivariate/geom.ml:942:4:CONGRUENT_TRIANGLES_ASA:0", {miz|!(A:real^M) B C (A':real^N) B' C'. (angle (A,B,C) = angle (A',B',C') /\
dist (A,B) = dist (A',B') /\
angle (B,A,C) = angle (B',A',C') /\
~collinear {A, B, C}
==> dist (A,C) = dist (A',C'))
proof
  let A B C be real^M;
  let A' B' C' be real^N;
  cases;
  suppose A = B [case_hyp];
    angle (B,B,C) = angle (A',B',C') /\
    dist (B,B) = dist (A',B') /\
    angle (B,B,C) = angle (B',A',C') /\
    ~collinear {B, B, C}
    ==> dist (B,C) = dist (A',C') [sufficient] by REWRITE_TAC [INSERT_AC; COLLINEAR_2];
  qed by FIRST_X_ASSUM SUBST_ALL_TAC, case_hyp, sufficient;
  suppose ~(A = B) [case_hyp2];
    assume angle (A,B,C) = angle (A',B',C') /\
    dist (A,B) = dist (A',B') /\
    angle (B,A,C) = angle (B',A',C') /\
    ~collinear {A, B, C} [hyp];
    ~(A' = B') [fact] by ASM_MESON_TAC [DIST_EQ_0], case_hyp2, hyp;
    angle (B',C',A') = angle (B,C,A) ==> dist (A,C) = dist (A',C') [sufficient5] by ASM_MESON_TAC [CONGRUENT_TRIANGLES_AAS; DIST_SYM; ANGLE_SYM], case_hyp2, hyp, fact;
    angle (B',A',C') + angle (A',B',C') + angle (B',C',A') = pi /\
    angle (B',A',C') + angle (A',B',C') + angle (B,C,A) = pi
    ==> dist (A,C) = dist (A',C') [sufficient4] by DISCH_THEN
      ((o) MP_TAC
         (MATCH_MP
            (REAL_ARITH
               `a + b + x = pi /\ a + b + y = pi ==> x = y`))), case_hyp2, hyp, fact, sufficient5;
    (~(A' = B' /\ B' = C' /\ A' = C')
     ==> angle (B',A',C') + angle (A',B',C') + angle (B',C',A') = pi)
    ==> (~(A = B /\ B = C /\ A = C)
         ==> angle (B,A,C) + angle (A,B,C) + angle (B,C,A) = pi)
    ==> dist (A,C) = dist (A',C') [sufficient3] by ASM_REWRITE_TAC [IMP_IMP], case_hyp2, hyp, fact, sufficient4;
    (~(A = B /\ B = C /\ A = C)
     ==> angle (B,A,C) + angle (A,B,C) + angle (B,C,A) = pi)
    ==> dist (A,C) = dist (A',C') [sufficient2] by MP_TAC
      (ISPECL
         [`A':real^N`; `B':real^N`; `C':real^N`]
         TRIANGLE_ANGLE_SUM), case_hyp2, hyp, fact, sufficient3;
  qed by MP_TAC
    (ISPECL
       [`A:real^M`; `B:real^M`; `C:real^M`]
       TRIANGLE_ANGLE_SUM), case_hyp2, hyp, fact, sufficient2;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Full versions where we deduce everything from the conditions.             *)
(* ------------------------------------------------------------------------- *)

let CONGRUENT_TRIANGLES_SSS_FULL = Miz3_inline.prove
 (`!A B C:real^M A' B' C':real^N.
        dist(A,B) = dist(A',B') /\
        dist(B,C) = dist(B',C') /\
        dist(C,A) = dist(C',A')
        ==> dist(A,B) = dist(A',B') /\
            dist(B,C) = dist(B',C') /\
            dist(C,A) = dist(C',A') /\
            angle(A,B,C) = angle(A',B',C') /\
            angle(B,C,A) = angle(B',C',A') /\
            angle(C,A,B) = angle(C',A',B')`,
  ("@binding:Multivariate/geom.ml:966:4:CONGRUENT_TRIANGLES_SSS_FULL:0", {miz|!(A:real^M) B C (A':real^N) B' C'. (dist (A,B) = dist (A',B') /\
dist (B,C) = dist (B',C') /\
dist (C,A) = dist (C',A')
==> dist (A,B) = dist (A',B') /\
    dist (B,C) = dist (B',C') /\
    dist (C,A) = dist (C',A') /\
    angle (A,B,C) = angle (A',B',C') /\
    angle (B,C,A) = angle (B',C',A') /\
    angle (C,A,B) = angle (C',A',B')) by MESON_TAC [CONGRUENT_TRIANGLES_SSS; DIST_SYM; ANGLE_SYM];
|miz}));;

let CONGRUENT_TRIANGLES_SAS_FULL = Miz3_inline.prove
 (`!A B C:real^M A' B' C':real^N.
        dist(A,B) = dist(A',B') /\
        angle(A,B,C) = angle(A',B',C') /\
        dist(B,C) = dist(B',C')
        ==> dist(A,B) = dist(A',B') /\
            dist(B,C) = dist(B',C') /\
            dist(C,A) = dist(C',A') /\
            angle(A,B,C) = angle(A',B',C') /\
            angle(B,C,A) = angle(B',C',A') /\
            angle(C,A,B) = angle(C',A',B')`,
  ("@binding:Multivariate/geom.ml:979:4:CONGRUENT_TRIANGLES_SAS_FULL:0", {miz|!(A:real^M) B C (A':real^N) B' C'. (dist (A,B) = dist (A',B') /\
angle (A,B,C) = angle (A',B',C') /\
dist (B,C) = dist (B',C')
==> dist (A,B) = dist (A',B') /\
    dist (B,C) = dist (B',C') /\
    dist (C,A) = dist (C',A') /\
    angle (A,B,C) = angle (A',B',C') /\
    angle (B,C,A) = angle (B',C',A') /\
    angle (C,A,B) = angle (C',A',B')) by MESON_TAC
  [CONGRUENT_TRIANGLES_SSS; DIST_SYM; ANGLE_SYM; CONGRUENT_TRIANGLES_SAS];
|miz}));;

let CONGRUENT_TRIANGLES_AAS_FULL = Miz3_inline.prove
 (`!A B C:real^M A' B' C':real^N.
        angle(A,B,C) = angle(A',B',C') /\
        angle(B,C,A) = angle(B',C',A') /\
        dist(A,B) = dist(A',B') /\
        ~(collinear {A,B,C})
        ==> dist(A,B) = dist(A',B') /\
            dist(B,C) = dist(B',C') /\
            dist(C,A) = dist(C',A') /\
            angle(A,B,C) = angle(A',B',C') /\
            angle(B,C,A) = angle(B',C',A') /\
            angle(C,A,B) = angle(C',A',B')`,
  ("@binding:Multivariate/geom.ml:993:4:CONGRUENT_TRIANGLES_AAS_FULL:0", {miz|!(A:real^M) B C (A':real^N) B' C'. (angle (A,B,C) = angle (A',B',C') /\
angle (B,C,A) = angle (B',C',A') /\
dist (A,B) = dist (A',B') /\
~collinear {A, B, C}
==> dist (A,B) = dist (A',B') /\
    dist (B,C) = dist (B',C') /\
    dist (C,A) = dist (C',A') /\
    angle (A,B,C) = angle (A',B',C') /\
    angle (B,C,A) = angle (B',C',A') /\
    angle (C,A,B) = angle (C',A',B')) by MESON_TAC
  [CONGRUENT_TRIANGLES_SSS; DIST_SYM; ANGLE_SYM; CONGRUENT_TRIANGLES_AAS];
|miz}));;

let CONGRUENT_TRIANGLES_ASA_FULL = Miz3_inline.prove
 (`!A B C:real^M A' B' C':real^N.
        angle(A,B,C) = angle(A',B',C') /\
        dist(A,B) = dist(A',B') /\
        angle(B,A,C) = angle(B',A',C') /\
        ~(collinear {A,B,C})
        ==> dist(A,B) = dist(A',B') /\
            dist(B,C) = dist(B',C') /\
            dist(C,A) = dist(C',A') /\
            angle(A,B,C) = angle(A',B',C') /\
            angle(B,C,A) = angle(B',C',A') /\
            angle(C,A,B) = angle(C',A',B')`,
  ("@binding:Multivariate/geom.ml:1008:4:CONGRUENT_TRIANGLES_ASA_FULL:0", {miz|!(A:real^M) (B:real^M) (C:real^M) (A':real^N) (B':real^N) (C':real^N).
    (angle:real^M#real^M#real^M->real)
    ((A:real^M),(B:real^M),(C:real^M)) =
    (angle:real^N#real^N#real^N->real)
    ((A':real^N),(B':real^N),(C':real^N)) /\
    (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
    (distance:real^N#real^N->real) ((A':real^N),(B':real^N)) /\
    (angle:real^M#real^M#real^M->real)
    ((B:real^M),(A:real^M),(C:real^M)) =
    (angle:real^N#real^N#real^N->real)
    ((B':real^N),(A':real^N),(C':real^N)) /\
    ~(collinear:(real^M->bool)->bool)
     {(A:real^M), (B:real^M), (C:real^M)}
    ==> (distance:real^M#real^M->real) ((A:real^M),(B:real^M)) =
        (distance:real^N#real^N->real) ((A':real^N),(B':real^N)) /\
        (distance:real^M#real^M->real) ((B:real^M),(C:real^M)) =
        (distance:real^N#real^N->real) ((B':real^N),(C':real^N)) /\
        (distance:real^M#real^M->real) ((C:real^M),(A:real^M)) =
        (distance:real^N#real^N->real) ((C':real^N),(A':real^N)) /\
        (angle:real^M#real^M#real^M->real)
        ((A:real^M),(B:real^M),(C:real^M)) =
        (angle:real^N#real^N#real^N->real)
        ((A':real^N),(B':real^N),(C':real^N)) /\
        (angle:real^M#real^M#real^M->real)
        ((B:real^M),(C:real^M),(A:real^M)) =
        (angle:real^N#real^N#real^N->real)
        ((B':real^N),(C':real^N),(A':real^N)) /\
        (angle:real^M#real^M#real^M->real)
        ((C:real^M),(A:real^M),(B:real^M)) =
        (angle:real^N#real^N#real^N->real)
        ((C':real^N),(A':real^N),(B':real^N)) [1] by MESON_TAC
  [CONGRUENT_TRIANGLES_ASA;
  CONGRUENT_TRIANGLES_SAS_FULL;
  DIST_SYM;
  ANGLE_SYM];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Between-ness.                                                             *)
(* ------------------------------------------------------------------------- *)

let ANGLE_BETWEEN = Miz3_inline.prove
 (`!a b x. angle(a,x,b) = pi <=> ~(x = a) /\ ~(x = b) /\ between x (a,b)`,
  ("@binding:Multivariate/geom.ml:1027:4:ANGLE_BETWEEN:0", {miz|!(a:real^?1835202) b x. (angle (a,x,b) = pi <=> ~(x = a) /\ ~(x = b) /\ between x (a,b))
proof
  let a b x be real^?1835202;
qed by REWRITE_TAC [between; ANGLE_EQ_PI_DIST; EQ_SYM_EQ];
|miz}));;

let BETWEEN_ANGLE = Miz3_inline.prove
 (`!a b x. between x (a,b) <=> x = a \/ x = b \/ angle(a,x,b) = pi`,
  ("@binding:Multivariate/geom.ml:1032:4:BETWEEN_ANGLE:0", {miz|!(a:real^?1835247) b x. (between x (a,b) <=> x = a \/ x = b \/ angle (a,x,b) = pi)
proof
  let a b x be real^?1835247;
qed by (REWRITE_TAC [ANGLE_BETWEEN] THEN MESON_TAC [BETWEEN_REFL]);
|miz}));;

let ANGLES_ALONG_LINE = Miz3_inline.prove
 (`!A B C D:real^N.
      ~(C = A) /\ ~(C = B) /\ between C (A,B)
      ==> angle(A,C,D) + angle(B,C,D) = pi`,
  ("@binding:Multivariate/geom.ml:1037:4:ANGLES_ALONG_LINE:0", {miz|!(A:real^N) B C D. (~(C = A) /\ ~(C = B) /\ between C (A,B)
==> angle (A,C,D) + angle (B,C,D) = pi)
proof
  let A B C D be real^N;
  pi - angle (B,C,D) + angle (B,C,D) = pi [sufficient2] by REAL_ARITH_TAC;
  angle (A,C,B) = pi ==> angle (A,C,D) + angle (B,C,D) = pi [sufficient] by DISCH_THEN ((o) SUBST1_TAC (MATCH_MP ANGLE_EQ_PI_LEFT)), sufficient2;
qed by REWRITE_TAC [GSYM ANGLE_BETWEEN], sufficient;
|miz}));;

let ANGLES_ADD_BETWEEN = Miz3_inline.prove
 (`!A B C D:real^N.
        between C (A,B) /\ ~(D = A) /\ ~(D = B)
        ==> angle(A,D,C) + angle(C,D,B) = angle(A,D,B)`,
  ("@binding:Multivariate/geom.ml:1044:4:ANGLES_ADD_BETWEEN:0", {miz|!(A:real^N) B C D. (between C (A,B) /\ ~(D = A) /\ ~(D = B)
==> angle (A,D,C) + angle (C,D,B) = angle (A,D,B))
proof
  let A B C D be real^N;
  cases;
  suppose A = B [case_hyp];
    ~(D = B) ==> angle (B,D,B) + angle (B,D,B) = angle (B,D,B) [sufficient2] by ASM_SIMP_TAC [ANGLE_REFL_MID; REAL_ADD_LID];
    C = B /\ ~(D = B) ==> angle (B,D,B) + angle (B,D,B) = angle (B,D,B) [sufficient] by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), case_hyp, sufficient2;
  qed by ASM_SIMP_TAC [BETWEEN_REFL_EQ], case_hyp, sufficient;
  suppose ~(A = B) [case_hyp2];
    cases;
    suppose C = A [case_hyp3];
    qed by ASM_SIMP_TAC [ANGLE_REFL_MID; REAL_ADD_LID], case_hyp3;
    suppose ~(C = A) [case_hyp4];
      cases;
      suppose C = B [case_hyp5];
      qed by ASM_SIMP_TAC [ANGLE_REFL_MID; REAL_ADD_RID], case_hyp5;
      suppose ~(C = B) [case_hyp6];
        assume between C (A,B) /\ ~(D = A) /\ ~(D = B) [hyp2];
        angle (C,A,D) = angle (B,A,D) /\ angle (A,B,D) = angle (C,B,D) [first]
        proof
          thus angle (C,A,D) = angle (B,A,D)
          proof
            angle (C,A,B) = &0 [sufficient9] by ASM_MESON_TAC [ANGLE_EQ_PI_OTHERS; BETWEEN_ANGLE], case_hyp2, case_hyp4, case_hyp6, hyp2;
          qed by MATCH_MP_TAC ANGLE_EQ_0_RIGHT, sufficient9;
          thus angle (A,B,D) = angle (C,B,D)
          proof
            angle (A,B,C) = &0 [sufficient8] by ASM_MESON_TAC [ANGLE_EQ_PI_OTHERS; BETWEEN_ANGLE], case_hyp2, case_hyp4, case_hyp6, hyp2;
          qed by MATCH_MP_TAC ANGLE_EQ_0_RIGHT, sufficient8;
        end;
        angle (C,B,D) + angle (B,C,D) + angle (C,D,B) = pi
        ==> angle (B,A,D) + angle (A,C,D) + angle (C,D,A) = pi
        ==> angle (B,A,D) + angle (C,B,D) + angle (B,D,A) = pi
        ==> angle (A,C,D) + angle (B,C,D) = pi
        ==> angle (A,D,C) + angle (C,D,B) = angle (A,D,B) [second] by (REWRITE_TAC [ANGLE_SYM] THEN REAL_ARITH_TAC), case_hyp2, case_hyp4, case_hyp6, hyp2;
        angle (C,B,D) + angle (B,C,D) + angle (C,D,B) = pi
        ==> angle (C,A,D) + angle (A,C,D) + angle (C,D,A) = pi
        ==> angle (B,A,D) + angle (A,B,D) + angle (B,D,A) = pi
        ==> angle (A,C,D) + angle (B,C,D) = pi
        ==> angle (A,D,C) + angle (C,D,B) = angle (A,D,B) [sufficient7] by SUBGOAL_THEN
          `angle(C:real^N,A,D) = angle(B,A,D) /\
                        angle(A,B,D) = angle(C,B,D)`
          (CONJUNCTS_THEN SUBST1_TAC), case_hyp2, case_hyp4, case_hyp6, hyp2, first, second;
        (~(B = C /\ C = D /\ B = D)
         ==> angle (C,B,D) + angle (B,C,D) + angle (C,D,B) = pi)
        ==> (~(A = C /\ C = D /\ A = D)
             ==> angle (C,A,D) + angle (A,C,D) + angle (C,D,A) = pi)
        ==> (~(A = B /\ B = D /\ A = D)
             ==> angle (B,A,D) + angle (A,B,D) + angle (B,D,A) = pi)
        ==> (~(C = A) /\ ~(C = B) /\ between C (A,B)
             ==> angle (A,C,D) + angle (B,C,D) = pi)
        ==> angle (A,D,C) + angle (C,D,B) = angle (A,D,B) [sufficient6] by ASM_REWRITE_TAC [], case_hyp2, case_hyp4, case_hyp6, hyp2, sufficient7;
        (~(A = C /\ C = D /\ A = D)
         ==> angle (C,A,D) + angle (A,C,D) + angle (C,D,A) = pi)
        ==> (~(A = B /\ B = D /\ A = D)
             ==> angle (B,A,D) + angle (A,B,D) + angle (B,D,A) = pi)
        ==> (~(C = A) /\ ~(C = B) /\ between C (A,B)
             ==> angle (A,C,D) + angle (B,C,D) = pi)
        ==> angle (A,D,C) + angle (C,D,B) = angle (A,D,B) [sufficient5] by MP_TAC
          (ISPECL
             [`B:real^N`; `C:real^N`; `D:real^N`]
             TRIANGLE_ANGLE_SUM), case_hyp2, case_hyp4, case_hyp6, hyp2, sufficient6;
        (~(A = B /\ B = D /\ A = D)
         ==> angle (B,A,D) + angle (A,B,D) + angle (B,D,A) = pi)
        ==> (~(C = A) /\ ~(C = B) /\ between C (A,B)
             ==> angle (A,C,D) + angle (B,C,D) = pi)
        ==> angle (A,D,C) + angle (C,D,B) = angle (A,D,B) [sufficient4] by MP_TAC
          (ISPECL
             [`A:real^N`; `C:real^N`; `D:real^N`]
             TRIANGLE_ANGLE_SUM), case_hyp2, case_hyp4, case_hyp6, hyp2, sufficient5;
        (~(C = A) /\ ~(C = B) /\ between C (A,B)
         ==> angle (A,C,D) + angle (B,C,D) = pi)
        ==> angle (A,D,C) + angle (C,D,B) = angle (A,D,B) [sufficient3] by MP_TAC
          (ISPECL
             [`A:real^N`; `B:real^N`; `D:real^N`]
             TRIANGLE_ANGLE_SUM), case_hyp2, case_hyp4, case_hyp6, hyp2, sufficient4;
      qed by MP_TAC
        (ISPECL
           [`A:real^N`;
           `B:real^N`;
           `C:real^N`;
           `D:real^N`] ANGLES_ALONG_LINE), case_hyp2, case_hyp4, case_hyp6, hyp2, sufficient3;
    end;
  end;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Distance from a point to a line expressed with angles.                    *)
(* ------------------------------------------------------------------------- *)

let SETDIST_POINT_LINE = Miz3_inline.prove
 (`!x y z:real^N.
        setdist({x},affine hull {y,z}) = dist(x,y) * sin(angle(x,y,z))`,
  ("@binding:Multivariate/geom.ml:1075:4:SETDIST_POINT_LINE:0", {miz|(!(x :real^N).
 !y z.
     setdist ({x},affine hull {y, z}) =
     real_mul (distance (x,y)) (sin (angle (x,y,z)))) [1]
proof
  let x y z be real^N;
  (!(x :real^N).
   !z.
       setdist ({x},affine hull {vec 0, z}) =
       real_mul (distance (x,vec 0)) (sin (angle (x,vec 0,z)))) [2]
  proof
    let x z be real^N;
    !y.
    closest_point (affine hull {vec 0, z}) x = y
    ==> distance (x,y) =
    real_mul (distance (x,vec 0)) (sin (angle (x,vec 0,z))) [3]
    proof
      let y be real^N;
      assume closest_point (affine hull {vec 0, z}) x = y [4];
      !b a.
          real_add b a = (real_of_num 1) /\ y = a % z
          ==> sin (angle (a % z,vec 0,x)) = sin (angle (z,vec 0,x)) [5]
      proof
        let b a be real;
        y = a % z
        ==> real_add b a = (real_of_num 1)
        ==> sin (angle (a % z,vec 0,x)) = sin (angle (z,vec 0,x)) [6]
        proof
          assume y = a % z [7];
          assume real_add b a = (real_of_num 1) [8];
          a = (real_of_num 0)
          ==> orthogonal (vector_sub z (a % z)) (vector_sub x (a % z))
          ==> (real_of_num 1) = sin (vector_angle z x) [9]
          proof
            assume a = (real_of_num 0) [10];
            orthogonal z x ==> (real_of_num 1) = sin (vector_angle z x) [11]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SIMP_TAC [ORTHOGONAL_VECTOR_ANGLE; SIN_PI2]),4,8,7,10;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_MUL_LZERO; VECTOR_SUB_RZERO]),4,8,7,10,11;
          ~(a = (real_of_num 0))
          ==> orthogonal (vector_sub z (a % z)) (vector_sub x (a % z))
          ==> sin (vector_angle z x) = sin (vector_angle z x) [12]
          proof
            assume ~(a = (real_of_num 0)) [13];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [VECTOR_MUL_LZERO; VECTOR_SUB_RZERO]),4,8,7,13;
          orthogonal (vector_sub z (a % z)) (vector_sub x (a % z))
          ==> (if a = (real_of_num 0)
               then (real_of_num 1)
               else sin (vector_angle z x)) =
              sin (vector_angle z x) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),4,8,7,9,12;
          orthogonal (vector_sub z (a % z)) (vector_sub x (a % z))
          ==> sin (angle (a % z,vec 0,x)) = sin (angle (z,vec 0,x)) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [angle; VECTOR_SUB_RZERO; SIN_VECTOR_ANGLE_LMUL]),4,8,7,14;
          (affine (affine hull {vec 0, z}) /\
           ~(affine hull {vec 0, z} = {}) /\
           z IN affine hull {vec 0, z}
           ==> orthogonal
               (vector_sub z
               (closest_point (affine hull {vec 0, z}) x))
               (vector_sub x
               (closest_point (affine hull {vec 0, z}) x)))
          ==> sin (angle (a % z,vec 0,x)) = sin (angle (z,vec 0,x)) [16] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [HULL_INC;
  IN_INSERT;
  AFFINE_AFFINE_HULL;
  AFFINE_HULL_EQ_EMPTY;
  NOT_INSERT_EMPTY]),4,8,7,15;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "affine hull {vec 0:real^N, z}";
     parse_term "x:real^N";
     parse_term "z:real^N"] CLOSEST_POINT_AFFINE_ORTHOGONAL)),4,8,7,16;
      qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,6;
      !u v.
          real_add u v = (real_of_num 1) /\ y = v % z
          ==> sin (angle (v % z,vec 0,x)) = sin (angle (z,vec 0,x)) [17]
        by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "b:real"; parse_term "a:real"]),4,5;
      !u v.
          real_add u v = (real_of_num 1) /\
          y = vector_add (u % vec 0) (v % z)
          ==> sin (angle (vector_add (u % vec 0) (v % z),vec 0,x)) =
              sin (angle (z,vec 0,x)) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [VECTOR_MUL_RZERO; VECTOR_ADD_LID]),4,17;
      y IN affine hull {vec 0, z}
      ==> sin (angle (y,vec 0,x)) = sin (angle (z,vec 0,x)) [19]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [AFFINE_HULL_2; IN_ELIM_THM; LEFT_IMP_EXISTS_THM]),4,18;
      (closed (affine hull {vec 0, z}) /\
       ~(affine hull {vec 0, z} = {})
       ==> closest_point (affine hull {vec 0, z}) x IN
           affine hull {vec 0, z})
      ==> sin (angle (y,vec 0,x)) = sin (angle (z,vec 0,x)) [20]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [CLOSED_AFFINE_HULL; AFFINE_HULL_EQ_EMPTY; NOT_INSERT_EMPTY]),4,19;
      sin (angle (y,vec 0,x)) = sin (angle (z,vec 0,x)) [21] by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPECL [parse_term "affine hull {vec 0:real^N, z}"; parse_term "x:real^N"]
     CLOSEST_POINT_IN_SET)),4,20;
      sin (angle (y,vec 0,x)) = sin (angle (x,vec 0,z)) [22]
        by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [ANGLE_SYM]),4,21;
      real_mul (distance (x,vec 0)) (sin (angle (y,vec 0,x))) =
      real_mul (distance (x,vec 0)) (sin (angle (x,vec 0,z))) [23]
        by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),4,22;
      real_mul (distance (vec 0,x)) (sin (angle (y,vec 0,x))) =
      real_mul (distance (x,vec 0)) (sin (angle (x,vec 0,z))) [24]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [DIST_SYM]),4,23;
      real_mul (distance (vec 0,x)) (sin (angle (y,vec 0,x))) =
      distance (x,y)
      ==> distance (x,y) =
          real_mul (distance (x,vec 0)) (sin (angle (x,vec 0,z))) [25]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),4,24;
      orthogonal (vector_sub (vec 0) y) (vector_sub x y)
      ==> real_mul (distance (vec 0,x)) (sin (angle (y,vec 0,x))) =
          distance (x,y)
      ==> distance (x,y) =
          real_mul (distance (x,vec 0)) (sin (angle (x,vec 0,z))) [26]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (K ALL_TAC)),4,25;
      (affine (affine hull {vec 0, z}) /\
       ~(affine hull {vec 0, z} = {}) /\
       vec 0 IN affine hull {vec 0, z}
       ==> orthogonal
           (vector_sub (vec 0)
           (closest_point (affine hull {vec 0, z}) x))
           (vector_sub x (closest_point (affine hull {vec 0, z}) x)))
      ==> (orthogonal (vector_sub (vec 0) y) (vector_sub x y)
           ==> real_mul (distance (vec 0,x)) (sin (angle (y,vec 0,x))) =
               distance (x,y))
      ==> distance (x,y) =
          real_mul (distance (x,vec 0)) (sin (angle (x,vec 0,z))) [27] by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [HULL_INC;
  IN_INSERT;
  AFFINE_AFFINE_HULL;
  AFFINE_HULL_EQ_EMPTY;
  NOT_INSERT_EMPTY]),4,26;
      (orthogonal (vector_sub (vec 0) y) (vector_sub x y)
       ==> real_mul (distance (vec 0,x)) (sin (angle (y,vec 0,x))) =
           distance (x,y))
      ==> distance (x,y) =
          real_mul (distance (x,vec 0)) (sin (angle (x,vec 0,z))) [28] by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPECL
     [parse_term "affine hull {vec 0:real^N, z}";
     parse_term "x:real^N";
     parse_term "vec 0:real^N"] CLOSEST_POINT_AFFINE_ORTHOGONAL)),4,27;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPECL
     [parse_term "vec 0:real^N";
     parse_term "y:real^N";
     parse_term "x:real^N"] SIN_OPPOSITE_HYPOTENUSE)),4,28;
    distance (x,closest_point (affine hull {vec 0, z}) x) =
    real_mul (distance (x,vec 0)) (sin (angle (x,vec 0,z))) [29]
      by MIZ3_HOL_BRANCHES [] 1 (ABBREV_TAC
  (parse_term "y = closest_point (affine hull {vec 0, z}) (x:real^N)")),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [SETDIST_CLOSEST_POINT;
  CLOSED_AFFINE_HULL;
  AFFINE_HULL_EQ_EMPTY;
  NOT_INSERT_EMPTY]),29;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEOM_ORIGIN_TAC (parse_term "y:real^N")),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A standard formula for the area of a triangle.                            *)
(* ------------------------------------------------------------------------- *)

let AREA_TRIANGLE_SIN = Miz3_inline.prove
 (`!a b c:real^2.
     measure(convex hull {a,b,c}) =
     (dist(a,b) * dist(a,c) * sin(angle(b,a,c))) / &2`,
  ("@binding:Multivariate/geom.ml:1110:4:AREA_TRIANGLE_SIN:0", {miz|!a b c.
    (measure :(real^2->bool)->real) (convex hull {a, b, c}) =
    real_div
    (real_mul (distance (a,b))
    (real_mul (distance (a,c)) (sin (angle (b,a,c)))))
    (real_of_num 2) [1]
proof
  !b c.
      real_div
      (real_abs
      (real_sub (real_mul (b$1) (c$2)) (real_mul (b$2) (c$1))))
      (real_of_num 2) =
      real_div
      (real_mul ((vector_norm :real^2->real) b)
      (real_mul ((vector_norm :real^2->real) c)
      (sin (vector_angle b c))))
      (real_of_num 2) [2]
  proof
    let b c be real^2;
    b = vec 0
    ==> real_pow (real_sub (real_mul (b$1) (c$2)) (real_mul (b$2) (c$1))) 2 =
    real_pow
    (real_mul (vector_norm b)
    (real_mul (vector_norm c) (sin (vector_angle b c))))
    2 [3]
    proof
      assume b = vec 0 [4];
      real_pow
      (real_sub (real_mul (real_of_num 0) (c$2))
      (real_mul (real_of_num 0) (c$1)))
      2 =
      real_pow
      (real_mul (real_of_num 0)
      (real_mul (vector_norm c) (sin (vector_angle (vec 0) c))))
      2 [5] by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [VEC_COMPONENT; NORM_0]),4,5;
    ~(b = vec 0)
    ==> real_pow (real_sub (real_mul (b$1) (c$2)) (real_mul (b$2) (c$1))) 2 =
    real_pow
    (real_mul (vector_norm b)
    (real_mul (vector_norm c) (sin (vector_angle b c))))
    2 [6]
    proof
      assume ~(b = vec 0) [7];
      c = vec 0
      ==> real_pow
          (real_sub (real_mul (b$1) (c$2)) (real_mul (b$2) (c$1)))
          2 =
          real_pow
          (real_mul (vector_norm b)
          (real_mul (vector_norm c) (sin (vector_angle b c))))
          2 [8]
      proof
        assume c = vec 0 [9];
        real_pow
        (real_sub (real_mul (b$1) (real_of_num 0))
        (real_mul (b$2) (real_of_num 0)))
        2 =
        real_pow
        (real_mul (vector_norm b)
        (real_mul (real_of_num 0) (sin (vector_angle b (vec 0)))))
        2 [10] by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),7,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [VEC_COMPONENT; NORM_0]),7,9,10;
      ~(c = vec 0)
      ==> real_pow
          (real_sub (real_mul (b$1) (c$2)) (real_mul (b$2) (c$1)))
          2 =
          real_pow
          (real_mul (vector_norm b)
          (real_mul (vector_norm c) (sin (vector_angle b c))))
          2 [11]
      proof
        assume ~(c = vec 0) [12];
        real_pow
        (real_sub (real_mul (b$1) (c$2)) (real_mul (b$2) (c$1)))
        2 =
        real_sub
        (real_mul
         (real_add (real_mul (b$1) (b$1)) (real_mul (b$2) (b$2)))
        (real_add (real_mul (c$1) (c$1)) (real_mul (c$2) (c$2))))
        (real_pow
         (real_add (real_mul (b$1) (c$1)) (real_mul (b$2) (c$2)))
        2) [13] by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC REAL_RING),7,12;
        real_pow
        (real_sub (real_mul (b$1) (c$2)) (real_mul (b$2) (c$1)))
        2 =
        real_sub
        (real_mul (real_pow (vector_norm b) 2)
        (real_pow (vector_norm c) 2))
        (real_pow (b dot c) 2) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NORM_POW_2; DOT_2]),7,12,13;
        real_pow
        (real_sub (real_mul (b$1) (c$2)) (real_mul (b$2) (c$1)))
        2 =
        real_mul (real_pow (vector_norm b) 2)
        (real_mul (real_pow (vector_norm c) 2)
        (real_sub (real_of_num 1)
        (real_pow
         (real_div (b dot c)
         (real_mul (vector_norm b) (vector_norm c)))
        2))) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [NORM_EQ_0;
  REAL_FIELD
    (parse_term
       "~(b = &0) /\\ ~(c = &0)\n    ==> b pow 2 * c pow 2 * (&1 - (d / (b * c)) pow 2) =\n        b pow 2 * c pow 2 - d pow 2")]),7,12,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_POW_MUL; SIN_SQUARED_VECTOR_ANGLE]),7,12,15;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "c:real^2 = vec 0")),7,8,11;
    real_pow (real_sub (real_mul (b$1) (c$2)) (real_mul (b$2) (c$1))) 2 =
    real_pow
    (real_mul (vector_norm b)
    (real_mul (vector_norm c) (sin (vector_angle b c))))
    2 [16]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "b:real^2 = vec 0")),3,6;
    real_abs (real_sub (real_mul (b$1) (c$2)) (real_mul (b$2) (c$1))) =
    real_abs
    (real_mul (vector_norm b)
    (real_mul (vector_norm c) (sin (vector_angle b c)))) [17]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_EQ_SQUARE_ABS]),16;
    real_le (real_of_num 0)
    (real_mul (vector_norm b)
    (real_mul (vector_norm c) (sin (vector_angle b c)))) /\
    real_abs (real_sub (real_mul (b$1) (c$2)) (real_mul (b$2) (c$1))) =
    real_abs
    (real_mul (vector_norm b)
    (real_mul (vector_norm c) (sin (vector_angle b c)))) [18]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_LE_MUL; NORM_POS_LE; SIN_VECTOR_ANGLE_POS]),17;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "&0 <= y /\\ abs x = abs y ==> abs x / &2 = y / &2"))),18;
  !b c.
      real_div
      (real_abs
      (real_sub
       (real_mul (real_sub (b$1) ((vec :num->real^2) 0$1))
       (real_sub (c$2) ((vec :num->real^2) 0$2)))
      (real_mul (real_sub (b$2) ((vec :num->real^2) 0$2))
      (real_sub (c$1) ((vec :num->real^2) 0$1)))))
      (real_of_num 2) =
      real_div
      (real_mul (distance ((vec :num->real^2) 0,b))
      (real_mul (distance ((vec :num->real^2) 0,c))
      (sin
      (vector_angle (vector_sub b ((vec :num->real^2) 0))
      (vector_sub c ((vec :num->real^2) 0))))))
      (real_of_num 2) [19]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [VECTOR_SUB_RZERO; VEC_COMPONENT; REAL_SUB_RZERO; DIST_0]),2;
  !(b :real^2) c.
      measure (convex hull {vec 0, (b :real^2), c}) =
      real_div
      (real_mul (distance (vec 0,(b :real^2)))
      (real_mul (distance (vec 0,c))
      (sin (angle ((b :real^2),vec 0,c)))))
      (real_of_num 2) [20]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MEASURE_TRIANGLE; angle]),19;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEOM_ORIGIN_TAC (parse_term "a:real^2")),20;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Angles satisfy the triangle law and hence vector_angle defines a metric.  *)
(* ------------------------------------------------------------------------- *)

let ANGLE_TRIANGLE_LAW = prove
 (`!p u v w:real^N. angle(u,p,w) <= angle(u,p,v) + angle(v,p,w)`,
  let lemma0 = Miz3_inline.prove
   (`x1 * x1 + y1 * y1 + z1 * z1 = &1 /\ x2 * x2 + y2 * y2 + z2 * z2 = &1
     ==> (x2 * x1 - (x2 * x1 + y2 * y1 + z2 * z1)) pow 2 <=
         (&1 - x2 pow 2) * (&1 - x1 pow 2)`,
    ("@binding:Multivariate/geom.ml:1138:15:__miz3_local_51833:0", {miz|parameter y2 y1 z2 z1 x2 x1 be real;
x1 * x1 + y1 * y1 + z1 * z1 = &1 /\ x2 * x2 + y2 * y2 + z2 * z2 = &1
==> (x2 * x1 - (x2 * x1 + y2 * y1 + z2 * z1)) pow 2 <=
    (&1 - x2 pow 2) * (&1 - x1 pow 2)
proof
  assume x1 * x1 + y1 * y1 + z1 * z1 = &1 /\ x2 * x2 + y2 * y2 + z2 * z2 = &1 [hyp];
  &0 <=
  --(y1 pow 2 + z1 pow 2) * ((x2 * x2 + y2 * y2 + z2 * z2) - &1) +
  (x2 pow 2 - &1) * ((x1 * x1 + y1 * y1 + z1 * z1) - &1) +
  (y2 * z1 - y1 * z2) pow 2 [sufficient] by (ASM_REWRITE_TAC [REAL_SUB_REFL; REAL_MUL_RZERO; REAL_ADD_LID] THEN REWRITE_TAC [REAL_POW_2; REAL_LE_SQUARE]), hyp;
qed by REWRITE_TAC
  [REAL_ARITH
     `(x2 * x1 - (x2 * x1 + y2 * y1 + z2 * z1)) pow 2 <=
      (&1 - x2 pow 2) * (&1 - x1 pow 2)
      <=> &0 <= --(y1 pow 2 + z1 pow 2) *
                ((x2 * x2 + y2 * y2 + z2 * z2) - &1) +
                (x2 pow 2 - &1) * ((x1 * x1 + y1 * y1 + z1 * z1) - &1) +
                (y2 * z1 - y1 * z2) pow 2`], sufficient;
|miz})) in
  let lemma1 = Miz3_inline.prove
   (`!p u v w:real^3.
          norm(u - p) = &1 /\ norm(v - p) = &1 /\ norm(w - p) = &1
          ==> angle(u,p,w) <= angle(u,p,v) + angle(v,p,w)`,
    ("@binding:Multivariate/geom.ml:1152:15:__miz3_local_52520:0", {miz|!p u v w.
    (vector_norm :real^3->real) (vector_sub u p) = (real_of_num 1) /\
    (vector_norm :real^3->real) (vector_sub v p) = (real_of_num 1) /\
    (vector_norm :real^3->real) (vector_sub w p) = (real_of_num 1)
    ==> real_le (angle (u,p,w))
        (real_add (angle (u,p,v)) (angle (v,p,w))) [1]
proof
  !vb.
      real_le (real_of_num 0) vb
      ==> (!u w.
               (vector_norm :real^3->real) u = (real_of_num 1) /\
               (vector_norm :real^3->real) (vb % basis 1) =
               (real_of_num 1) /\
               (vector_norm :real^3->real) w = (real_of_num 1)
               ==> real_le (vector_angle u w)
                   (real_add (vector_angle u (vb % basis 1))
                   (vector_angle (vb % basis 1) w))) [2]
  proof
    let vb be real;
    vb = (real_of_num 1)
    ==> (!u w.
    (vector_norm :real^3->real) u = (real_of_num 1) /\
    vb = (real_of_num 1) /\
    (vector_norm :real^3->real) w = (real_of_num 1)
    ==> real_le (vector_angle u w)
       (real_add (vector_angle u ((real_of_num 1) % basis 1))
       (vector_angle ((real_of_num 1) % basis 1) w))) [3]
    proof
      assume vb = (real_of_num 1) [4];
      !u w.
          (vector_norm :real^3->real) u = (real_of_num 1) /\
          (vector_norm :real^3->real) w = (real_of_num 1)
          ==> real_le (vector_angle u w)
              (real_add (vector_angle u (basis 1))
              (vector_angle (basis 1) w)) [5]
      proof
        let u w be real^3;
        ~((basis :num->real^3) 1 = vec 0) [6]
          from ASM_SIMP_TAC [BASIS_NONZERO; DIMINDEX_GE_1; LE_REFL];
        ~((basis :num->real^3) 1 = vec 0)
        ==> vector_norm u = (real_of_num 1) /\
            vector_norm w = (real_of_num 1)
        ==> real_le (vector_angle u w)
            (real_add (vector_angle u ((basis :num->real^3) 1))
            (vector_angle ((basis :num->real^3) 1) w)) [7]
        proof
          assume ~((basis :num->real^3) 1 = vec 0) [8];
          w = vec 0
          ==> u = vec 0
          ==> vector_norm u = (real_of_num 1) /\
              vector_norm w = (real_of_num 1)
          ==> real_le (vector_angle u w)
              (real_add (vector_angle u (basis 1))
              (vector_angle (basis 1) w)) [9]
          proof
            assume w = vec 0 [10];
            assume u = vec 0 [11];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [NORM_0; REAL_OF_NUM_EQ; ARITH_EQ]),8,11,10;
          ~(w = vec 0)
          ==> u = vec 0
          ==> vector_norm u = (real_of_num 1) /\
              vector_norm w = (real_of_num 1)
          ==> real_le (vector_angle u w)
              (real_add (vector_angle u (basis 1))
              (vector_angle (basis 1) w)) [12]
          proof
            assume ~(w = vec 0) [13];
            assume u = vec 0 [14];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [NORM_0; REAL_OF_NUM_EQ; ARITH_EQ]),8,14,13;
          w = vec 0
          ==> ~(u = vec 0)
          ==> vector_norm u = (real_of_num 1) /\
              vector_norm w = (real_of_num 1)
          ==> real_le (vector_angle u w)
              (real_add (vector_angle u (basis 1))
              (vector_angle (basis 1) w)) [15]
          proof
            assume w = vec 0 [16];
            assume ~(u = vec 0) [17];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [NORM_0; REAL_OF_NUM_EQ; ARITH_EQ]),8,17,16;
          ~(w = vec 0)
          ==> ~(u = vec 0)
          ==> vector_norm u = (real_of_num 1) /\
              vector_norm w = (real_of_num 1)
          ==> real_le (vector_angle u w)
              (real_add (vector_angle u (basis 1))
              (vector_angle (basis 1) w)) [18]
          proof
            assume ~(w = vec 0) [19];
            assume ~(u = vec 0) [20];
            vector_norm w = (real_of_num 1)
            ==> vector_norm u = (real_of_num 1)
            ==> real_le (vector_angle u w)
                (real_add (vector_angle u (basis 1))
                (vector_angle (basis 1) w)) [21]
            proof
              assume vector_norm w = (real_of_num 1) [22];
              assume vector_norm u = (real_of_num 1) [23];
              real_le
              (real_add (vector_angle u (basis 1))
              (vector_angle (basis 1) w))
              pi
              ==> real_le (real_of_num 0)
                  (real_add (vector_angle u (basis 1))
                  (vector_angle (basis 1) w))
              ==> real_le (vector_angle u w)
                  (real_add (vector_angle u (basis 1))
                  (vector_angle (basis 1) w)) [24]
              proof
                assume real_le
                       (real_add (vector_angle u (basis 1))
                       (vector_angle (basis 1) w))
                       pi [25];
                assume real_le (real_of_num 0)
                       (real_add (vector_angle u (basis 1))
                       (vector_angle (basis 1) w)) [26];
                !x y z x' y' z'.
                    real_add (real_mul x' x')
                    (real_add (real_mul y' y') (real_mul z' z')) =
                    (real_of_num 1)
                    ==> real_add (real_mul x x)
                        (real_add (real_mul y y) (real_mul z z)) =
                        (real_of_num 1)
                    ==> real_le
                        (real_pow
                         (real_sub (real_mul x' x)
                         (real_add (real_mul x' x)
                         (real_add (real_mul y' y) (real_mul z' z))))
                        2)
                        (real_mul
                         (real_sub (real_of_num 1) (real_pow x' 2))
                        (real_sub (real_of_num 1) (real_pow x 2))) [27]
                  from exec_tactic "let lemma0 =\n  Miz3_import_facts.get\n    \"@binding:Multivariate/geom.ml:1138:15:__miz3_local_51833:0\" in\nSIMP_TAC [lemma0]";
                !x y z x' y' z'.
                    (vector :(real)list->real^3) [x'; y'; z'] dot
                    (vector :(real)list->real^3) [x'; y'; z'] =
                    (real_of_num 1)
                    ==> (vector :(real)list->real^3) [x; y; z] dot
                        (vector :(real)list->real^3) [x; y; z] =
                        (real_of_num 1)
                    ==> real_le
                        (real_pow
                         (real_sub
                          (real_mul
                           ((vector :(real)list->real^3) [x'; y'; z']$
                            1)
                          ((vector :(real)list->real^3) [x; y; z]$1))
                         ((vector :(real)list->real^3) [x'; y'; z'] dot
                          (vector :(real)list->real^3) [x; y; z]))
                        2)
                        (real_mul
                         (real_sub (real_of_num 1)
                         (real_pow
                          ((vector :(real)list->real^3) [x'; y'; z']$1)
                         2))
                        (real_sub (real_of_num 1)
                        (real_pow
                         ((vector :(real)list->real^3) [x; y; z]$1)
                        2))) [28]
                  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DOT_3; VECTOR_3]),27;
                !x y z x' y' z'.
                    (vector :(real)list->real^3) [x'; y'; z'] dot
                    (vector :(real)list->real^3) [x'; y'; z'] =
                    (real_of_num 1)
                    ==> (vector :(real)list->real^3) [x; y; z] dot
                        (vector :(real)list->real^3) [x; y; z] =
                        (real_of_num 1)
                    ==> real_le
                        (real_pow
                         (real_sub
                          (real_mul
                           (real_div
                            ((vector :(real)list->real^3) [x'; y'; z']$
                             1)
                           (real_of_num 1))
                          (real_div
                           ((vector :(real)list->real^3) [x; y; z]$1)
                          (real_mul (real_of_num 1) (real_of_num 1))))
                         ((vector :(real)list->real^3) [x'; y'; z'] dot
                          (vector :(real)list->real^3) [x; y; z]))
                        2)
                        (real_mul
                         (real_sub (real_of_num 1)
                         (real_pow
                          (real_div
                           ((vector :(real)list->real^3) [x'; y'; z']$
                            1)
                          (real_of_num 1))
                         2))
                        (real_sub (real_of_num 1)
                        (real_pow
                         (real_div
                          ((vector :(real)list->real^3) [x; y; z]$1)
                         (real_mul (real_of_num 1) (real_of_num 1)))
                        2))) [29]
                  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MUL_LID; REAL_DIV_1]),28;
                !x y z x' y' z'.
                    (vector :(real)list->real^3) [x'; y'; z'] dot
                    (vector :(real)list->real^3) [x'; y'; z'] =
                    (real_of_num 1)
                    ==> (vector :(real)list->real^3) [x; y; z] dot
                        (vector :(real)list->real^3) [x; y; z] =
                        (real_of_num 1)
                    ==> real_le
                        (real_pow
                         (real_sub
                          (real_mul
                           (real_div
                            ((vector :(real)list->real^3) [x'; y'; z'] dot
                             (basis :num->real^3) 1)
                           (vector_norm ((basis :num->real^3) 1)))
                          (real_div
                           ((basis :num->real^3) 1 dot
                            (vector :(real)list->real^3) [x; y; z])
                          (real_mul
                           (vector_norm ((basis :num->real^3) 1))
                          (real_of_num 1))))
                         ((vector :(real)list->real^3) [x'; y'; z'] dot
                          (vector :(real)list->real^3) [x; y; z]))
                        2)
                        (real_mul
                         (real_sub (real_of_num 1)
                         (real_pow
                          (real_div
                           ((vector :(real)list->real^3) [x'; y'; z'] dot
                            (basis :num->real^3) 1)
                          (vector_norm ((basis :num->real^3) 1)))
                         2))
                        (real_sub (real_of_num 1)
                        (real_pow
                         (real_div
                          ((basis :num->real^3) 1 dot
                           (vector :(real)list->real^3) [x; y; z])
                         (real_mul
                          (vector_norm ((basis :num->real^3) 1))
                         (real_of_num 1)))
                        2))) [30]
                  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [DOT_BASIS; DIMINDEX_GE_1; LE_REFL; NORM_BASIS]),29;
                !w u.
                    u dot u = (real_of_num 1)
                    ==> w dot w = (real_of_num 1)
                    ==> real_le
                        (real_pow
                         (real_sub
                          (real_mul
                           (real_div (u dot (basis :num->real^3) 1)
                           (vector_norm ((basis :num->real^3) 1)))
                          (real_div ((basis :num->real^3) 1 dot w)
                          (real_mul
                           (vector_norm ((basis :num->real^3) 1))
                          (real_of_num 1))))
                         (u dot w))
                        2)
                        (real_mul
                         (real_sub (real_of_num 1)
                         (real_pow
                          (real_div (u dot (basis :num->real^3) 1)
                          (vector_norm ((basis :num->real^3) 1)))
                         2))
                        (real_sub (real_of_num 1)
                        (real_pow
                         (real_div ((basis :num->real^3) 1 dot w)
                         (real_mul
                          (vector_norm ((basis :num->real^3) 1))
                         (real_of_num 1)))
                        2))) [31]
                  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_VECTOR_3]),30;
                u dot u = (real_of_num 1)
                ==> w dot w = (real_of_num 1)
                ==> real_le
                    (real_pow
                     (real_sub
                      (real_mul
                       (real_div (u dot (basis :num->real^3) 1)
                       (vector_norm ((basis :num->real^3) 1)))
                      (real_div ((basis :num->real^3) 1 dot w)
                      (real_mul (vector_norm ((basis :num->real^3) 1))
                      (real_of_num 1))))
                     (u dot w))
                    2)
                    (real_mul
                     (real_sub (real_of_num 1)
                     (real_pow
                      (real_div (u dot (basis :num->real^3) 1)
                      (vector_norm ((basis :num->real^3) 1)))
                     2))
                    (real_sub (real_of_num 1)
                    (real_pow
                     (real_div ((basis :num->real^3) 1 dot w)
                     (real_mul (vector_norm ((basis :num->real^3) 1))
                     (real_of_num 1)))
                    2))) [32] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY (fun t -> SPEC_TAC (t, t))
  [parse_term "u:real^3"; parse_term "w:real^3"]),8,20,19,26,25,31;
                real_le
                (real_pow
                 (real_sub
                  (real_mul
                   (real_div (u dot (basis :num->real^3) 1)
                   (vector_norm ((basis :num->real^3) 1)))
                  (real_div ((basis :num->real^3) 1 dot w)
                  (real_mul (vector_norm ((basis :num->real^3) 1))
                  (real_of_num 1))))
                 (u dot w))
                2)
                (real_mul
                 (real_sub (real_of_num 1)
                 (real_pow
                  (real_div (u dot (basis :num->real^3) 1)
                  (vector_norm ((basis :num->real^3) 1)))
                 2))
                (real_sub (real_of_num 1)
                (real_pow
                 (real_div ((basis :num->real^3) 1 dot w)
                 (real_mul (vector_norm ((basis :num->real^3) 1))
                 (real_of_num 1)))
                2))) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NORM_EQ_1])))),8,20,19,23,22,26,25,32;
                real_le
                (real_pow
                 (real_sub
                  (real_mul
                   (real_div (u dot (basis :num->real^3) 1)
                   (vector_norm ((basis :num->real^3) 1)))
                  (real_div ((basis :num->real^3) 1 dot w)
                  (real_mul (vector_norm ((basis :num->real^3) 1))
                  (real_of_num 1))))
                 (u dot w))
                2)
                (real_mul
                 (real_sub (real_of_num 1)
                 (real_pow
                  (real_div (u dot (basis :num->real^3) 1)
                  (real_mul (real_of_num 1)
                  (vector_norm ((basis :num->real^3) 1))))
                 2))
                (real_sub (real_of_num 1)
                (real_pow
                 (real_div ((basis :num->real^3) 1 dot w)
                 (real_mul (vector_norm ((basis :num->real^3) 1))
                 (real_of_num 1)))
                2))) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_SUB_RZERO; REAL_MUL_LID; REAL_DIV_1]),8,20,19,23,22,26,25,33;
                real_le
                (real_pow
                 (real_sub
                  (real_mul
                   (real_div (u dot (basis :num->real^3) 1)
                   (vector_norm ((basis :num->real^3) 1)))
                  (real_div ((basis :num->real^3) 1 dot w)
                  (real_mul (vector_norm ((basis :num->real^3) 1))
                  (real_of_num 1))))
                 (u dot w))
                2)
                (real_pow
                 (real_mul
                  (sin (vector_angle u ((basis :num->real^3) 1)))
                 (sin (vector_angle ((basis :num->real^3) 1) w)))
                2) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_POW_MUL; SIN_SQUARED_VECTOR_ANGLE]),8,20,19,23,22,26,25,34;
                real_le
                (real_abs
                (real_sub
                 (real_mul
                  (real_div (u dot (basis :num->real^3) 1)
                  (vector_norm ((basis :num->real^3) 1)))
                 (real_div ((basis :num->real^3) 1 dot w)
                 (real_mul (vector_norm ((basis :num->real^3) 1))
                 (real_of_num 1))))
                (u dot w)))
                (real_abs
                (real_mul
                 (sin (vector_angle u ((basis :num->real^3) 1)))
                (sin (vector_angle ((basis :num->real^3) 1) w)))) /\
                real_le (real_of_num 0)
                (real_mul
                 (sin (vector_angle u ((basis :num->real^3) 1)))
                (sin (vector_angle ((basis :num->real^3) 1) w))) [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SIN_VECTOR_ANGLE_POS; REAL_LE_MUL; REAL_LE_SQUARE_ABS]),8,20,19,23,22,26,25,35;
                real_le
                (real_sub
                 (real_mul
                  (real_div (u dot (basis :num->real^3) 1)
                  (vector_norm ((basis :num->real^3) 1)))
                 (real_div ((basis :num->real^3) 1 dot w)
                 (real_mul (vector_norm ((basis :num->real^3) 1))
                 (real_of_num 1))))
                (real_mul
                 (sin (vector_angle u ((basis :num->real^3) 1)))
                (sin (vector_angle ((basis :num->real^3) 1) w))))
                (u dot w) [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "abs(x - z) <= abs(y) /\\ &0 <= y ==> x - y <= z"))),8,20,19,23,22,26,25,36;
                real_le
                (real_sub
                 (real_mul
                  (real_div (u dot (basis :num->real^3) 1)
                  (real_mul (real_of_num 1)
                  (vector_norm ((basis :num->real^3) 1))))
                 (real_div ((basis :num->real^3) 1 dot w)
                 (real_mul (vector_norm ((basis :num->real^3) 1))
                 (real_of_num 1))))
                (real_mul
                 (sin (vector_angle u ((basis :num->real^3) 1)))
                (sin (vector_angle ((basis :num->real^3) 1) w))))
                (real_div (u dot w)
                (real_mul (real_of_num 1) (real_of_num 1))) [38]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LID; REAL_DIV_1]),8,20,19,23,22,26,25,37;
                real_le
                (cos
                (real_add (vector_angle u (basis 1))
                (vector_angle (basis 1) w)))
                (cos (vector_angle u w)) [39]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [COS_ADD; COS_VECTOR_ANGLE; VECTOR_SUB_RZERO]),8,20,19,23,22,26,25,38;
                real_le
                (cos
                (real_add (vector_angle u (basis 1))
                (vector_angle (basis 1) w)))
                (cos (vector_angle u w)) =
                real_le (vector_angle u w)
                (real_add (vector_angle u (basis 1))
                (vector_angle (basis 1) w))
                ==> real_le (vector_angle u w)
                    (real_add (vector_angle u (basis 1))
                    (vector_angle (basis 1) w)) [40]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),8,20,19,23,22,26,25,39;
                (real_le (real_of_num 0)
                 (real_add (vector_angle u (basis 1))
                 (vector_angle (basis 1) w)) /\
                 real_le
                 (real_add (vector_angle u (basis 1))
                 (vector_angle (basis 1) w))
                 pi /\
                 real_le (real_of_num 0) (vector_angle u w) /\
                 real_le (vector_angle u w) pi
                 ==> real_le
                     (cos
                     (real_add (vector_angle u (basis 1))
                     (vector_angle (basis 1) w)))
                     (cos (vector_angle u w)) =
                     real_le (vector_angle u w)
                     (real_add (vector_angle u (basis 1))
                     (vector_angle (basis 1) w)))
                ==> real_le (vector_angle u w)
                    (real_add (vector_angle u (basis 1))
                    (vector_angle (basis 1) w)) [41]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_ANGLE_RANGE]),8,20,19,23,22,26,25,40;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (W ((o) ((o) MP_TAC (PART_MATCH ((o) rand rand) COS_MONO_LE_EQ)) snd)),8,20,19,23,22,26,25,41;
              real_le (real_of_num 0)
              (real_add (vector_angle u (basis 1))
              (vector_angle (basis 1) w)) /\
              real_le
              (real_add (vector_angle u (basis 1))
              (vector_angle (basis 1) w))
              pi
              ==> real_le (vector_angle u w)
                  (real_add (vector_angle u (basis 1))
                  (vector_angle (basis 1) w)) [42]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),8,20,19,23,22,24;
              real_le (real_of_num 0) (vector_angle u w) /\
              real_le (vector_angle u w) pi /\
              real_le (real_of_num 0) (vector_angle u (basis 1)) /\
              real_le (vector_angle u (basis 1)) pi /\
              real_le (real_of_num 0) (vector_angle (basis 1) w) /\
              real_le (vector_angle (basis 1) w) pi /\
              (real_le (real_of_num 0)
               (real_add (vector_angle u (basis 1))
               (vector_angle (basis 1) w)) /\
               real_le
               (real_add (vector_angle u (basis 1))
               (vector_angle (basis 1) w))
               pi
               ==> real_le (vector_angle u w)
                   (real_add (vector_angle u (basis 1))
                   (vector_angle (basis 1) w))) [43]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_ANGLE_RANGE]),8,20,19,23,22,42;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "&0 <= x /\\ x <= pi /\\ &0 <= y /\\ y <= pi /\\ &0 <= z /\\ z <= pi /\\\n      (&0 <= y + z /\\ y + z <= pi ==> x <= y + z)\n      ==> x <= y + z"))),8,20,19,23,22,43;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),8,20,19,21;
        qed
          by MIZ3_HOL_BRANCHES [""] 4 (MAP_EVERY ASM_CASES_TAC
  [parse_term "u:real^3 = vec 0"; parse_term "w:real^3 = vec 0"]),8,9,12,15,18;
      qed
        by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "~(basis 1:real^3 = vec 0)") ASSUME_TAC),6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [VECTOR_MUL_LID]),4,5;
    ~(vb = (real_of_num 1))
    ==> (!u w.
    (vector_norm :real^3->real) u = (real_of_num 1) /\
    vb = (real_of_num 1) /\
    (vector_norm :real^3->real) w = (real_of_num 1)
    ==> real_le (vector_angle u w)
       (real_add (vector_angle u ((real_of_num 1) % basis 1))
       (vector_angle ((real_of_num 1) % basis 1) w))) [44]
    proof
      assume ~(vb = (real_of_num 1)) [45];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [VECTOR_MUL_LID]),45;
    !u w.
    (vector_norm :real^3->real) u = (real_of_num 1) /\
    vb = (real_of_num 1) /\
    (vector_norm :real^3->real) w = (real_of_num 1)
    ==> real_le (vector_angle u w)
    (real_add (vector_angle u ((real_of_num 1) % basis 1))
    (vector_angle ((real_of_num 1) % basis 1) w)) [46]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "vb = &1")),3,44;
    real_le (real_of_num 0) vb
    ==> (!u w.
    (vector_norm :real^3->real) u = (real_of_num 1) /\
    vb = (real_of_num 1) /\
    (vector_norm :real^3->real) w = (real_of_num 1)
    ==> real_le (vector_angle u w)
       (real_add (vector_angle u ((real_of_num 1) % basis 1))
       (vector_angle ((real_of_num 1) % basis 1) w))) [47]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),46;
    real_le (real_of_num 0) vb
    ==> (!u w.
    (vector_norm :real^3->real) u = (real_of_num 1) /\
    real_mul (real_abs vb) (real_of_num 1) = (real_of_num 1) /\
    (vector_norm :real^3->real) w = (real_of_num 1)
    ==> real_le (vector_angle u w)
       (real_add (vector_angle u (vb % basis 1))
       (vector_angle (vb % basis 1) w))) [48]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [REAL_ARITH (parse_term "&0 <= vb ==> (abs(vb) * &1 = &1 <=> vb = &1)")]),47;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NORM_MUL; NORM_BASIS; DIMINDEX_GE_1; LE_REFL]),48;
  !v.
      real_le (real_of_num 0) v
      ==> (!u w.
               (vector_norm :real^3->real) u = (real_of_num 1) /\
               (vector_norm :real^3->real) (v % basis 1) =
               (real_of_num 1) /\
               (vector_norm :real^3->real) w = (real_of_num 1)
               ==> real_le (vector_angle u w)
                   (real_add (vector_angle u (v % basis 1))
                   (vector_angle (v % basis 1) w))) [49]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "vb:real")),2;
  !u v w.
      (vector_norm :real^3->real) u = (real_of_num 1) /\
      (vector_norm :real^3->real) v = (real_of_num 1) /\
      (vector_norm :real^3->real) w = (real_of_num 1)
      ==> real_le (vector_angle u w)
          (real_add (vector_angle u v) (vector_angle v w)) [50]
    by MIZ3_HOL_BRANCHES [] 1 (GEOM_BASIS_MULTIPLE_TAC 1 (parse_term "v:real^3")),49;
  !u v w.
      (vector_norm :real^3->real) (vector_sub u (vec 0)) =
      (real_of_num 1) /\
      (vector_norm :real^3->real) (vector_sub v (vec 0)) =
      (real_of_num 1) /\
      (vector_norm :real^3->real) (vector_sub w (vec 0)) =
      (real_of_num 1)
      ==> real_le (angle (u,vec 0,w))
          (real_add (angle (u,vec 0,v)) (angle (v,vec 0,w))) [51]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [angle; VECTOR_SUB_RZERO]),50;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEOM_ORIGIN_TAC (parse_term "p:real^3")),51;
|miz})) in
  let lemma2 = Miz3_inline.prove
   (`!p u v w:real^3. angle(u,p,w) <= angle(u,p,v) + angle(v,p,w)`,
    ("@binding:Multivariate/geom.ml:1190:15:__miz3_local_54608:0", {miz|!p u v w.
    real_le ((angle :real^3#real^3#real^3->real) (u,p,w))
    (real_add ((angle :real^3#real^3#real^3->real) (u,p,v))
    ((angle :real^3#real^3#real^3->real) (v,p,w))) [1]
proof
  !u v w.
      real_le ((angle :real^3#real^3#real^3->real) (u,vec 0,w))
      (real_add ((angle :real^3#real^3#real^3->real) (u,vec 0,v))
      ((angle :real^3#real^3#real^3->real) (v,vec 0,w))) [2]
  proof
    let u v w be real^3;
    u = vec 0
    ==> real_le (angle (u,vec 0,w))
    (real_add (angle (u,vec 0,v)) (angle (v,vec 0,w))) [3]
    proof
      assume u = vec 0 [4];
      vector_angle (vector_sub u (vec 0)) (vector_sub w (vec 0)) =
      real_div pi (real_of_num 2) /\
      vector_angle (vector_sub u (vec 0)) (vector_sub v (vec 0)) =
      real_div pi (real_of_num 2) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [vector_angle; VECTOR_SUB_RZERO]),4;
      angle (u,vec 0,w) = real_div pi (real_of_num 2) /\
      angle (u,vec 0,v) = real_div pi (real_of_num 2) /\
      real_le (real_of_num 0) (angle (v,vec 0,w)) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [angle; VECTOR_ANGLE_RANGE]),4,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "x = pi / &2 /\\ y = pi / &2 /\\ &0 <= z\n                               ==> x <= y + z"))),4,6;
    ~(u = vec 0)
    ==> real_le (angle (u,vec 0,w))
    (real_add (angle (u,vec 0,v)) (angle (v,vec 0,w))) [7]
    proof
      assume ~(u = vec 0) [8];
      v = vec 0
      ==> real_le (angle (u,vec 0,w))
          (real_add (angle (u,vec 0,v)) (angle (v,vec 0,w))) [9]
      proof
        assume v = vec 0 [10];
        vector_angle (vector_sub u (vec 0)) (vector_sub v (vec 0)) =
        real_div pi (real_of_num 2) /\
        vector_angle (vector_sub v (vec 0)) (vector_sub w (vec 0)) =
        real_div pi (real_of_num 2) [11]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [vector_angle; VECTOR_SUB_RZERO]),8,10;
        real_le (angle (u,vec 0,w)) pi /\
        angle (u,vec 0,v) = real_div pi (real_of_num 2) /\
        angle (v,vec 0,w) = real_div pi (real_of_num 2) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [angle; VECTOR_ANGLE_RANGE]),8,10,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "x <= pi /\\ y = pi / &2 /\\ z = pi / &2\n                               ==> x <= y + z"))),8,10,12;
      ~(v = vec 0)
      ==> real_le (angle (u,vec 0,w))
          (real_add (angle (u,vec 0,v)) (angle (v,vec 0,w))) [13]
      proof
        assume ~(v = vec 0) [14];
        w = vec 0
        ==> real_le (angle (u,vec 0,w))
            (real_add (angle (u,vec 0,v)) (angle (v,vec 0,w))) [15]
        proof
          assume w = vec 0 [16];
          vector_angle (vector_sub u (vec 0)) (vector_sub w (vec 0)) =
          real_div pi (real_of_num 2) /\
          vector_angle (vector_sub v (vec 0)) (vector_sub w (vec 0)) =
          real_div pi (real_of_num 2) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [vector_angle; VECTOR_SUB_RZERO]),8,14,16;
          angle (u,vec 0,w) = real_div pi (real_of_num 2) /\
          real_le (real_of_num 0) (angle (u,vec 0,v)) /\
          angle (v,vec 0,w) = real_div pi (real_of_num 2) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [angle; VECTOR_ANGLE_RANGE]),8,14,16,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "x = pi / &2 /\\ &0 <= y /\\ z = pi / &2\n                               ==> x <= y + z"))),8,14,16,18;
        ~(w = vec 0)
        ==> real_le (angle (u,vec 0,w))
            (real_add (angle (u,vec 0,v)) (angle (v,vec 0,w))) [19]
        proof
          assume ~(w = vec 0) [20];
          real_le
          (if real_inv (vector_norm u) = (real_of_num 0)
           then real_div pi (real_of_num 2)
           else if real_le (real_of_num 0) (real_inv (vector_norm u))
                then if real_inv (vector_norm w) = (real_of_num 0)
                     then real_div pi (real_of_num 2)
                     else if real_le (real_of_num 0)
                             (real_inv (vector_norm w))
                          then vector_angle u w
                          else real_sub pi (vector_angle u w)
                else real_sub pi
                     (if real_inv (vector_norm w) = (real_of_num 0)
                      then real_div pi (real_of_num 2)
                      else if real_le (real_of_num 0)
                              (real_inv (vector_norm w))
                           then vector_angle u w
                           else real_sub pi (vector_angle u w)))
          (real_add
           (if real_inv (vector_norm u) = (real_of_num 0)
            then real_div pi (real_of_num 2)
            else if real_le (real_of_num 0) (real_inv (vector_norm u))
                 then if real_inv (vector_norm v) = (real_of_num 0)
                      then real_div pi (real_of_num 2)
                      else if real_le (real_of_num 0)
                              (real_inv (vector_norm v))
                           then vector_angle u v
                           else real_sub pi (vector_angle u v)
                 else real_sub pi
                      (if real_inv (vector_norm v) = (real_of_num 0)
                       then real_div pi (real_of_num 2)
                       else if real_le (real_of_num 0)
                               (real_inv (vector_norm v))
                            then vector_angle u v
                            else real_sub pi (vector_angle u v)))
          (if real_inv (vector_norm v) = (real_of_num 0)
           then real_div pi (real_of_num 2)
           else if real_le (real_of_num 0) (real_inv (vector_norm v))
                then if real_inv (vector_norm w) = (real_of_num 0)
                     then real_div pi (real_of_num 2)
                     else if real_le (real_of_num 0)
                             (real_inv (vector_norm w))
                          then vector_angle v w
                          else real_sub pi (vector_angle v w)
                else real_sub pi
                     (if real_inv (vector_norm w) = (real_of_num 0)
                      then real_div pi (real_of_num 2)
                      else if real_le (real_of_num 0)
                              (real_inv (vector_norm w))
                           then vector_angle v w
                           else real_sub pi (vector_angle v w))))
          ==> real_le (vector_angle u w)
              (real_add (vector_angle u v) (vector_angle v w)) [21]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [REAL_INV_EQ_0; NORM_EQ_0; REAL_LE_INV_EQ; NORM_POS_LE]),8,14,20;
          real_le
          (vector_angle (real_inv (vector_norm u) % u)
          (real_inv (vector_norm w) % w))
          (real_add
           (vector_angle (real_inv (vector_norm u) % u)
           (real_inv (vector_norm v) % v))
          (vector_angle (real_inv (vector_norm v) % v)
          (real_inv (vector_norm w) % w)))
          ==> real_le (vector_angle u w)
              (real_add (vector_angle u v) (vector_angle v w)) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_ANGLE_LMUL; VECTOR_ANGLE_RMUL]),8,14,20,21;
          (real_mul (real_abs (real_inv (vector_norm u)))
           (vector_norm u) =
           (real_of_num 1) /\
           real_mul (real_abs (real_inv (vector_norm v)))
           (vector_norm v) =
           (real_of_num 1) /\
           real_mul (real_abs (real_inv (vector_norm w)))
           (vector_norm w) =
           (real_of_num 1)
           ==> real_le
               (vector_angle (real_inv (vector_norm u) % u)
               (real_inv (vector_norm w) % w))
               (real_add
                (vector_angle (real_inv (vector_norm u) % u)
                (real_inv (vector_norm v) % v))
               (vector_angle (real_inv (vector_norm v) % v)
               (real_inv (vector_norm w) % w))))
          ==> real_le (vector_angle u w)
              (real_add (vector_angle u v) (vector_angle v w)) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [REAL_ABS_INV; REAL_ABS_NORM; REAL_MUL_LINV; NORM_EQ_0]),8,14,20,22;
          (vector_norm
           (vector_sub (real_inv (vector_norm u) % u) (vec 0)) =
           (real_of_num 1) /\
           vector_norm
           (vector_sub (real_inv (vector_norm v) % v) (vec 0)) =
           (real_of_num 1) /\
           vector_norm
           (vector_sub (real_inv (vector_norm w) % w) (vec 0)) =
           (real_of_num 1)
           ==> real_le
               (angle
               (real_inv (vector_norm u) % u,
                vec 0,
                real_inv (vector_norm w) % w))
               (real_add
                (angle
                (real_inv (vector_norm u) % u,
                 vec 0,
                 real_inv (vector_norm v) % v))
               (angle
               (real_inv (vector_norm v) % v,
                vec 0,
                real_inv (vector_norm w) % w))))
          ==> real_le (angle (u,vec 0,w))
              (real_add (angle (u,vec 0,v)) (angle (v,vec 0,w))) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [angle; VECTOR_SUB_RZERO; NORM_MUL]),8,14,20,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (exec_tactic "let lemma1 =\n  Miz3_import_facts.get\n    \"@binding:Multivariate/geom.ml:1152:15:__miz3_local_52520:0\" in\nMP_TAC\n  (ISPECL\n     [parse_term \"vec 0:real^3\";\n     parse_term \"inv(norm u) % u:real^3\";\n     parse_term \"inv(norm v) % v:real^3\";\n     parse_term \"inv(norm w) % w:real^3\"] lemma1)"),8,14,20,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "w:real^3 = vec 0")),8,14,15,19;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "v:real^3 = vec 0")),8,9,13;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "u:real^3 = vec 0")),3,7;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEOM_ORIGIN_TAC (parse_term "p:real^3")),2;
|miz})) in
  (Miz3_inline.tactic ("@binding:Multivariate/geom.ml:1136:4:ANGLE_TRIANGLE_LAW:0", {miz|!p (u :real^N) v w.
    real_le (angle ((u :real^N),p,w))
    (real_add (angle ((u :real^N),p,v)) (angle (v,p,w))) [1]
proof
  dimindex (:3) <= dimindex (:N)
  ==> (!p (u :real^N) v w.
           real_le (angle ((u :real^N),p,w))
           (real_add (angle ((u :real^N),p,v)) (angle (v,p,w)))) [2]
  proof
    assume dimindex (:3) <= dimindex (:N) [3];
    (!(u :real^N).
    !v w.
    real_le (angle (u,vec 0,w))
    (real_add (angle (u,vec 0,v)) (angle (v,vec 0,w)))) [4]
    proof
      let u v w be real^N;
      (if u IN {v, w}
       then if v IN {w}
            then if w IN {} then 0 else SUC 0
            else SUC (if w IN {} then 0 else SUC 0)
       else SUC
            (if v IN {w}
             then if w IN {} then 0 else SUC 0
             else SUC (if w IN {} then 0 else SUC 0))) <=
      3 [5] by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),3;
      CARD {u, v, w} <= dimindex (:3) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [DIMINDEX_3; CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY]),3,5;
      dim {u, v, w} <= CARD {u, v, w} /\
      CARD {u, v, w} <= dimindex (:3) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [DIM_LE_CARD; FINITE_INSERT; FINITE_EMPTY]),3,6;
      ?n. dim {u, v, w} <= n /\ n <= dimindex (:3) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "CARD{u:real^N,v,w}")),3,7;
      dim {u, v, w} <= dimindex (:3) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC LE_TRANS),3,8;
      subspace (span {u, v, w}) /\
      dim (span {u, v, w}) <= dimindex (:3) /\
      dimindex (:3) <= dimindex (:N) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [SUBSPACE_SPAN; DIM_SPAN]),3,9;
      !f.
          (!x. vector_norm (f x) = vector_norm x)
          ==> span {u, v, w} SUBSET IMAGE f (:real^3)
          ==> linear f
          ==> real_le (angle (u,vec 0,w))
              (real_add (angle (u,vec 0,v)) (angle (v,vec 0,w))) [11]
      proof
        let f be real^3->real^N;
        assume !x. vector_norm (f x) = vector_norm x [12];
        assume span {u, v, w} SUBSET IMAGE f (:real^3) [13];
        assume linear f [14];
        {u, v, w} SUBSET IMAGE f (:real^3) [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [SUBSET; SPAN_INC]),3,14,13,12;
        !x'' x' x.
            w = f x''
            ==> v = f x'
            ==> u = f x
            ==> real_le (angle (u,f (vec 0),w))
                (real_add (angle (u,f (vec 0),v))
                (angle (v,f (vec 0),w))) [16]
        proof
          let x'' x' x be real^3;
          assume w = f x'' [17];
          assume v = f x' [18];
          assume u = f x [19];
          !(s:real^3->bool).
              (!(p:bool) (x:real^3) (y:real^3).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (if (p:bool)
                        then (f:real^3->real^N) (x:real^3)
                        else (f:real^3->real^N) (y:real^3)) =
                       (f:real^3->real^N)
                       (if (p:bool) then (x:real^3) else (y:real^3))) /\
              (!(p:bool) (s:real^3->bool) (t:real^3->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (if (p:bool)
                        then (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                             (f:real^3->real^N)
                             (s:real^3->bool)
                        else (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                             (f:real^3->real^N)
                             (t:real^3->bool)) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (if (p:bool)
                        then (s:real^3->bool)
                        else (t:real^3->bool))) /\
              (!(x:real^3) (s:real^3->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (f:real^3->real^N) (x:real^3) INSERT
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (s:real^3->bool) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((x:real^3) INSERT (s:real^3->bool))) /\
              (!(s:real^3->bool) (x:real^3).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (s:real^3->bool) DELETE
                       (f:real^3->real^N) (x:real^3) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((s:real^3->bool) DELETE (x:real^3))) /\
              (!(s:real^3->bool) (t:real^3->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (s:real^3->bool) INTER
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (t:real^3->bool) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((s:real^3->bool) INTER (t:real^3->bool))) /\
              (!(s:real^3->bool) (t:real^3->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (s:real^3->bool) UNION
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (t:real^3->bool) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((s:real^3->bool) UNION (t:real^3->bool))) /\
              (!(u:(real^3->bool)->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (UNIONS:((real^N->bool)->bool)->real^N->bool)
                       ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                        ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N))
                       (u:(real^3->bool)->bool)) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((UNIONS:((real^3->bool)->bool)->real^3->bool)
                       (u:(real^3->bool)->bool))) /\
              (!(s:real^3->bool) (t:real^3->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (s:real^3->bool) DIFF
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (t:real^3->bool) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((s:real^3->bool) DIFF (t:real^3->bool))) /\
              (!(s:real^3->bool) (x:real^3).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (s:real^3->bool)
                       ((f:real^3->real^N) (x:real^3)) =
                       (s:real^3->bool) (x:real^3)) /\
              (!(x:real^3) (s:real^3->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((f:real^3->real^N) (x:real^3) IN
                        (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (s:real^3->bool)) =
                       ((x:real^3) IN (s:real^3->bool))) /\
              (!(xs:num->real^3) (n:num).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((f:real^3->real^N) o (xs:num->real^3)) (n:num) =
                       (f:real^3->real^N) ((xs:num->real^3) (n:num))) /\
              (!(pt:real^1->real^3) (tt:real^1).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((f:real^3->real^N) o (pt:real^1->real^3))
                       (tt:real^1) =
                       (f:real^3->real^N)
                       ((pt:real^1->real^3) (tt:real^1))) /\
              (!(g:?691892->real^3) (k:?691892->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (IMAGE:(?691892->real^N)->(?691892->bool)->real^N->bool)
                       ((f:real^3->real^N) o (g:?691892->real^3))
                       (k:?691892->bool) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((IMAGE:(?691892->real^3)->(?691892->bool)->real^3->bool)
                        (g:?691892->real^3)
                       (k:?691892->bool))) /\
              (!(s:real^3->bool) (t:real^3->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (DISJOINT:(real^N->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool))
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (t:real^3->bool)) =
                       (DISJOINT:(real^3->bool)->(real^3->bool)->bool)
                       (s:real^3->bool)
                       (t:real^3->bool)) /\
              (!(s:real^3->bool) (t:real^3->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (s:real^3->bool) SUBSET
                        (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (t:real^3->bool)) =
                       ((s:real^3->bool) SUBSET (t:real^3->bool))) /\
              (!(s:real^3->bool) (t:real^3->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (s:real^3->bool) PSUBSET
                        (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (t:real^3->bool)) =
                       ((s:real^3->bool) PSUBSET (t:real^3->bool))) /\
              (!(s:real^3->bool) (t:real^3->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (s:real^3->bool) =
                        (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (t:real^3->bool)) =
                       (s:real^3->bool) =
                       (t:real^3->bool)) /\
              (!(s:real^3->bool) (n:num).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (s:real^3->bool) HAS_SIZE
                        (n:num)) =
                       ((s:real^3->bool) HAS_SIZE (n:num))) /\
              (!(s:real^3->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (FINITE:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (FINITE:(real^3->bool)->bool) (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (INFINITE:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (INFINITE:(real^3->bool)->bool) (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (COUNTABLE:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (COUNTABLE:(real^3->bool)->bool)
                       (s:real^3->bool)) /\
              (!(p:bool) (x:real^3->bool) (y:real^3->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (if (p:bool)
                        then (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                             (f:real^3->real^N)
                             (x:real^3->bool)
                        else (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                             (f:real^3->real^N)
                             (y:real^3->bool)) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (if (p:bool)
                        then (x:real^3->bool)
                        else (y:real^3->bool))) /\
              (!(p:bool) (s:(real^3->bool)->bool) (t:(real^3->bool)->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (if (p:bool)
                        then (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                             ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                             (f:real^3->real^N))
                             (s:(real^3->bool)->bool)
                        else (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                             ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                             (f:real^3->real^N))
                             (t:(real^3->bool)->bool)) =
                       (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N))
                       (if (p:bool)
                        then (s:(real^3->bool)->bool)
                        else (t:(real^3->bool)->bool))) /\
              (!(x:real^3->bool) (s:(real^3->bool)->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (x:real^3->bool) INSERT
                       (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N))
                       (s:(real^3->bool)->bool) =
                       (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N))
                       ((x:real^3->bool) INSERT
                        (s:(real^3->bool)->bool))) /\
              (!(s:(real^3->bool)->bool) (x:real^3->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N))
                       (s:(real^3->bool)->bool) DELETE
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (x:real^3->bool) =
                       (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N))
                       ((s:(real^3->bool)->bool) DELETE
                        (x:real^3->bool))) /\
              (!(s:(real^3->bool)->bool) (t:(real^3->bool)->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N))
                       (s:(real^3->bool)->bool) INTER
                       (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N))
                       (t:(real^3->bool)->bool) =
                       (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N))
                       ((s:(real^3->bool)->bool) INTER
                        (t:(real^3->bool)->bool))) /\
              (!(s:(real^3->bool)->bool) (t:(real^3->bool)->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N))
                       (s:(real^3->bool)->bool) UNION
                       (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N))
                       (t:(real^3->bool)->bool) =
                       (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N))
                       ((s:(real^3->bool)->bool) UNION
                        (t:(real^3->bool)->bool))) /\
              (!(u:((real^3->bool)->bool)->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (UNIONS:(((real^N->bool)->bool)->bool)->(real^N->bool)->bool)
                       ((IMAGE:(((real^3->bool)->bool)->(real^N->bool)->bool)->(((real^3->bool)->bool)->bool)->((real^N->bool)->bool)->bool)
                        ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                        ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)))
                       (u:((real^3->bool)->bool)->bool)) =
                       (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N))
                       ((UNIONS:(((real^3->bool)->bool)->bool)->(real^3->bool)->bool)
                       (u:((real^3->bool)->bool)->bool))) /\
              (!(s:(real^3->bool)->bool) (t:(real^3->bool)->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N))
                       (s:(real^3->bool)->bool) DIFF
                       (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N))
                       (t:(real^3->bool)->bool) =
                       (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N))
                       ((s:(real^3->bool)->bool) DIFF
                        (t:(real^3->bool)->bool))) /\
              (!(s:(real^3->bool)->bool) (x:real^3->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N))
                       (s:(real^3->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (x:real^3->bool)) =
                       (s:(real^3->bool)->bool) (x:real^3->bool)) /\
              (!(x:real^3->bool) (s:(real^3->bool)->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (x:real^3->bool) IN
                        (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                        ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N))
                        (s:(real^3->bool)->bool)) =
                       ((x:real^3->bool) IN (s:(real^3->bool)->bool))) /\
              (!(xs:num->real^3->bool) (n:num).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N) o
                        (xs:num->real^3->bool))
                       (n:num) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((xs:num->real^3->bool) (n:num))) /\
              (!(pt:real^1->real^3->bool) (tt:real^1).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N) o
                        (pt:real^1->real^3->bool))
                       (tt:real^1) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((pt:real^1->real^3->bool) (tt:real^1))) /\
              (!(g:?691892->real^3->bool) (k:?691892->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (IMAGE:(?691892->real^N->bool)->(?691892->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N) o
                        (g:?691892->real^3->bool))
                       (k:?691892->bool) =
                       (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N))
                       ((IMAGE:(?691892->real^3->bool)->(?691892->bool)->(real^3->bool)->bool)
                        (g:?691892->real^3->bool)
                       (k:?691892->bool))) /\
              (!(s:(real^3->bool)->bool) (t:(real^3->bool)->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (DISJOINT:((real^N->bool)->bool)->((real^N->bool)->bool)->bool)
                       ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                        ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N))
                       (s:(real^3->bool)->bool))
                       ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                        ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N))
                       (t:(real^3->bool)->bool)) =
                       (DISJOINT:((real^3->bool)->bool)->((real^3->bool)->bool)->bool)
                       (s:(real^3->bool)->bool)
                       (t:(real^3->bool)->bool)) /\
              (!(s:(real^3->bool)->bool) (t:(real^3->bool)->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                        ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N))
                        (s:(real^3->bool)->bool) SUBSET
                        (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                        ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N))
                        (t:(real^3->bool)->bool)) =
                       ((s:(real^3->bool)->bool) SUBSET
                        (t:(real^3->bool)->bool))) /\
              (!(s:(real^3->bool)->bool) (t:(real^3->bool)->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                        ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N))
                        (s:(real^3->bool)->bool) PSUBSET
                        (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                        ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N))
                        (t:(real^3->bool)->bool)) =
                       ((s:(real^3->bool)->bool) PSUBSET
                        (t:(real^3->bool)->bool))) /\
              (!(s:(real^3->bool)->bool) (t:(real^3->bool)->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                        ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N))
                        (s:(real^3->bool)->bool) =
                        (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                        ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N))
                        (t:(real^3->bool)->bool)) =
                       (s:(real^3->bool)->bool) =
                       (t:(real^3->bool)->bool)) /\
              (!(s:(real^3->bool)->bool) (n:num).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                        ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N))
                        (s:(real^3->bool)->bool) HAS_SIZE
                        (n:num)) =
                       ((s:(real^3->bool)->bool) HAS_SIZE (n:num))) /\
              (!(s:(real^3->bool)->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (FINITE:((real^N->bool)->bool)->bool)
                       ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                        ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N))
                       (s:(real^3->bool)->bool)) =
                       (FINITE:((real^3->bool)->bool)->bool)
                       (s:(real^3->bool)->bool)) /\
              (!(s:(real^3->bool)->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (INFINITE:((real^N->bool)->bool)->bool)
                       ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                        ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N))
                       (s:(real^3->bool)->bool)) =
                       (INFINITE:((real^3->bool)->bool)->bool)
                       (s:(real^3->bool)->bool)) /\
              (!(s:(real^3->bool)->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (COUNTABLE:((real^N->bool)->bool)->bool)
                       ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                        ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N))
                       (s:(real^3->bool)->bool)) =
                       (COUNTABLE:((real^3->bool)->bool)->bool)
                       (s:(real^3->bool)->bool)) /\
              (!(s:(real^3->bool)->bool).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3)) /\
                   (!(y:real^N).
                        ?(x:real^3).
                            (f:real^3->real^N) (x:real^3) = (y:real^N))
                   ==> (INTERS:((real^N->bool)->bool)->real^N->bool)
                       ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                        ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N))
                       (s:(real^3->bool)->bool)) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((INTERS:((real^3->bool)->bool)->real^3->bool)
                       (s:(real^3->bool)->bool))) /\
              (!(x:real^3) (y:real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (vector_add:real^N->real^N->real^N)
                       ((f:real^3->real^N) (x:real^3))
                       ((f:real^3->real^N) (y:real^3)) =
                       (f:real^3->real^N)
                       ((vector_add:real^3->real^3->real^3) (x:real^3)
                       (y:real^3))) /\
              (!(c:real) (x:real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (c:real) % (f:real^3->real^N) (x:real^3) =
                       (f:real^3->real^N) ((c:real) % (x:real^3))) /\
              (!(x:real^3) (y:real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (vector_sub:real^N->real^N->real^N)
                       ((f:real^3->real^N) (x:real^3))
                       ((f:real^3->real^N) (y:real^3)) =
                       (f:real^3->real^N)
                       ((vector_sub:real^3->real^3->real^3) (x:real^3)
                       (y:real^3))) /\
              (!(x:real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (vector_neg:real^N->real^N)
                       ((f:real^3->real^N) (x:real^3)) =
                       (f:real^3->real^N)
                       ((vector_neg:real^3->real^3) (x:real^3))) /\
              (!(a:real^3) (b:real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (midpoint:real^N#real^N->real^N)
                       ((f:real^3->real^N) (a:real^3),
                        (f:real^3->real^N) (b:real^3)) =
                       (f:real^3->real^N)
                       ((midpoint:real^3#real^3->real^3)
                       ((a:real^3),(b:real^3)))) /\
              (!(x:real^3).
                   (!(x:real^3).
                        (vector_norm:real^N->real)
                        ((f:real^3->real^N) (x:real^3)) =
                        (vector_norm:real^3->real) (x:real^3))
                   ==> (vector_norm:real^N->real)
                       ((f:real^3->real^N) (x:real^3)) =
                       (vector_norm:real^3->real) (x:real^3)) /\
              (!(x:real^3) (y:real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3).
                        (vector_norm:real^N->real)
                        ((f:real^3->real^N) (x:real^3)) =
                        (vector_norm:real^3->real) (x:real^3))
                   ==> (f:real^3->real^N) (x:real^3) dot
                       (f:real^3->real^N) (y:real^3) =
                       (x:real^3) dot (y:real^3)) /\
              (!(x:real^3) (y:real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3).
                        (vector_norm:real^N->real)
                        ((f:real^3->real^N) (x:real^3)) =
                        (vector_norm:real^3->real) (x:real^3))
                   ==> (distance:real^N#real^N->real)
                       ((f:real^3->real^N) (x:real^3),
                        (f:real^3->real^N) (y:real^3)) =
                       (distance:real^3#real^3->real)
                       ((x:real^3),(y:real^3))) /\
              (!(x:real^3) (y:real^3).
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)) =
                       (x:real^3) =
                       (y:real^3)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (subspace:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (subspace:(real^3->bool)->bool) (s:real^3->bool)) /\
              (!(x:real^3) (y:real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3).
                        (vector_norm:real^N->real)
                        ((f:real^3->real^N) (x:real^3)) =
                        (vector_norm:real^3->real) (x:real^3))
                   ==> (orthogonal:real^N->real^N->bool)
                       ((f:real^3->real^N) (x:real^3))
                       ((f:real^3->real^N) (y:real^3)) =
                       (orthogonal:real^3->real^3->bool) (x:real^3)
                       (y:real^3)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (span:(real^N->bool)->real^N->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((span:(real^3->bool)->real^3->bool)
                       (s:real^3->bool))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (dependent:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (dependent:(real^3->bool)->bool)
                       (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (independent:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (independent:(real^3->bool)->bool)
                       (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (dim:(real^N->bool)->num)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (dim:(real^3->bool)->num) (s:real^3->bool)) /\
              (!(x:real^3) (l:(real^3)list).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (MEM:real^N->(real^N)list->bool)
                       ((f:real^3->real^N) (x:real^3))
                       ((MAP:(real^3->real^N)->(real^3)list->(real^N)list)
                        (f:real^3->real^N)
                       (l:(real^3)list)) =
                       (MEM:real^3->(real^3)list->bool) (x:real^3)
                       (l:(real^3)list)) /\
              (!(l:(real^3)list).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (LENGTH:(real^N)list->num)
                       ((MAP:(real^3->real^N)->(real^3)list->(real^N)list)
                        (f:real^3->real^N)
                       (l:(real^3)list)) =
                       (LENGTH:(real^3)list->num) (l:(real^3)list)) /\
              (!(h:real^3) (t:(real^3)list).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (CONS:real^N->(real^N)list->(real^N)list)
                       ((f:real^3->real^N) (h:real^3))
                       ((MAP:(real^3->real^N)->(real^3)list->(real^N)list)
                        (f:real^3->real^N)
                       (t:(real^3)list)) =
                       (MAP:(real^3->real^N)->(real^3)list->(real^N)list)
                       (f:real^3->real^N)
                       ((CONS:real^3->(real^3)list->(real^3)list)
                        (h:real^3)
                       (t:(real^3)list))) /\
              (!(l1:(real^3)list) (l2:(real^3)list).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (APPEND:(real^N)list->(real^N)list->(real^N)list)
                       ((MAP:(real^3->real^N)->(real^3)list->(real^N)list)
                        (f:real^3->real^N)
                       (l1:(real^3)list))
                       ((MAP:(real^3->real^N)->(real^3)list->(real^N)list)
                        (f:real^3->real^N)
                       (l2:(real^3)list)) =
                       (MAP:(real^3->real^N)->(real^3)list->(real^N)list)
                       (f:real^3->real^N)
                       ((APPEND:(real^3)list->(real^3)list->(real^3)list)
                        (l1:(real^3)list)
                       (l2:(real^3)list))) /\
              (!(l:(real^3)list).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (REVERSE:(real^N)list->(real^N)list)
                       ((MAP:(real^3->real^N)->(real^3)list->(real^N)list)
                        (f:real^3->real^N)
                       (l:(real^3)list)) =
                       (MAP:(real^3->real^N)->(real^3)list->(real^N)list)
                       (f:real^3->real^N)
                       ((REVERSE:(real^3)list->(real^3)list)
                       (l:(real^3)list))) /\
              (!(v:real^3) (x:real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3).
                        (vector_norm:real^N->real)
                        ((f:real^3->real^N) (x:real^3)) =
                        (vector_norm:real^3->real) (x:real^3))
                   ==> (reflect_along:real^N->real^N->real^N)
                       ((f:real^3->real^N) (v:real^3))
                       ((f:real^3->real^N) (x:real^3)) =
                       (f:real^3->real^N)
                       ((reflect_along:real^3->real^3->real^3)
                        (v:real^3)
                       (x:real^3))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (collinear:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (collinear:(real^3->bool)->bool)
                       (s:real^3->bool)) /\
              (!(x:real^3) (r:real).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(y:real^N).
                        ?(x:real^3).
                            (f:real^3->real^N) (x:real^3) = (y:real^N)) /\
                   (!(x:real^3).
                        (vector_norm:real^N->real)
                        ((f:real^3->real^N) (x:real^3)) =
                        (vector_norm:real^3->real) (x:real^3))
                   ==> (ball:real^N#real->real^N->bool)
                       ((f:real^3->real^N) (x:real^3),(r:real)) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((ball:real^3#real->real^3->bool)
                       ((x:real^3),(r:real)))) /\
              (!(x:real^3) (r:real).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(y:real^N).
                        ?(x:real^3).
                            (f:real^3->real^N) (x:real^3) = (y:real^N)) /\
                   (!(x:real^3).
                        (vector_norm:real^N->real)
                        ((f:real^3->real^N) (x:real^3)) =
                        (vector_norm:real^3->real) (x:real^3))
                   ==> (cball:real^N#real->real^N->bool)
                       ((f:real^3->real^N) (x:real^3),(r:real)) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((cball:real^3#real->real^3->bool)
                       ((x:real^3),(r:real)))) /\
              (!(x:real^3) (r:real).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(y:real^N).
                        ?(x:real^3).
                            (f:real^3->real^N) (x:real^3) = (y:real^N)) /\
                   (!(x:real^3).
                        (vector_norm:real^N->real)
                        ((f:real^3->real^N) (x:real^3)) =
                        (vector_norm:real^3->real) (x:real^3))
                   ==> (sphere:real^N#real->real^N->bool)
                       ((f:real^3->real^N) (x:real^3),(r:real)) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((sphere:real^3#real->real^3->bool)
                       ((x:real^3),(r:real)))) /\
              (!(s:real^3->bool) (t:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (open_in:(real^N)topology->(real^N->bool)->bool)
                       ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                        (euclidean:(real^N)topology)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (t:real^3->bool)))
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (open_in:(real^3)topology->(real^3->bool)->bool)
                       ((subtopology:(real^3)topology->(real^3->bool)->(real^3)topology)
                        (euclidean:(real^3)topology)
                       (t:real^3->bool))
                       (s:real^3->bool)) /\
              (!(s:real^3->bool) (t:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (closed_in:(real^N)topology->(real^N->bool)->bool)
                       ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                        (euclidean:(real^N)topology)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (t:real^3->bool)))
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (closed_in:(real^3)topology->(real^3->bool)->bool)
                       ((subtopology:(real^3)topology->(real^3->bool)->(real^3)topology)
                        (euclidean:(real^3)topology)
                       (t:real^3->bool))
                       (s:real^3->bool)) /\
              (!(a:real^3) (b:real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (closed_segment:(real^N#real^N)list->real^N->bool)
                       [(f:real^3->real^N) (a:real^3),
                        (f:real^3->real^N) (b:real^3)] =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((closed_segment:(real^3#real^3)list->real^3->bool)
                       [(a:real^3),(b:real^3)])) /\
              (!(a:real^3) (b:real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (open_segment:real^N#real^N->real^N->bool)
                       ((f:real^3->real^N) (a:real^3),
                        (f:real^3->real^N) (b:real^3)) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((open_segment:real^3#real^3->real^3->bool)
                       ((a:real^3),(b:real^3)))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (bounded:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (bounded:(real^3->bool)->bool) (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (compact:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (compact:(real^3->bool)->bool) (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (connected:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (connected:(real^3->bool)->bool)
                       (s:real^3->bool)) /\
              (!(s:real^3->bool) (x:real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3)) /\
                   (!(y:real^N).
                        ?(x:real^3).
                            (f:real^3->real^N) (x:real^3) = (y:real^N))
                   ==> (connected_component:(real^N->bool)->real^N->real^N->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool))
                       ((f:real^3->real^N) (x:real^3)) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((connected_component:(real^3->bool)->real^3->real^3->bool)
                        (s:real^3->bool)
                       (x:real^3))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3)) /\
                   (!(y:real^N).
                        ?(x:real^3).
                            (f:real^3->real^N) (x:real^3) = (y:real^N))
                   ==> (components:(real^N->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N))
                       ((components:(real^3->bool)->(real^3->bool)->bool)
                       (s:real^3->bool))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3).
                        (vector_norm:real^N->real)
                        ((f:real^3->real^N) (x:real^3)) =
                        (vector_norm:real^3->real) (x:real^3))
                   ==> (diameter:(real^N->bool)->real)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (diameter:(real^3->bool)->real) (s:real^3->bool)) /\
              (!(s:real^3->bool) (t:A->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (s:real^3->bool) =_c
                        (t:A->bool)) =
                       ((s:real^3->bool) =_c (t:A->bool))) /\
              (!(s:A->bool) (t:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((s:A->bool) =_c
                        (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (t:real^3->bool)) =
                       ((s:A->bool) =_c (t:real^3->bool))) /\
              (!(s:real^3->bool) (t:A->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (s:real^3->bool) <_c
                        (t:A->bool)) =
                       ((s:real^3->bool) <_c (t:A->bool))) /\
              (!(s:A->bool) (t:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((s:A->bool) <_c
                        (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (t:real^3->bool)) =
                       ((s:A->bool) <_c (t:real^3->bool))) /\
              (!(s:real^3->bool) (t:A->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (s:real^3->bool) <=_c
                        (t:A->bool)) =
                       ((s:real^3->bool) <=_c (t:A->bool))) /\
              (!(s:A->bool) (t:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((s:A->bool) <=_c
                        (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (t:real^3->bool)) =
                       ((s:A->bool) <=_c (t:real^3->bool))) /\
              (!(s:real^3->bool) (t:A->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (s:real^3->bool) >_c
                        (t:A->bool)) =
                       ((s:real^3->bool) >_c (t:A->bool))) /\
              (!(s:A->bool) (t:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((s:A->bool) >_c
                        (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (t:real^3->bool)) =
                       ((s:A->bool) >_c (t:real^3->bool))) /\
              (!(s:real^3->bool) (t:A->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (s:real^3->bool) >=_c
                        (t:A->bool)) =
                       ((s:real^3->bool) >=_c (t:A->bool))) /\
              (!(s:A->bool) (t:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((s:A->bool) >=_c
                        (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (t:real^3->bool)) =
                       ((s:A->bool) >=_c (t:real^3->bool))) /\
              (!(s:real^3->bool) (t:real^?856909->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (s:real^3->bool) homeomorphic
                        (t:real^?856909->bool)) =
                       ((s:real^3->bool) homeomorphic
                        (t:real^?856909->bool))) /\
              (!(s:real^?856960->bool) (t:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((s:real^?856960->bool) homeomorphic
                        (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (t:real^3->bool)) =
                       ((s:real^?856960->bool) homeomorphic
                        (t:real^3->bool))) /\
              (!(u:real^3->bool) (s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                       (euclidean:(real^N)topology)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (u:real^3->bool)) derived_set_of
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (s:real^3->bool) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((subtopology:(real^3)topology->(real^3->bool)->(real^3)topology)
                        (euclidean:(real^3)topology)
                        (u:real^3->bool) derived_set_of
                        (s:real^3->bool))) /\
              (!(u:real^3->bool) (s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                       (euclidean:(real^N)topology)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (u:real^3->bool)) closure_of
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (s:real^3->bool) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((subtopology:(real^3)topology->(real^3->bool)->(real^3)topology)
                        (euclidean:(real^3)topology)
                        (u:real^3->bool) closure_of
                        (s:real^3->bool))) /\
              (!(u:real^3->bool) (s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                       (euclidean:(real^N)topology)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (u:real^3->bool)) frontier_of
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (s:real^3->bool) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((subtopology:(real^3)topology->(real^3->bool)->(real^3)topology)
                        (euclidean:(real^3)topology)
                        (u:real^3->bool) frontier_of
                        (s:real^3->bool))) /\
              (!(u:real^3->bool) (s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                       (euclidean:(real^N)topology)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (u:real^3->bool)) interior_of
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (s:real^3->bool) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((subtopology:(real^3)topology->(real^3->bool)->(real^3)topology)
                        (euclidean:(real^3)topology)
                        (u:real^3->bool) interior_of
                        (s:real^3->bool))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3)) /\
                   (!(y:real^N).
                        ?(x:real^3).
                            (f:real^3->real^N) (x:real^3) = (y:real^N))
                   ==> (open:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (open:(real^3->bool)->bool) (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (closed:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (closed:(real^3->bool)->bool) (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (closure:(real^N->bool)->real^N->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((closure:(real^3->bool)->real^3->bool)
                       (s:real^3->bool))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3)) /\
                   (!(y:real^N).
                        ?(x:real^3).
                            (f:real^3->real^N) (x:real^3) = (y:real^N))
                   ==> (interior:(real^N->bool)->real^N->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((interior:(real^3->bool)->real^3->bool)
                       (s:real^3->bool))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3)) /\
                   (!(y:real^N).
                        ?(x:real^3).
                            (f:real^3->real^N) (x:real^3) = (y:real^N))
                   ==> (frontier:(real^N->bool)->real^N->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((frontier:(real^3->bool)->real^3->bool)
                       (s:real^3->bool))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (complete:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (complete:(real^3->bool)->bool) (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((f:real^3->real^N) (x:real^3) limit_point_of
                        (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (s:real^3->bool)) =
                       ((x:real^3) limit_point_of (s:real^3->bool))) /\
              (!(s:real^3->bool) (t:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3).
                        (vector_norm:real^N->real)
                        ((f:real^3->real^N) (x:real^3)) =
                        (vector_norm:real^3->real) (x:real^3))
                   ==> (setdist:(real^N->bool)#(real^N->bool)->real)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (s:real^3->bool),
                        (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (t:real^3->bool)) =
                       (setdist:(real^3->bool)#(real^3->bool)->real)
                       ((s:real^3->bool),(t:real^3->bool))) /\
              (!(s:real^3->bool) (t:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3).
                        (vector_norm:real^N->real)
                        ((f:real^3->real^N) (x:real^3)) =
                        (vector_norm:real^3->real) (x:real^3))
                   ==> (hausdist:(real^N->bool)#(real^N->bool)->real)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (s:real^3->bool),
                        (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (t:real^3->bool)) =
                       (hausdist:(real^3->bool)#(real^3->bool)->real)
                       ((s:real^3->bool),(t:real^3->bool))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (locally:((real^N->bool)->bool)->(real^N->bool)->bool)
                       (compact:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (locally:((real^3->bool)->bool)->(real^3->bool)->bool)
                       (compact:(real^3->bool)->bool)
                       (s:real^3->bool)) /\
              (!(s:real^3->bool) (k:num).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3)) /\
                   (!(y:real^N).
                        ?(x:real^3).
                            (f:real^3->real^N) (x:real^3) = (y:real^N))
                   ==> (baire:num->(real^N->bool)->(real^N->real^1)->bool)
                       (k:num)
                       (:real^N)
                       ((indicator:(real^N->bool)->real^N->real^1)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool))) =
                       (baire:num->(real^3->bool)->(real^3->real^1)->bool)
                       (k:num)
                       (:real^3)
                       ((indicator:(real^3->bool)->real^3->real^1)
                       (s:real^3->bool))) /\
              (!(s:real^3->bool) (k:num).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3)) /\
                   (!(y:real^N).
                        ?(x:real^3).
                            (f:real^3->real^N) (x:real^3) = (y:real^N))
                   ==> ((COUNTABLE:((real^N->bool)->bool)->bool) UNION_OF
                        (baire:num->(real^N->bool)->(real^N->real^1)->bool)
                        (k:num)
                        (:real^N) o
                        (indicator:(real^N->bool)->real^N->real^1))
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       ((COUNTABLE:((real^3->bool)->bool)->bool) UNION_OF
                        (baire:num->(real^3->bool)->(real^3->real^1)->bool)
                        (k:num)
                        (:real^3) o
                        (indicator:(real^3->bool)->real^3->real^1))
                       (s:real^3->bool)) /\
              (!(s:real^3->bool) (k:num).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3)) /\
                   (!(y:real^N).
                        ?(x:real^3).
                            (f:real^3->real^N) (x:real^3) = (y:real^N))
                   ==> ((COUNTABLE:((real^N->bool)->bool)->bool) INTERSECTION_OF
                        (baire:num->(real^N->bool)->(real^N->real^1)->bool)
                        (k:num)
                        (:real^N) o
                        (indicator:(real^N->bool)->real^N->real^1))
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       ((COUNTABLE:((real^3->bool)->bool)->bool) INTERSECTION_OF
                        (baire:num->(real^3->bool)->(real^3->real^1)->bool)
                        (k:num)
                        (:real^3) o
                        (indicator:(real^3->bool)->real^3->real^1))
                       (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (affine:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (affine:(real^3->bool)->bool) (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (affine:(real^N->bool)->bool) hull
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (s:real^3->bool) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((affine:(real^3->bool)->bool) hull
                        (s:real^3->bool))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (convex:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (convex:(real^3->bool)->bool) (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (conic:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (conic:(real^3->bool)->bool) (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (conic:(real^N->bool)->bool) hull
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (s:real^3->bool) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((conic:(real^3->bool)->bool) hull
                        (s:real^3->bool))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (affine_dependent:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (affine_dependent:(real^3->bool)->bool)
                       (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (coplanar:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (coplanar:(real^3->bool)->bool) (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (aff_dim:(real^N->bool)->int)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (aff_dim:(real^3->bool)->int) (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (convex:(real^N->bool)->bool) hull
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (s:real^3->bool) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((convex:(real^3->bool)->bool) hull
                        (s:real^3->bool))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (convex_cone:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (convex_cone:(real^3->bool)->bool)
                       (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (convex_cone:(real^N->bool)->bool) hull
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       (s:real^3->bool) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((convex_cone:(real^3->bool)->bool) hull
                        (s:real^3->bool))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (starlike:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (starlike:(real^3->bool)->bool) (s:real^3->bool)) /\
              (!(x:real^3) (y:real^3) (z:real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (between:real^N->real^N#real^N->bool)
                       ((f:real^3->real^N) (x:real^3))
                       ((f:real^3->real^N) (y:real^3),
                        (f:real^3->real^N) (z:real^3)) =
                       (between:real^3->real^3#real^3->bool) (x:real^3)
                       ((y:real^3),(z:real^3))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (relative_interior:(real^N->bool)->real^N->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((relative_interior:(real^3->bool)->real^3->bool)
                       (s:real^3->bool))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (relative_frontier:(real^N->bool)->real^N->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((relative_frontier:(real^3->bool)->real^3->bool)
                       (s:real^3->bool))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (barycentre:(real^N->bool)->real^N)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (f:real^3->real^N)
                       ((barycentre:(real^3->bool)->real^3)
                       (s:real^3->bool))) /\
              (!(g:real^1->real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (path:(real^1->real^N)->bool)
                       ((f:real^3->real^N) o (g:real^1->real^3)) =
                       (path:(real^1->real^3)->bool) (g:real^1->real^3)) /\
              (!(g:real^1->real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (pathstart:(real^1->real^N)->real^N)
                       ((f:real^3->real^N) o (g:real^1->real^3)) =
                       (f:real^3->real^N)
                       ((pathstart:(real^1->real^3)->real^3)
                       (g:real^1->real^3))) /\
              (!(g:real^1->real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (pathfinish:(real^1->real^N)->real^N)
                       ((f:real^3->real^N) o (g:real^1->real^3)) =
                       (f:real^3->real^N)
                       ((pathfinish:(real^1->real^3)->real^3)
                       (g:real^1->real^3))) /\
              (!(g:real^1->real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (path_image:(real^1->real^N)->real^N->bool)
                       ((f:real^3->real^N) o (g:real^1->real^3)) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((path_image:(real^1->real^3)->real^3->bool)
                       (g:real^1->real^3))) /\
              (!(g:real^1->real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (reversepath:(real^1->real^N)->real^1->real^N)
                       ((f:real^3->real^N) o (g:real^1->real^3)) =
                       (f:real^3->real^N) o
                       (reversepath:(real^1->real^3)->real^1->real^3)
                       (g:real^1->real^3)) /\
              (!(g1:real^1->real^3) (g2:real^1->real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (f:real^3->real^N) o (g1:real^1->real^3) ++
                       (f:real^3->real^N) o (g2:real^1->real^3) =
                       (f:real^3->real^N) o
                       ((g1:real^1->real^3) ++ (g2:real^1->real^3))) /\
              (!(g:real^1->real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (simple_path:(real^1->real^N)->bool)
                       ((f:real^3->real^N) o (g:real^1->real^3)) =
                       (simple_path:(real^1->real^3)->bool)
                       (g:real^1->real^3)) /\
              (!(g:real^1->real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (arc:(real^1->real^N)->bool)
                       ((f:real^3->real^N) o (g:real^1->real^3)) =
                       (arc:(real^1->real^3)->bool) (g:real^1->real^3)) /\
              (!(t:real^1) (g:real^1->real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (shiftpath:real^1->(real^1->real^N)->real^1->real^N)
                       (t:real^1)
                       ((f:real^3->real^N) o (g:real^1->real^3)) =
                       (f:real^3->real^N) o
                       (shiftpath:real^1->(real^1->real^3)->real^1->real^3)
                       (t:real^1)
                       (g:real^1->real^3)) /\
              (!(g:real^1->real^3) (u:real^1) (v:real^1).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N)
                   ==> (subpath:real^1->real^1->(real^1->real^N)->real^1->real^N)
                       (u:real^1)
                       (v:real^1)
                       ((f:real^3->real^N) o (g:real^1->real^3)) =
                       (f:real^3->real^N) o
                       (subpath:real^1->real^1->(real^1->real^3)->real^1->real^3)
                       (u:real^1)
                       (v:real^1)
                       (g:real^1->real^3)) /\
              ((linear:(real^3->real^N)->bool) (f:real^3->real^N)
               ==> (!(b:real^3) (c:real^3).
                        (linepath:real^N#real^N->real^1->real^N)
                        ((f:real^3->real^N) (b:real^3),
                         (f:real^3->real^N) (c:real^3)) =
                        (f:real^3->real^N) o
                        (linepath:real^3#real^3->real^1->real^3)
                        ((b:real^3),(c:real^3)))) /\
              (!(s:real^3->bool) (x:real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3)) /\
                   (!(y:real^N).
                        ?(x:real^3).
                            (f:real^3->real^N) (x:real^3) = (y:real^N))
                   ==> (path_component:(real^N->bool)->real^N->real^N->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool))
                       ((f:real^3->real^N) (x:real^3)) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((path_component:(real^3->bool)->real^3->real^3->bool)
                        (s:real^3->bool)
                       (x:real^3))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (path_connected:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (path_connected:(real^3->bool)->bool)
                       (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (locally:((real^N->bool)->bool)->(real^N->bool)->bool)
                       (path_connected:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (locally:((real^3->bool)->bool)->(real^3->bool)->bool)
                       (path_connected:(real^3->bool)->bool)
                       (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (locally:((real^N->bool)->bool)->(real^N->bool)->bool)
                       (connected:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (locally:((real^3->bool)->bool)->(real^3->bool)->bool)
                       (connected:(real^3->bool)->bool)
                       (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3)) /\
                   (!(y:real^N).
                        ?(x:real^3).
                            (f:real^3->real^N) (x:real^3) = (y:real^N))
                   ==> (inside:(real^N->bool)->real^N->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((inside:(real^3->bool)->real^3->bool)
                       (s:real^3->bool))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3)) /\
                   (!(y:real^N).
                        ?(x:real^3).
                            (f:real^3->real^N) (x:real^3) = (y:real^N))
                   ==> (outside:(real^N->bool)->real^N->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                       (f:real^3->real^N)
                       ((outside:(real^3->bool)->real^3->bool)
                       (s:real^3->bool))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (simply_connected:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (simply_connected:(real^3->bool)->bool)
                       (s:real^3->bool)) /\
              (!(s:real^3->bool) (t:real^?1174988->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (s:real^3->bool) homotopy_equivalent
                        (t:real^?1174988->bool)) =
                       ((s:real^3->bool) homotopy_equivalent
                        (t:real^?1174988->bool))) /\
              (!(s:real^?1175039->bool) (t:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((s:real^?1175039->bool) homotopy_equivalent
                        (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (t:real^3->bool)) =
                       ((s:real^?1175039->bool) homotopy_equivalent
                        (t:real^3->bool))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (contractible:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (contractible:(real^3->bool)->bool)
                       (s:real^3->bool)) /\
              ((linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
               (!(x:real^3) (y:real^3).
                    (f:real^3->real^N) (x:real^3) =
                    (f:real^3->real^N) (y:real^3)
                    ==> (x:real^3) = (y:real^3))
               ==> (dimension:(real^N->bool)->int)
                   ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                    (f:real^3->real^N)
                   (s:real^3->bool)) =
                   (dimension:(real^3->bool)->int) (s:real^3->bool)) /\
              (!(c:real^3->bool) (s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (c:real^3->bool) face_of
                        (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (s:real^3->bool)) =
                       ((c:real^3->bool) face_of (s:real^3->bool))) /\
              ((linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
               (!(x:real^3) (y:real^3).
                    (f:real^3->real^N) (x:real^3) =
                    (f:real^3->real^N) (y:real^3)
                    ==> (x:real^3) = (y:real^3))
               ==> ((f:real^3->real^N) (x:real^3) extreme_point_of
                    (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                    (f:real^3->real^N)
                    (s:real^3->bool)) =
                   ((x:real^3) extreme_point_of (s:real^3->bool))) /\
              (!(c:real^3->bool) (s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (c:real^3->bool) facet_of
                        (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (s:real^3->bool)) =
                       ((c:real^3->bool) facet_of (s:real^3->bool))) /\
              (!(c:real^3->bool) (s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (c:real^3->bool) edge_of
                        (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (s:real^3->bool)) =
                       ((c:real^3->bool) edge_of (s:real^3->bool))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3)) /\
                   (!(y:real^N).
                        ?(x:real^3).
                            (f:real^3->real^N) (x:real^3) = (y:real^N))
                   ==> (polyhedron:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (polyhedron:(real^3->bool)->bool)
                       (s:real^3->bool)) /\
              (!(s:real^3->bool) (n:int).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> ((n:int) simplex
                        (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (s:real^3->bool)) =
                       ((n:int) simplex (s:real^3->bool))) /\
              (!(tr:(real^3->bool)->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3)) /\
                   (!(y:real^N).
                        ?(x:real^3).
                            (f:real^3->real^N) (x:real^3) = (y:real^N))
                   ==> (simplicial_complex:((real^N->bool)->bool)->bool)
                       ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                        ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N))
                       (tr:(real^3->bool)->bool)) =
                       (simplicial_complex:((real^3->bool)->bool)->bool)
                       (tr:(real^3->bool)->bool)) /\
              (!(tr:(real^3->bool)->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3)) /\
                   (!(y:real^N).
                        ?(x:real^3).
                            (f:real^3->real^N) (x:real^3) = (y:real^N))
                   ==> (triangulation:((real^N->bool)->bool)->bool)
                       ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                        ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N))
                       (tr:(real^3->bool)->bool)) =
                       (triangulation:((real^3->bool)->bool)->bool)
                       (tr:(real^3->bool)->bool)) /\
              (!(s:real^3->bool) (t:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3)) /\
                   (!(y:real^N).
                        ?(x:real^3).
                            (f:real^3->real^N) (x:real^3) = (y:real^N))
                   ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (t:real^3->bool) retract_of
                        (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                        (s:real^3->bool)) =
                       ((t:real^3->bool) retract_of (s:real^3->bool))) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (AR:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (AR:(real^3->bool)->bool) (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (ANR:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (ANR:(real^3->bool)->bool) (s:real^3->bool)) /\
              (!(s:real^3->bool).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (ENR:(real^N->bool)->bool)
                       ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                        (f:real^3->real^N)
                       (s:real^3->bool)) =
                       (ENR:(real^3->bool)->bool) (s:real^3->bool)) /\
              (!(g:real^1->real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3) (y:real^3).
                        (f:real^3->real^N) (x:real^3) =
                        (f:real^3->real^N) (y:real^3)
                        ==> (x:real^3) = (y:real^3))
                   ==> (rectifiable_path:(real^1->real^N)->bool)
                       ((f:real^3->real^N) o (g:real^1->real^3)) =
                       (rectifiable_path:(real^1->real^3)->bool)
                       (g:real^1->real^3)) /\
              (!(g:real^1->real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3).
                        (vector_norm:real^N->real)
                        ((f:real^3->real^N) (x:real^3)) =
                        (vector_norm:real^3->real) (x:real^3))
                   ==> (path_length:(real^1->real^N)->real)
                       ((f:real^3->real^N) o (g:real^1->real^3)) =
                       (path_length:(real^1->real^3)->real)
                       (g:real^1->real^3)) /\
              (!(x:real^3) (y:real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3).
                        (vector_norm:real^N->real)
                        ((f:real^3->real^N) (x:real^3)) =
                        (vector_norm:real^3->real) (x:real^3))
                   ==> (vector_angle:real^N->real^N->real)
                       ((f:real^3->real^N) (x:real^3))
                       ((f:real^3->real^N) (y:real^3)) =
                       (vector_angle:real^3->real^3->real) (x:real^3)
                       (y:real^3)) /\
              (!(a:real^3) (b:real^3) (c:real^3).
                   (linear:(real^3->real^N)->bool) (f:real^3->real^N) /\
                   (!(x:real^3).
                        (vector_norm:real^N->real)
                        ((f:real^3->real^N) (x:real^3)) =
                        (vector_norm:real^3->real) (x:real^3))
                   ==> (angle:real^N#real^N#real^N->real)
                       ((f:real^3->real^N) (a:real^3),
                        (f:real^3->real^N) (b:real^3),
                        (f:real^3->real^N) (c:real^3)) =
                       (angle:real^3#real^3#real^3->real)
                       ((a:real^3),(b:real^3),(c:real^3)))
              ==> (real_le:real->real->bool)
                  ((angle:real^N#real^N#real^N->real)
                  ((f:real^3->real^N) (x:real^3),
                   (f:real^3->real^N) ((vec:num->real^3) 0),
                   (f:real^3->real^N) (x'':real^3)))
                  ((real_add:real->real->real)
                   ((angle:real^N#real^N#real^N->real)
                   ((f:real^3->real^N) (x:real^3),
                    (f:real^3->real^N) ((vec:num->real^3) 0),
                    (f:real^3->real^N) (x':real^3)))
                  ((angle:real^N#real^N#real^N->real)
                  ((f:real^3->real^N) (x':real^3),
                   (f:real^3->real^N) ((vec:num->real^3) 0),
                   (f:real^3->real^N) (x'':real^3)))) [20]
          proof
            let s be real^3->bool;
            real_le (angle (x,vec 0,x''))
            (real_add (angle (x,vec 0,x')) (angle (x',vec 0,x''))) [21]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (exec_tactic "let lemma2 =\n  Miz3_import_facts.get\n    \"@binding:Multivariate/geom.ml:1190:15:__miz3_local_54608:0\" in\nREWRITE_TAC [lemma2]"),3,14,13,12,19,18,17;
            (!(p:bool) (x:real^3) (y:real^3).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (if (p:bool)
                      then (f:real^3->real^N) (x:real^3)
                      else (f:real^3->real^N) (y:real^3)) =
                     (f:real^3->real^N)
                     (if (p:bool) then (x:real^3) else (y:real^3))) /\
            (!(p:bool) (s:real^3->bool) (t:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (if (p:bool)
                      then (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                           (f:real^3->real^N)
                           (s:real^3->bool)
                      else (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                           (f:real^3->real^N)
                           (t:real^3->bool)) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     (if (p:bool)
                      then (s:real^3->bool)
                      else (t:real^3->bool))) /\
            (!(x:real^3) (s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (f:real^3->real^N) (x:real^3) INSERT
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     (s:real^3->bool) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((x:real^3) INSERT (s:real^3->bool))) /\
            (!(s:real^3->bool) (x:real^3).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     (s:real^3->bool) DELETE
                     (f:real^3->real^N) (x:real^3) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((s:real^3->bool) DELETE (x:real^3))) /\
            (!(s:real^3->bool) (t:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     (s:real^3->bool) INTER
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     (t:real^3->bool) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((s:real^3->bool) INTER (t:real^3->bool))) /\
            (!(s:real^3->bool) (t:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     (s:real^3->bool) UNION
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     (t:real^3->bool) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((s:real^3->bool) UNION (t:real^3->bool))) /\
            (!(u:(real^3->bool)->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (UNIONS:((real^N->bool)->bool)->real^N->bool)
                     ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                      ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N))
                     (u:(real^3->bool)->bool)) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((UNIONS:((real^3->bool)->bool)->real^3->bool)
                     (u:(real^3->bool)->bool))) /\
            (!(s:real^3->bool) (t:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     (s:real^3->bool) DIFF
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     (t:real^3->bool) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((s:real^3->bool) DIFF (t:real^3->bool))) /\
            (!(s:real^3->bool) (x:real^3).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     (s:real^3->bool)
                     ((f:real^3->real^N) (x:real^3)) =
                     (s:real^3->bool) (x:real^3)) /\
            (!(x:real^3) (s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((f:real^3->real^N) (x:real^3) IN
                      (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (s:real^3->bool)) =
                     ((x:real^3) IN (s:real^3->bool))) /\
            (!(xs:num->real^3) (n:num).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((f:real^3->real^N) o (xs:num->real^3)) (n:num) =
                     (f:real^3->real^N) ((xs:num->real^3) (n:num))) /\
            (!(pt:real^1->real^3) (tt:real^1).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((f:real^3->real^N) o (pt:real^1->real^3))
                     (tt:real^1) =
                     (f:real^3->real^N)
                     ((pt:real^1->real^3) (tt:real^1))) /\
            (!(g:?691892->real^3) (k:?691892->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (IMAGE:(?691892->real^N)->(?691892->bool)->real^N->bool)
                     ((f:real^3->real^N) o (g:?691892->real^3))
                     (k:?691892->bool) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((IMAGE:(?691892->real^3)->(?691892->bool)->real^3->bool)
                      (g:?691892->real^3)
                     (k:?691892->bool))) /\
            (!(s:real^3->bool) (t:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (DISJOINT:(real^N->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool))
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (t:real^3->bool)) =
                     (DISJOINT:(real^3->bool)->(real^3->bool)->bool)
                     (s:real^3->bool)
                     (t:real^3->bool)) /\
            (!(s:real^3->bool) (t:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (s:real^3->bool) SUBSET
                      (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (t:real^3->bool)) =
                     ((s:real^3->bool) SUBSET (t:real^3->bool))) /\
            (!(s:real^3->bool) (t:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (s:real^3->bool) PSUBSET
                      (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (t:real^3->bool)) =
                     ((s:real^3->bool) PSUBSET (t:real^3->bool))) /\
            (!(s:real^3->bool) (t:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (s:real^3->bool) =
                      (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (t:real^3->bool)) =
                     (s:real^3->bool) =
                     (t:real^3->bool)) /\
            (!(s:real^3->bool) (n:num).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (s:real^3->bool) HAS_SIZE
                      (n:num)) =
                     ((s:real^3->bool) HAS_SIZE (n:num))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (FINITE:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (FINITE:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (INFINITE:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (INFINITE:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (COUNTABLE:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (COUNTABLE:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(p:bool) (x:real^3->bool) (y:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (if (p:bool)
                      then (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                           (f:real^3->real^N)
                           (x:real^3->bool)
                      else (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                           (f:real^3->real^N)
                           (y:real^3->bool)) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     (if (p:bool)
                      then (x:real^3->bool)
                      else (y:real^3->bool))) /\
            (!(p:bool) (s:(real^3->bool)->bool) (t:(real^3->bool)->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (if (p:bool)
                      then (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                           ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                           (f:real^3->real^N))
                           (s:(real^3->bool)->bool)
                      else (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                           ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                           (f:real^3->real^N))
                           (t:(real^3->bool)->bool)) =
                     (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N))
                     (if (p:bool)
                      then (s:(real^3->bool)->bool)
                      else (t:(real^3->bool)->bool))) /\
            (!(x:real^3->bool) (s:(real^3->bool)->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     (x:real^3->bool) INSERT
                     (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N))
                     (s:(real^3->bool)->bool) =
                     (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N))
                     ((x:real^3->bool) INSERT (s:(real^3->bool)->bool))) /\
            (!(s:(real^3->bool)->bool) (x:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N))
                     (s:(real^3->bool)->bool) DELETE
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     (x:real^3->bool) =
                     (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N))
                     ((s:(real^3->bool)->bool) DELETE (x:real^3->bool))) /\
            (!(s:(real^3->bool)->bool) (t:(real^3->bool)->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N))
                     (s:(real^3->bool)->bool) INTER
                     (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N))
                     (t:(real^3->bool)->bool) =
                     (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N))
                     ((s:(real^3->bool)->bool) INTER
                      (t:(real^3->bool)->bool))) /\
            (!(s:(real^3->bool)->bool) (t:(real^3->bool)->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N))
                     (s:(real^3->bool)->bool) UNION
                     (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N))
                     (t:(real^3->bool)->bool) =
                     (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N))
                     ((s:(real^3->bool)->bool) UNION
                      (t:(real^3->bool)->bool))) /\
            (!(u:((real^3->bool)->bool)->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (UNIONS:(((real^N->bool)->bool)->bool)->(real^N->bool)->bool)
                     ((IMAGE:(((real^3->bool)->bool)->(real^N->bool)->bool)->(((real^3->bool)->bool)->bool)->((real^N->bool)->bool)->bool)
                      ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                      ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)))
                     (u:((real^3->bool)->bool)->bool)) =
                     (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N))
                     ((UNIONS:(((real^3->bool)->bool)->bool)->(real^3->bool)->bool)
                     (u:((real^3->bool)->bool)->bool))) /\
            (!(s:(real^3->bool)->bool) (t:(real^3->bool)->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N))
                     (s:(real^3->bool)->bool) DIFF
                     (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N))
                     (t:(real^3->bool)->bool) =
                     (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N))
                     ((s:(real^3->bool)->bool) DIFF
                      (t:(real^3->bool)->bool))) /\
            (!(s:(real^3->bool)->bool) (x:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N))
                     (s:(real^3->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (x:real^3->bool)) =
                     (s:(real^3->bool)->bool) (x:real^3->bool)) /\
            (!(x:real^3->bool) (s:(real^3->bool)->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (x:real^3->bool) IN
                      (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                      ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N))
                      (s:(real^3->bool)->bool)) =
                     ((x:real^3->bool) IN (s:(real^3->bool)->bool))) /\
            (!(xs:num->real^3->bool) (n:num).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N) o
                      (xs:num->real^3->bool))
                     (n:num) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((xs:num->real^3->bool) (n:num))) /\
            (!(pt:real^1->real^3->bool) (tt:real^1).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N) o
                      (pt:real^1->real^3->bool))
                     (tt:real^1) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((pt:real^1->real^3->bool) (tt:real^1))) /\
            (!(g:?691892->real^3->bool) (k:?691892->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (IMAGE:(?691892->real^N->bool)->(?691892->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N) o
                      (g:?691892->real^3->bool))
                     (k:?691892->bool) =
                     (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N))
                     ((IMAGE:(?691892->real^3->bool)->(?691892->bool)->(real^3->bool)->bool)
                      (g:?691892->real^3->bool)
                     (k:?691892->bool))) /\
            (!(s:(real^3->bool)->bool) (t:(real^3->bool)->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (DISJOINT:((real^N->bool)->bool)->((real^N->bool)->bool)->bool)
                     ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                      ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N))
                     (s:(real^3->bool)->bool))
                     ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                      ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N))
                     (t:(real^3->bool)->bool)) =
                     (DISJOINT:((real^3->bool)->bool)->((real^3->bool)->bool)->bool)
                     (s:(real^3->bool)->bool)
                     (t:(real^3->bool)->bool)) /\
            (!(s:(real^3->bool)->bool) (t:(real^3->bool)->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                      ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N))
                      (s:(real^3->bool)->bool) SUBSET
                      (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                      ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N))
                      (t:(real^3->bool)->bool)) =
                     ((s:(real^3->bool)->bool) SUBSET
                      (t:(real^3->bool)->bool))) /\
            (!(s:(real^3->bool)->bool) (t:(real^3->bool)->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                      ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N))
                      (s:(real^3->bool)->bool) PSUBSET
                      (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                      ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N))
                      (t:(real^3->bool)->bool)) =
                     ((s:(real^3->bool)->bool) PSUBSET
                      (t:(real^3->bool)->bool))) /\
            (!(s:(real^3->bool)->bool) (t:(real^3->bool)->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                      ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N))
                      (s:(real^3->bool)->bool) =
                      (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                      ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N))
                      (t:(real^3->bool)->bool)) =
                     (s:(real^3->bool)->bool) =
                     (t:(real^3->bool)->bool)) /\
            (!(s:(real^3->bool)->bool) (n:num).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                      ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N))
                      (s:(real^3->bool)->bool) HAS_SIZE
                      (n:num)) =
                     ((s:(real^3->bool)->bool) HAS_SIZE (n:num))) /\
            (!(s:(real^3->bool)->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (FINITE:((real^N->bool)->bool)->bool)
                     ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                      ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N))
                     (s:(real^3->bool)->bool)) =
                     (FINITE:((real^3->bool)->bool)->bool)
                     (s:(real^3->bool)->bool)) /\
            (!(s:(real^3->bool)->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (INFINITE:((real^N->bool)->bool)->bool)
                     ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                      ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N))
                     (s:(real^3->bool)->bool)) =
                     (INFINITE:((real^3->bool)->bool)->bool)
                     (s:(real^3->bool)->bool)) /\
            (!(s:(real^3->bool)->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (COUNTABLE:((real^N->bool)->bool)->bool)
                     ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                      ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N))
                     (s:(real^3->bool)->bool)) =
                     (COUNTABLE:((real^3->bool)->bool)->bool)
                     (s:(real^3->bool)->bool)) /\
            (!(s:(real^3->bool)->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3)) /\
                 (!(y:real^N).
                      ?(x:real^3).
                          (f:real^3->real^N) (x:real^3) = (y:real^N))
                 ==> (INTERS:((real^N->bool)->bool)->real^N->bool)
                     ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                      ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N))
                     (s:(real^3->bool)->bool)) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((INTERS:((real^3->bool)->bool)->real^3->bool)
                     (s:(real^3->bool)->bool))) /\
            (!(x:real^3) (y:real^3).
                 (vector_add:real^N->real^N->real^N)
                 ((f:real^3->real^N) (x:real^3))
                 ((f:real^3->real^N) (y:real^3)) =
                 (f:real^3->real^N)
                 ((vector_add:real^3->real^3->real^3) (x:real^3)
                 (y:real^3))) /\
            (!(c:real) (x:real^3).
                 (c:real) % (f:real^3->real^N) (x:real^3) =
                 (f:real^3->real^N) ((c:real) % (x:real^3))) /\
            (!(x:real^3) (y:real^3).
                 (vector_sub:real^N->real^N->real^N)
                 ((f:real^3->real^N) (x:real^3))
                 ((f:real^3->real^N) (y:real^3)) =
                 (f:real^3->real^N)
                 ((vector_sub:real^3->real^3->real^3) (x:real^3)
                 (y:real^3))) /\
            (!(x:real^3).
                 (vector_neg:real^N->real^N)
                 ((f:real^3->real^N) (x:real^3)) =
                 (f:real^3->real^N)
                 ((vector_neg:real^3->real^3) (x:real^3))) /\
            (!(a:real^3) (b:real^3).
                 (midpoint:real^N#real^N->real^N)
                 ((f:real^3->real^N) (a:real^3),
                  (f:real^3->real^N) (b:real^3)) =
                 (f:real^3->real^N)
                 ((midpoint:real^3#real^3->real^3)
                 ((a:real^3),(b:real^3)))) /\
            (!(x:real^3) (y:real^3).
                 (f:real^3->real^N) (x:real^3) dot
                 (f:real^3->real^N) (y:real^3) =
                 (x:real^3) dot (y:real^3)) /\
            (!(x:real^3) (y:real^3).
                 (distance:real^N#real^N->real)
                 ((f:real^3->real^N) (x:real^3),
                  (f:real^3->real^N) (y:real^3)) =
                 (distance:real^3#real^3->real) ((x:real^3),(y:real^3))) /\
            (!(x:real^3) (y:real^3).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)) =
                     (x:real^3) =
                     (y:real^3)) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (subspace:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (subspace:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(x:real^3) (y:real^3).
                 (orthogonal:real^N->real^N->bool)
                 ((f:real^3->real^N) (x:real^3))
                 ((f:real^3->real^N) (y:real^3)) =
                 (orthogonal:real^3->real^3->bool) (x:real^3)
                 (y:real^3)) /\
            (!(s:real^3->bool).
                 (span:(real^N->bool)->real^N->bool)
                 ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                  (f:real^3->real^N)
                 (s:real^3->bool)) =
                 (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                 (f:real^3->real^N)
                 ((span:(real^3->bool)->real^3->bool) (s:real^3->bool))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (dependent:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (dependent:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (independent:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (independent:(real^3->bool)->bool)
                     (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (dim:(real^N->bool)->num)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (dim:(real^3->bool)->num) (s:real^3->bool)) /\
            (!(x:real^3) (l:(real^3)list).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (MEM:real^N->(real^N)list->bool)
                     ((f:real^3->real^N) (x:real^3))
                     ((MAP:(real^3->real^N)->(real^3)list->(real^N)list)
                      (f:real^3->real^N)
                     (l:(real^3)list)) =
                     (MEM:real^3->(real^3)list->bool) (x:real^3)
                     (l:(real^3)list)) /\
            (!(l:(real^3)list).
                 (LENGTH:(real^N)list->num)
                 ((MAP:(real^3->real^N)->(real^3)list->(real^N)list)
                  (f:real^3->real^N)
                 (l:(real^3)list)) =
                 (LENGTH:(real^3)list->num) (l:(real^3)list)) /\
            (!(h:real^3) (t:(real^3)list).
                 (CONS:real^N->(real^N)list->(real^N)list)
                 ((f:real^3->real^N) (h:real^3))
                 ((MAP:(real^3->real^N)->(real^3)list->(real^N)list)
                  (f:real^3->real^N)
                 (t:(real^3)list)) =
                 (MAP:(real^3->real^N)->(real^3)list->(real^N)list)
                 (f:real^3->real^N)
                 ((CONS:real^3->(real^3)list->(real^3)list) (h:real^3)
                 (t:(real^3)list))) /\
            (!(l1:(real^3)list) (l2:(real^3)list).
                 (APPEND:(real^N)list->(real^N)list->(real^N)list)
                 ((MAP:(real^3->real^N)->(real^3)list->(real^N)list)
                  (f:real^3->real^N)
                 (l1:(real^3)list))
                 ((MAP:(real^3->real^N)->(real^3)list->(real^N)list)
                  (f:real^3->real^N)
                 (l2:(real^3)list)) =
                 (MAP:(real^3->real^N)->(real^3)list->(real^N)list)
                 (f:real^3->real^N)
                 ((APPEND:(real^3)list->(real^3)list->(real^3)list)
                  (l1:(real^3)list)
                 (l2:(real^3)list))) /\
            (!(l:(real^3)list).
                 (REVERSE:(real^N)list->(real^N)list)
                 ((MAP:(real^3->real^N)->(real^3)list->(real^N)list)
                  (f:real^3->real^N)
                 (l:(real^3)list)) =
                 (MAP:(real^3->real^N)->(real^3)list->(real^N)list)
                 (f:real^3->real^N)
                 ((REVERSE:(real^3)list->(real^3)list)
                 (l:(real^3)list))) /\
            (!(v:real^3) (x:real^3).
                 (reflect_along:real^N->real^N->real^N)
                 ((f:real^3->real^N) (v:real^3))
                 ((f:real^3->real^N) (x:real^3)) =
                 (f:real^3->real^N)
                 ((reflect_along:real^3->real^3->real^3) (v:real^3)
                 (x:real^3))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (collinear:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (collinear:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(x:real^3) (r:real).
                 (!(y:real^N).
                      ?(x:real^3).
                          (f:real^3->real^N) (x:real^3) = (y:real^N))
                 ==> (ball:real^N#real->real^N->bool)
                     ((f:real^3->real^N) (x:real^3),(r:real)) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((ball:real^3#real->real^3->bool)
                     ((x:real^3),(r:real)))) /\
            (!(x:real^3) (r:real).
                 (!(y:real^N).
                      ?(x:real^3).
                          (f:real^3->real^N) (x:real^3) = (y:real^N))
                 ==> (cball:real^N#real->real^N->bool)
                     ((f:real^3->real^N) (x:real^3),(r:real)) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((cball:real^3#real->real^3->bool)
                     ((x:real^3),(r:real)))) /\
            (!(x:real^3) (r:real).
                 (!(y:real^N).
                      ?(x:real^3).
                          (f:real^3->real^N) (x:real^3) = (y:real^N))
                 ==> (sphere:real^N#real->real^N->bool)
                     ((f:real^3->real^N) (x:real^3),(r:real)) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((sphere:real^3#real->real^3->bool)
                     ((x:real^3),(r:real)))) /\
            (!(s:real^3->bool) (t:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (open_in:(real^N)topology->(real^N->bool)->bool)
                     ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                      (euclidean:(real^N)topology)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (t:real^3->bool)))
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (open_in:(real^3)topology->(real^3->bool)->bool)
                     ((subtopology:(real^3)topology->(real^3->bool)->(real^3)topology)
                      (euclidean:(real^3)topology)
                     (t:real^3->bool))
                     (s:real^3->bool)) /\
            (!(s:real^3->bool) (t:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (closed_in:(real^N)topology->(real^N->bool)->bool)
                     ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                      (euclidean:(real^N)topology)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (t:real^3->bool)))
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (closed_in:(real^3)topology->(real^3->bool)->bool)
                     ((subtopology:(real^3)topology->(real^3->bool)->(real^3)topology)
                      (euclidean:(real^3)topology)
                     (t:real^3->bool))
                     (s:real^3->bool)) /\
            (!(a:real^3) (b:real^3).
                 (closed_segment:(real^N#real^N)list->real^N->bool)
                 [(f:real^3->real^N) (a:real^3),
                  (f:real^3->real^N) (b:real^3)] =
                 (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                 (f:real^3->real^N)
                 ((closed_segment:(real^3#real^3)list->real^3->bool)
                 [(a:real^3),(b:real^3)])) /\
            (!(a:real^3) (b:real^3).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (open_segment:real^N#real^N->real^N->bool)
                     ((f:real^3->real^N) (a:real^3),
                      (f:real^3->real^N) (b:real^3)) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((open_segment:real^3#real^3->real^3->bool)
                     ((a:real^3),(b:real^3)))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (bounded:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (bounded:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (compact:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (compact:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (connected:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (connected:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(s:real^3->bool) (x:real^3).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3)) /\
                 (!(y:real^N).
                      ?(x:real^3).
                          (f:real^3->real^N) (x:real^3) = (y:real^N))
                 ==> (connected_component:(real^N->bool)->real^N->real^N->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool))
                     ((f:real^3->real^N) (x:real^3)) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((connected_component:(real^3->bool)->real^3->real^3->bool)
                      (s:real^3->bool)
                     (x:real^3))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3)) /\
                 (!(y:real^N).
                      ?(x:real^3).
                          (f:real^3->real^N) (x:real^3) = (y:real^N))
                 ==> (components:(real^N->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N))
                     ((components:(real^3->bool)->(real^3->bool)->bool)
                     (s:real^3->bool))) /\
            (!(s:real^3->bool).
                 (diameter:(real^N->bool)->real)
                 ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                  (f:real^3->real^N)
                 (s:real^3->bool)) =
                 (diameter:(real^3->bool)->real) (s:real^3->bool)) /\
            (!(s:real^3->bool) (t:A->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (s:real^3->bool) =_c
                      (t:A->bool)) =
                     ((s:real^3->bool) =_c (t:A->bool))) /\
            (!(s:A->bool) (t:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((s:A->bool) =_c
                      (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (t:real^3->bool)) =
                     ((s:A->bool) =_c (t:real^3->bool))) /\
            (!(s:real^3->bool) (t:A->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (s:real^3->bool) <_c
                      (t:A->bool)) =
                     ((s:real^3->bool) <_c (t:A->bool))) /\
            (!(s:A->bool) (t:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((s:A->bool) <_c
                      (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (t:real^3->bool)) =
                     ((s:A->bool) <_c (t:real^3->bool))) /\
            (!(s:real^3->bool) (t:A->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (s:real^3->bool) <=_c
                      (t:A->bool)) =
                     ((s:real^3->bool) <=_c (t:A->bool))) /\
            (!(s:A->bool) (t:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((s:A->bool) <=_c
                      (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (t:real^3->bool)) =
                     ((s:A->bool) <=_c (t:real^3->bool))) /\
            (!(s:real^3->bool) (t:A->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (s:real^3->bool) >_c
                      (t:A->bool)) =
                     ((s:real^3->bool) >_c (t:A->bool))) /\
            (!(s:A->bool) (t:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((s:A->bool) >_c
                      (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (t:real^3->bool)) =
                     ((s:A->bool) >_c (t:real^3->bool))) /\
            (!(s:real^3->bool) (t:A->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (s:real^3->bool) >=_c
                      (t:A->bool)) =
                     ((s:real^3->bool) >=_c (t:A->bool))) /\
            (!(s:A->bool) (t:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((s:A->bool) >=_c
                      (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (t:real^3->bool)) =
                     ((s:A->bool) >=_c (t:real^3->bool))) /\
            (!(s:real^3->bool) (t:real^?856909->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (s:real^3->bool) homeomorphic
                      (t:real^?856909->bool)) =
                     ((s:real^3->bool) homeomorphic
                      (t:real^?856909->bool))) /\
            (!(s:real^?856960->bool) (t:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((s:real^?856960->bool) homeomorphic
                      (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (t:real^3->bool)) =
                     ((s:real^?856960->bool) homeomorphic
                      (t:real^3->bool))) /\
            (!(u:real^3->bool) (s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                     (euclidean:(real^N)topology)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (u:real^3->bool)) derived_set_of
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     (s:real^3->bool) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((subtopology:(real^3)topology->(real^3->bool)->(real^3)topology)
                      (euclidean:(real^3)topology)
                      (u:real^3->bool) derived_set_of
                      (s:real^3->bool))) /\
            (!(u:real^3->bool) (s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                     (euclidean:(real^N)topology)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (u:real^3->bool)) closure_of
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     (s:real^3->bool) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((subtopology:(real^3)topology->(real^3->bool)->(real^3)topology)
                      (euclidean:(real^3)topology)
                      (u:real^3->bool) closure_of
                      (s:real^3->bool))) /\
            (!(u:real^3->bool) (s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                     (euclidean:(real^N)topology)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (u:real^3->bool)) frontier_of
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     (s:real^3->bool) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((subtopology:(real^3)topology->(real^3->bool)->(real^3)topology)
                      (euclidean:(real^3)topology)
                      (u:real^3->bool) frontier_of
                      (s:real^3->bool))) /\
            (!(u:real^3->bool) (s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                     (euclidean:(real^N)topology)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (u:real^3->bool)) interior_of
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     (s:real^3->bool) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((subtopology:(real^3)topology->(real^3->bool)->(real^3)topology)
                      (euclidean:(real^3)topology)
                      (u:real^3->bool) interior_of
                      (s:real^3->bool))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3)) /\
                 (!(y:real^N).
                      ?(x:real^3).
                          (f:real^3->real^N) (x:real^3) = (y:real^N))
                 ==> (open:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (open:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (closed:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (closed:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (closure:(real^N->bool)->real^N->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((closure:(real^3->bool)->real^3->bool)
                     (s:real^3->bool))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3)) /\
                 (!(y:real^N).
                      ?(x:real^3).
                          (f:real^3->real^N) (x:real^3) = (y:real^N))
                 ==> (interior:(real^N->bool)->real^N->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((interior:(real^3->bool)->real^3->bool)
                     (s:real^3->bool))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3)) /\
                 (!(y:real^N).
                      ?(x:real^3).
                          (f:real^3->real^N) (x:real^3) = (y:real^N))
                 ==> (frontier:(real^N->bool)->real^N->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((frontier:(real^3->bool)->real^3->bool)
                     (s:real^3->bool))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (complete:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (complete:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((f:real^3->real^N) (x:real^3) limit_point_of
                      (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (s:real^3->bool)) =
                     ((x:real^3) limit_point_of (s:real^3->bool))) /\
            (!(s:real^3->bool) (t:real^3->bool).
                 (setdist:(real^N->bool)#(real^N->bool)->real)
                 ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                  (f:real^3->real^N)
                  (s:real^3->bool),
                  (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                  (f:real^3->real^N)
                  (t:real^3->bool)) =
                 (setdist:(real^3->bool)#(real^3->bool)->real)
                 ((s:real^3->bool),(t:real^3->bool))) /\
            (!(s:real^3->bool) (t:real^3->bool).
                 (hausdist:(real^N->bool)#(real^N->bool)->real)
                 ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                  (f:real^3->real^N)
                  (s:real^3->bool),
                  (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                  (f:real^3->real^N)
                  (t:real^3->bool)) =
                 (hausdist:(real^3->bool)#(real^3->bool)->real)
                 ((s:real^3->bool),(t:real^3->bool))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (locally:((real^N->bool)->bool)->(real^N->bool)->bool)
                     (compact:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (locally:((real^3->bool)->bool)->(real^3->bool)->bool)
                     (compact:(real^3->bool)->bool)
                     (s:real^3->bool)) /\
            (!(s:real^3->bool) (k:num).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3)) /\
                 (!(y:real^N).
                      ?(x:real^3).
                          (f:real^3->real^N) (x:real^3) = (y:real^N))
                 ==> (baire:num->(real^N->bool)->(real^N->real^1)->bool)
                     (k:num)
                     (:real^N)
                     ((indicator:(real^N->bool)->real^N->real^1)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool))) =
                     (baire:num->(real^3->bool)->(real^3->real^1)->bool)
                     (k:num)
                     (:real^3)
                     ((indicator:(real^3->bool)->real^3->real^1)
                     (s:real^3->bool))) /\
            (!(s:real^3->bool) (k:num).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3)) /\
                 (!(y:real^N).
                      ?(x:real^3).
                          (f:real^3->real^N) (x:real^3) = (y:real^N))
                 ==> ((COUNTABLE:((real^N->bool)->bool)->bool) UNION_OF
                      (baire:num->(real^N->bool)->(real^N->real^1)->bool)
                      (k:num)
                      (:real^N) o
                      (indicator:(real^N->bool)->real^N->real^1))
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     ((COUNTABLE:((real^3->bool)->bool)->bool) UNION_OF
                      (baire:num->(real^3->bool)->(real^3->real^1)->bool)
                      (k:num)
                      (:real^3) o
                      (indicator:(real^3->bool)->real^3->real^1))
                     (s:real^3->bool)) /\
            (!(s:real^3->bool) (k:num).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3)) /\
                 (!(y:real^N).
                      ?(x:real^3).
                          (f:real^3->real^N) (x:real^3) = (y:real^N))
                 ==> ((COUNTABLE:((real^N->bool)->bool)->bool) INTERSECTION_OF
                      (baire:num->(real^N->bool)->(real^N->real^1)->bool)
                      (k:num)
                      (:real^N) o
                      (indicator:(real^N->bool)->real^N->real^1))
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     ((COUNTABLE:((real^3->bool)->bool)->bool) INTERSECTION_OF
                      (baire:num->(real^3->bool)->(real^3->real^1)->bool)
                      (k:num)
                      (:real^3) o
                      (indicator:(real^3->bool)->real^3->real^1))
                     (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (affine:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (affine:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (affine:(real^N->bool)->bool) hull
                 (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                 (f:real^3->real^N)
                 (s:real^3->bool) =
                 (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                 (f:real^3->real^N)
                 ((affine:(real^3->bool)->bool) hull (s:real^3->bool))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (convex:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (convex:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (conic:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (conic:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (conic:(real^N->bool)->bool) hull
                 (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                 (f:real^3->real^N)
                 (s:real^3->bool) =
                 (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                 (f:real^3->real^N)
                 ((conic:(real^3->bool)->bool) hull (s:real^3->bool))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (affine_dependent:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (affine_dependent:(real^3->bool)->bool)
                     (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (coplanar:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (coplanar:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (aff_dim:(real^N->bool)->int)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (aff_dim:(real^3->bool)->int) (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (convex:(real^N->bool)->bool) hull
                 (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                 (f:real^3->real^N)
                 (s:real^3->bool) =
                 (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                 (f:real^3->real^N)
                 ((convex:(real^3->bool)->bool) hull (s:real^3->bool))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (convex_cone:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (convex_cone:(real^3->bool)->bool)
                     (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (convex_cone:(real^N->bool)->bool) hull
                 (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                 (f:real^3->real^N)
                 (s:real^3->bool) =
                 (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                 (f:real^3->real^N)
                 ((convex_cone:(real^3->bool)->bool) hull
                  (s:real^3->bool))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (starlike:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (starlike:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(x:real^3) (y:real^3) (z:real^3).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (between:real^N->real^N#real^N->bool)
                     ((f:real^3->real^N) (x:real^3))
                     ((f:real^3->real^N) (y:real^3),
                      (f:real^3->real^N) (z:real^3)) =
                     (between:real^3->real^3#real^3->bool) (x:real^3)
                     ((y:real^3),(z:real^3))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (relative_interior:(real^N->bool)->real^N->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((relative_interior:(real^3->bool)->real^3->bool)
                     (s:real^3->bool))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (relative_frontier:(real^N->bool)->real^N->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((relative_frontier:(real^3->bool)->real^3->bool)
                     (s:real^3->bool))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (barycentre:(real^N->bool)->real^N)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (f:real^3->real^N)
                     ((barycentre:(real^3->bool)->real^3)
                     (s:real^3->bool))) /\
            (!(g:real^1->real^3).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (path:(real^1->real^N)->bool)
                     ((f:real^3->real^N) o (g:real^1->real^3)) =
                     (path:(real^1->real^3)->bool) (g:real^1->real^3)) /\
            (!(g:real^1->real^3).
                 (pathstart:(real^1->real^N)->real^N)
                 ((f:real^3->real^N) o (g:real^1->real^3)) =
                 (f:real^3->real^N)
                 ((pathstart:(real^1->real^3)->real^3)
                 (g:real^1->real^3))) /\
            (!(g:real^1->real^3).
                 (pathfinish:(real^1->real^N)->real^N)
                 ((f:real^3->real^N) o (g:real^1->real^3)) =
                 (f:real^3->real^N)
                 ((pathfinish:(real^1->real^3)->real^3)
                 (g:real^1->real^3))) /\
            (!(g:real^1->real^3).
                 (path_image:(real^1->real^N)->real^N->bool)
                 ((f:real^3->real^N) o (g:real^1->real^3)) =
                 (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                 (f:real^3->real^N)
                 ((path_image:(real^1->real^3)->real^3->bool)
                 (g:real^1->real^3))) /\
            (!(g:real^1->real^3).
                 (reversepath:(real^1->real^N)->real^1->real^N)
                 ((f:real^3->real^N) o (g:real^1->real^3)) =
                 (f:real^3->real^N) o
                 (reversepath:(real^1->real^3)->real^1->real^3)
                 (g:real^1->real^3)) /\
            (!(g1:real^1->real^3) (g2:real^1->real^3).
                 (f:real^3->real^N) o (g1:real^1->real^3) ++
                 (f:real^3->real^N) o (g2:real^1->real^3) =
                 (f:real^3->real^N) o
                 ((g1:real^1->real^3) ++ (g2:real^1->real^3))) /\
            (!(g:real^1->real^3).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (simple_path:(real^1->real^N)->bool)
                     ((f:real^3->real^N) o (g:real^1->real^3)) =
                     (simple_path:(real^1->real^3)->bool)
                     (g:real^1->real^3)) /\
            (!(g:real^1->real^3).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (arc:(real^1->real^N)->bool)
                     ((f:real^3->real^N) o (g:real^1->real^3)) =
                     (arc:(real^1->real^3)->bool) (g:real^1->real^3)) /\
            (!(t:real^1) (g:real^1->real^3).
                 (shiftpath:real^1->(real^1->real^N)->real^1->real^N)
                 (t:real^1)
                 ((f:real^3->real^N) o (g:real^1->real^3)) =
                 (f:real^3->real^N) o
                 (shiftpath:real^1->(real^1->real^3)->real^1->real^3)
                 (t:real^1)
                 (g:real^1->real^3)) /\
            (!(g:real^1->real^3) (u:real^1) (v:real^1).
                 (subpath:real^1->real^1->(real^1->real^N)->real^1->real^N)
                 (u:real^1)
                 (v:real^1)
                 ((f:real^3->real^N) o (g:real^1->real^3)) =
                 (f:real^3->real^N) o
                 (subpath:real^1->real^1->(real^1->real^3)->real^1->real^3)
                 (u:real^1)
                 (v:real^1)
                 (g:real^1->real^3)) /\
            (!(b:real^3) (c:real^3).
                 (linepath:real^N#real^N->real^1->real^N)
                 ((f:real^3->real^N) (b:real^3),
                  (f:real^3->real^N) (c:real^3)) =
                 (f:real^3->real^N) o
                 (linepath:real^3#real^3->real^1->real^3)
                 ((b:real^3),(c:real^3))) /\
            (!(s:real^3->bool) (x:real^3).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3)) /\
                 (!(y:real^N).
                      ?(x:real^3).
                          (f:real^3->real^N) (x:real^3) = (y:real^N))
                 ==> (path_component:(real^N->bool)->real^N->real^N->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool))
                     ((f:real^3->real^N) (x:real^3)) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((path_component:(real^3->bool)->real^3->real^3->bool)
                      (s:real^3->bool)
                     (x:real^3))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (path_connected:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (path_connected:(real^3->bool)->bool)
                     (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (locally:((real^N->bool)->bool)->(real^N->bool)->bool)
                     (path_connected:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (locally:((real^3->bool)->bool)->(real^3->bool)->bool)
                     (path_connected:(real^3->bool)->bool)
                     (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (locally:((real^N->bool)->bool)->(real^N->bool)->bool)
                     (connected:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (locally:((real^3->bool)->bool)->(real^3->bool)->bool)
                     (connected:(real^3->bool)->bool)
                     (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3)) /\
                 (!(y:real^N).
                      ?(x:real^3).
                          (f:real^3->real^N) (x:real^3) = (y:real^N))
                 ==> (inside:(real^N->bool)->real^N->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((inside:(real^3->bool)->real^3->bool)
                     (s:real^3->bool))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3)) /\
                 (!(y:real^N).
                      ?(x:real^3).
                          (f:real^3->real^N) (x:real^3) = (y:real^N))
                 ==> (outside:(real^N->bool)->real^N->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                     (f:real^3->real^N)
                     ((outside:(real^3->bool)->real^3->bool)
                     (s:real^3->bool))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (simply_connected:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (simply_connected:(real^3->bool)->bool)
                     (s:real^3->bool)) /\
            (!(s:real^3->bool) (t:real^?1174988->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (s:real^3->bool) homotopy_equivalent
                      (t:real^?1174988->bool)) =
                     ((s:real^3->bool) homotopy_equivalent
                      (t:real^?1174988->bool))) /\
            (!(s:real^?1175039->bool) (t:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((s:real^?1175039->bool) homotopy_equivalent
                      (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (t:real^3->bool)) =
                     ((s:real^?1175039->bool) homotopy_equivalent
                      (t:real^3->bool))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (contractible:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (contractible:(real^3->bool)->bool)
                     (s:real^3->bool)) /\
            ((!(x:real^3) (y:real^3).
                  (f:real^3->real^N) (x:real^3) =
                  (f:real^3->real^N) (y:real^3)
                  ==> (x:real^3) = (y:real^3))
             ==> (dimension:(real^N->bool)->int)
                 ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                  (f:real^3->real^N)
                 (s:real^3->bool)) =
                 (dimension:(real^3->bool)->int) (s:real^3->bool)) /\
            (!(c:real^3->bool) (s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (c:real^3->bool) face_of
                      (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (s:real^3->bool)) =
                     ((c:real^3->bool) face_of (s:real^3->bool))) /\
            ((!(x:real^3) (y:real^3).
                  (f:real^3->real^N) (x:real^3) =
                  (f:real^3->real^N) (y:real^3)
                  ==> (x:real^3) = (y:real^3))
             ==> ((f:real^3->real^N) (x:real^3) extreme_point_of
                  (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                  (f:real^3->real^N)
                  (s:real^3->bool)) =
                 ((x:real^3) extreme_point_of (s:real^3->bool))) /\
            (!(c:real^3->bool) (s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (c:real^3->bool) facet_of
                      (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (s:real^3->bool)) =
                     ((c:real^3->bool) facet_of (s:real^3->bool))) /\
            (!(c:real^3->bool) (s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (c:real^3->bool) edge_of
                      (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (s:real^3->bool)) =
                     ((c:real^3->bool) edge_of (s:real^3->bool))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3)) /\
                 (!(y:real^N).
                      ?(x:real^3).
                          (f:real^3->real^N) (x:real^3) = (y:real^N))
                 ==> (polyhedron:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (polyhedron:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(s:real^3->bool) (n:int).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> ((n:int) simplex
                      (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (s:real^3->bool)) =
                     ((n:int) simplex (s:real^3->bool))) /\
            (!(tr:(real^3->bool)->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3)) /\
                 (!(y:real^N).
                      ?(x:real^3).
                          (f:real^3->real^N) (x:real^3) = (y:real^N))
                 ==> (simplicial_complex:((real^N->bool)->bool)->bool)
                     ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                      ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N))
                     (tr:(real^3->bool)->bool)) =
                     (simplicial_complex:((real^3->bool)->bool)->bool)
                     (tr:(real^3->bool)->bool)) /\
            (!(tr:(real^3->bool)->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3)) /\
                 (!(y:real^N).
                      ?(x:real^3).
                          (f:real^3->real^N) (x:real^3) = (y:real^N))
                 ==> (triangulation:((real^N->bool)->bool)->bool)
                     ((IMAGE:((real^3->bool)->real^N->bool)->((real^3->bool)->bool)->(real^N->bool)->bool)
                      ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N))
                     (tr:(real^3->bool)->bool)) =
                     (triangulation:((real^3->bool)->bool)->bool)
                     (tr:(real^3->bool)->bool)) /\
            (!(s:real^3->bool) (t:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3)) /\
                 (!(y:real^N).
                      ?(x:real^3).
                          (f:real^3->real^N) (x:real^3) = (y:real^N))
                 ==> ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (t:real^3->bool) retract_of
                      (IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                      (s:real^3->bool)) =
                     ((t:real^3->bool) retract_of (s:real^3->bool))) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (AR:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (AR:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (ANR:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (ANR:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(s:real^3->bool).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (ENR:(real^N->bool)->bool)
                     ((IMAGE:(real^3->real^N)->(real^3->bool)->real^N->bool)
                      (f:real^3->real^N)
                     (s:real^3->bool)) =
                     (ENR:(real^3->bool)->bool) (s:real^3->bool)) /\
            (!(g:real^1->real^3).
                 (!(x:real^3) (y:real^3).
                      (f:real^3->real^N) (x:real^3) =
                      (f:real^3->real^N) (y:real^3)
                      ==> (x:real^3) = (y:real^3))
                 ==> (rectifiable_path:(real^1->real^N)->bool)
                     ((f:real^3->real^N) o (g:real^1->real^3)) =
                     (rectifiable_path:(real^1->real^3)->bool)
                     (g:real^1->real^3)) /\
            (!(g:real^1->real^3).
                 (path_length:(real^1->real^N)->real)
                 ((f:real^3->real^N) o (g:real^1->real^3)) =
                 (path_length:(real^1->real^3)->real)
                 (g:real^1->real^3)) /\
            (!(x:real^3) (y:real^3).
                 (vector_angle:real^N->real^N->real)
                 ((f:real^3->real^N) (x:real^3))
                 ((f:real^3->real^N) (y:real^3)) =
                 (vector_angle:real^3->real^3->real) (x:real^3)
                 (y:real^3)) /\
            (!(a:real^3) (b:real^3) (c:real^3).
                 (angle:real^N#real^N#real^N->real)
                 ((f:real^3->real^N) (a:real^3),
                  (f:real^3->real^N) (b:real^3),
                  (f:real^3->real^N) (c:real^3)) =
                 (angle:real^3#real^3#real^3->real)
                 ((a:real^3),(b:real^3),(c:real^3)))
            ==> (real_le:real->real->bool)
                ((angle:real^N#real^N#real^N->real)
                ((f:real^3->real^N) (x:real^3),
                 (f:real^3->real^N) ((vec:num->real^3) 0),
                 (f:real^3->real^N) (x'':real^3)))
                ((real_add:real->real->real)
                 ((angle:real^N#real^N#real^N->real)
                 ((f:real^3->real^N) (x:real^3),
                  (f:real^3->real^N) ((vec:num->real^3) 0),
                  (f:real^3->real^N) (x':real^3)))
                ((angle:real^N#real^N#real^N->real)
                ((f:real^3->real^N) (x':real^3),
                 (f:real^3->real^N) ((vec:num->real^3) 0),
                 (f:real^3->real^N) (x'':real^3)))) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> REWRITE_TAC [th])),3,14,13,12,19,18,17,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,14,13,12,19,18,17,22;
          real_le (angle (f x,f (vec 0),f x''))
          (real_add (angle (f x,f (vec 0),f x'))
          (angle (f x',f (vec 0),f x''))) [23] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (end_itlist CONJ
     (mapfilter (ISPEC (parse_term "f:real^3->real^N"))
        (!invariant_under_linear)))),3,14,13,12,19,18,17,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,14,13,12,19,18,17,23;
        (?x. u = f x) /\ (?x. v = f x) /\ (?x. w = f x)
        ==> real_le (angle (u,f (vec 0),w))
            (real_add (angle (u,f (vec 0),v)) (angle (v,f (vec 0),w))) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),3,14,13,12,16;
        {u, v, w} SUBSET IMAGE f (:real^3)
        ==> real_le (angle (u,f (vec 0),w))
            (real_add (angle (u,f (vec 0),v)) (angle (v,f (vec 0),w))) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [INSERT_SUBSET; EMPTY_SUBSET; IN_IMAGE; IN_UNIV]),3,14,13,12,24;
        real_le (angle (u,f (vec 0),w))
        (real_add (angle (u,f (vec 0),v)) (angle (v,f (vec 0),w))) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "{u:real^N,v,w} SUBSET IMAGE f (:real^3)") MP_TAC),3,14,13,12,15,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) SUBST1_TAC SYM) (MATCH_MP LINEAR_0))),3,14,13,12,26;
      (?f.
           linear f /\
           span {u, v, w} SUBSET IMAGE f (:real^3) /\
           (!x. vector_norm (f x) = vector_norm x))
      ==> real_le (angle (u,vec 0,w))
          (real_add (angle (u,vec 0,v)) (angle (v,vec 0,w))) [27]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "f:real^3->real^N") STRIP_ASSUME_TAC)),3,11;
      subspace (span {u, v, w}) /\
      dim (span {u, v, w}) <= dimindex (:3) /\
      dimindex (:3) <= dimindex (:N)
      ==> real_le (angle (u,vec 0,w))
          (real_add (angle (u,vec 0,v)) (angle (v,vec 0,w))) [28]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP ISOMETRY_UNIV_SUPERSET_SUBSPACE))),3,27;
    qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "subspace(span{u:real^N,v,w}) /\\\n                dim(span{u,v,w}) <= dimindex(:3) /\\\n                dimindex(:3) <= dimindex(:N)")
  MP_TAC),3,10,28;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (GEOM_ORIGIN_TAC (parse_term "p:real^N")),3,4;
  dimindex (:N) <= dimindex (:3)
  ==> (!p (u :real^N) v w.
           real_le (angle ((u :real^N),p,w))
           (real_add (angle ((u :real^N),p,v)) (angle (v,p,w)))) [29]
  proof
    assume dimindex (:N) <= dimindex (:3) [30];
  qed
    by MIZ3_HOL_CONTEXT [""] (exec_tactic "let lemma2 =\n  Miz3_import_facts.get\n    \"@binding:Multivariate/geom.ml:1190:15:__miz3_local_54608:0\" in\nFIRST_ASSUM ((o) ACCEPT_TAC (C GEOM_DROP_DIMENSION_RULE lemma2))"),30;
qed
  by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_TAC
  (ARITH_RULE
     (parse_term
        "dimindex(:3) <= dimindex(:N) \\/ dimindex(:N) <= dimindex(:3)"))),2,29;
|miz})));;

let VECTOR_ANGLE_TRIANGLE_LAW = Miz3_inline.prove
 (`!u v w:real^N. vector_angle u w <= vector_angle u v + vector_angle v w`,
  ("@binding:Multivariate/geom.ml:1247:4:VECTOR_ANGLE_TRIANGLE_LAW:0", {miz|!(u:real^N) v w. (vector_angle u w <= vector_angle u v + vector_angle v w) by REWRITE_TAC [VECTOR_ANGLE_ANGLE; ANGLE_TRIANGLE_LAW];
|miz}));;

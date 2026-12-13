(* ========================================================================= *)
(* Green's theorem for rectifiable Jordan curves via the Cauchy transform.   *)
(*                                                                           *)
(* MAIN RESULT (COMPLEX_GREEN):                                              *)
(*   For f locally C^1 near the curve, g a rectifiable closed path:          *)
(*     (1/2i) path_integral g f                                              *)
(*       = integral_C winding_number(g,z) * dbar(f)(z) dA(z)                 *)
(*                                                                           *)
(* COROLLARIES:                                                              *)
(*   COMPLEX_GREEN_ALT    -- with Cx(Re(winding_number)) (technical form)    *)
(*   COMPLEX_GREEN_INSIDE -- integral restricted to inside(path_image g)     *)
(*   GREEN_THEOREM_CURL   -- real curl form with partial derivatives         *)
(*   GREEN_AREA_ABS       -- orientation-free area via path integral         *)
(*                                                                           *)
(* HIGH-LEVEL PROOF STRATEGY                                                 *)
(*                                                                           *)
(* The approach avoids the usual regularity theory for the Riemann mapping   *)
(* or smoothing/approximation of the boundary curve. Instead, it uses the    *)
(* Cauchy transform (the convolution operator Tf(w) = integral f(z)/(z-w))   *)
(* as a left inverse of the d-bar operator, inspired by Kostya_I's answer:   *)
(*   https://mathoverflow.net/questions/307713                               *)
(* The technique is rooted in the Cauchy transform / dbar framework of       *)
(* Ahlfors, "Lectures on Quasiconformal Mappings" (1966, 2nd ed. 2006),      *)
(* and appears in Bonk's UCLA complex analysis lecture notes, Ch. 20:        *)
(*   https://www.math.ucla.edu/~mbonk/complana.pdf                           *)
(* The key steps are:                                                        *)
(*                                                                           *)
(* 1. POMPEIU FORMULA (CAUCHY_TRANSFORM_INVERTS_DBAR):                       *)
(*    For f in C^1_c(C), integral dbar(f)(z)/(z-w) dA(z) = -pi*f(w).         *)
(*    Proved via polar coordinates and integration by parts.                 *)
(*    See Ahlfors, "Complex Analysis", Ch.5; Bonk, lecture notes, Lemma 20.  *)
(*                                                                           *)
(* 2. FUBINI EXCHANGE (FUBINI_PATH_AREA):                                    *)
(*    Swap the path integral and area integral:                              *)
(*      integral_C (integral_gamma f(z)/(z-w) |dw|) dA(z)                    *)
(*        = integral_gamma (integral_C f(z)/(z-w) dA(z)) |dw|                *)
(*    Uses product-space absolute integrability (Lp estimates + Holder).     *)
(*                                                                           *)
(* 3. SMOOTH EXTENSION (SMOOTH_EXTENSION_FROM_OPEN):                         *)
(*    Given f locally C^1 near the curve, extend to a C^1 function with      *)
(*    compact support on all of C. Uses Hermite cutoff functions composed    *)
(*    with a finite ball cover (Lebesgue number lemma).                      *)
(*                                                                           *)
(* 4. ASSEMBLY (COMPLEX_GREEN_ALT):                                          *)
(*    Combine Pompeiu + Fubini: the path integral of f equals an area        *)
(*    integral of winding_number * dbar(f). The winding number appears       *)
(*    because the Cauchy kernel 1/(z-w) integrated along the path gives      *)
(*    2*pi*i*winding_number(g,w) by definition. The smooth extension step    *)
(*    reduces the local C^1 case to the global C^1 case.                     *)
(* ========================================================================= *)

needs "Multivariate/cauchy.ml";;
needs "Multivariate/lpspaces.ml";;

prioritize_real();;

(* ========================================================================= *)
(* The Wirtinger (d-bar) derivative.                                         *)
(*                                                                           *)
(* For a real-differentiable function f: C -> C with Jacobian J at z:        *)
(*   df/dz-bar = (1/2)(J11 - J22 + i*(J21 + J12))                            *)
(*             = (1/2)(df/dx + i*df/dy)                                      *)
(*                                                                           *)
(* f is holomorphic iff df/dz-bar = 0 (Cauchy-Riemann equations).            *)
(* ========================================================================= *)

(* The d-bar derivative in terms of the Jacobian matrix                      *)
let wirtinger_dbar = new_definition
 `wirtinger_dbar (f:complex->complex) (z:complex) =
    complex((jacobian f (at z))$1$1 - (jacobian f (at z))$2$2,
            (jacobian f (at z))$2$1 + (jacobian f (at z))$1$2) / Cx(&2)`;;

(* The holomorphic Wirtinger derivative df/dz                                *)
let wirtinger_dz = new_definition
 `wirtinger_dz (f:complex->complex) (z:complex) =
    complex((jacobian f (at z))$1$1 + (jacobian f (at z))$2$2,
            (jacobian f (at z))$2$1 - (jacobian f (at z))$1$2) / Cx(&2)`;;

(* ------------------------------------------------------------------------- *)
(* Key property: wirtinger_dbar = 0 iff f is holomorphic.                    *)
(* This is exactly the Cauchy-Riemann equations.                             *)
(* ------------------------------------------------------------------------- *)

let WIRTINGER_DBAR_EQ_ZERO = Miz3_inline.prove
 (`!f z. f differentiable (at z)
         ==> (wirtinger_dbar f z = Cx(&0) <=>
              f complex_differentiable (at z))`,
  ("@binding:100/green.ml:84:4:WIRTINGER_DBAR_EQ_ZERO:0", {miz|forall f z.
    f differentiable at z
    ==> (wirtinger_dbar f z = Cx (&0) <=>
         f complex_differentiable at z)
proof
  let f be real^2->real^2;
  let z be real^2;
  assume f differentiable at z [hyp];
  (jacobian f (at z)$1$1 - jacobian f (at z)$2$2) / &2 = &0 /\
  (jacobian f (at z)$2$1 + jacobian f (at z)$1$2) / &2 = &0 <=>
  f differentiable at z /\
  jacobian f (at z)$1$1 = jacobian f (at z)$2$2 /\
  jacobian f (at z)$1$2 = --(jacobian f (at z)$2$1) [sufficient2] by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), hyp;
  (jacobian f (at z)$1$1 - jacobian f (at z)$2$2) / &2 = &0 /\
  (jacobian f (at z)$2$1 + jacobian f (at z)$1$2) / &2 = &0 <=>
  f complex_differentiable at z [sufficient] by REWRITE_TAC [CAUCHY_RIEMANN], sufficient2;
qed by REWRITE_TAC
  [wirtinger_dbar; COMPLEX_EQ; RE_DIV_CX; IM_DIV_CX; RE; IM; RE_CX; IM_CX], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* When f is holomorphic, wirtinger_dz agrees with complex_derivative.       *)
(* ------------------------------------------------------------------------- *)

let WIRTINGER_DZ_COMPLEX_DERIVATIVE = Miz3_inline.prove
 (`!f z. f complex_differentiable (at z)
         ==> wirtinger_dz f z = complex_derivative f z`,
  ("@binding:100/green.ml:98:4:WIRTINGER_DZ_COMPLEX_DERIVATIVE:0", {miz|forall f z.
    f complex_differentiable at z
    ==> wirtinger_dz f z = complex_derivative f z
proof
  let f be real^2->real^2;
  let z be real^2;
  assume f complex_differentiable at z [hyp];
  complex_derivative f z =
  complex (jacobian f (at z)$1$1,jacobian f (at z)$2$1) [fact] by MATCH_MP COMPLEX_DERIVATIVE_JACOBIAN, hyp;
  now [sufficient2]
    assume f differentiable at z [hyp2];
    assume jacobian f (at z)$1$1 = jacobian f (at z)$2$2 [hyp3];
    assume jacobian f (at z)$1$2 = --(jacobian f (at z)$2$1) [hyp4];
    thus complex_derivative f z =
    complex (jacobian f (at z)$1$1,jacobian f (at z)$2$1)
    ==> wirtinger_dz f z = complex_derivative f z
    proof
      complex
      (jacobian f (at z)$1$1 + jacobian f (at z)$2$2,
       jacobian f (at z)$2$1 - jacobian f (at z)$1$2) /
      Cx (&2) =
      complex (jacobian f (at z)$1$1,jacobian f (at z)$2$1) [sufficient4] by (ASM_REWRITE_TAC [COMPLEX_EQ; RE_DIV_CX; IM_DIV_CX; RE; IM] THEN REAL_ARITH_TAC), hyp, hyp2, hyp3, hyp4;
      complex_derivative f z =
      complex (jacobian f (at z)$1$1,jacobian f (at z)$2$1)
      ==> complex
          (jacobian f (at z)$1$1 + jacobian f (at z)$2$2,
           jacobian f (at z)$2$1 - jacobian f (at z)$1$2) /
          Cx (&2) =
          complex_derivative f z [sufficient3] by DISCH_THEN SUBST1_TAC, hyp, hyp2, hyp3, hyp4, sufficient4;
    qed by REWRITE_TAC [wirtinger_dz], sufficient3;
  end;
  complex_derivative f z =
  complex (jacobian f (at z)$1$1,jacobian f (at z)$2$1)
  ==> wirtinger_dz f z = complex_derivative f z [sufficient] by FIRST_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [CAUCHY_RIEMANN])), hyp, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The Jacobian can be recovered from wirtinger_dz and wirtinger_dbar.       *)
(* This is the real content: the Jacobian acts as                            *)
(*   J(h) = dz(f) * h + dbar(f) * cnj(h)                                     *)
(* which connects the real derivative to the Wirtinger operators.            *)
(* ------------------------------------------------------------------------- *)

let FRECHET_WIRTINGER = Miz3_inline.prove
 (`!f f' z. (f has_derivative f') (at z)
            ==> !h:complex. f'(h) =
                    wirtinger_dz f z * h + wirtinger_dbar f z * cnj h`,
  ("@binding:100/green.ml:117:4:FRECHET_WIRTINGER:0", {miz|forall f f' z.
    (f has_derivative f') (at z)
    ==> (forall h.
             f' h = wirtinger_dz f z * h + wirtinger_dbar f z * cnj h)
proof
  let f f' be real^2->real^2;
  let z be real^2;
  assume (f has_derivative f') (at z) [hyp];
  let h be real^2;
  f differentiable at z [fact] by ASM_MESON_TAC [differentiable], hyp;
  f' = (\h. jacobian f (at z) ** h) [first]
  proof
    exists f'' x.
        (f'' has_derivative f') (at x) /\
        (f'' has_derivative (\h. jacobian f (at z) ** h)) (at x) [sufficient]
    proof
      take f;
      take z;
    qed by ASM_REWRITE_TAC [GSYM JACOBIAN_WORKS], hyp, fact;
  qed by MATCH_MP_TAC FRECHET_DERIVATIVE_UNIQUE_AT, sufficient;
  (\h. jacobian f (at z) ** h) h =
  wirtinger_dz f z * h + wirtinger_dbar f z * cnj h [second]
  proof
    jacobian f (at z)$1$1 * h$1 + jacobian f (at z)$1$2 * h$2 =
    (jacobian f (at z)$1$1 + jacobian f (at z)$2$2) / &2 * h$1 -
    (jacobian f (at z)$2$1 - jacobian f (at z)$1$2) / &2 * h$2 +
    (jacobian f (at z)$1$1 - jacobian f (at z)$2$2) / &2 * h$1 -
    (jacobian f (at z)$2$1 + jacobian f (at z)$1$2) / &2 * --(h$2) /\
    jacobian f (at z)$2$1 * h$1 + jacobian f (at z)$2$2 * h$2 =
    ((jacobian f (at z)$1$1 + jacobian f (at z)$2$2) / &2 * h$2 +
     (jacobian f (at z)$2$1 - jacobian f (at z)$1$2) / &2 * h$1) +
    (jacobian f (at z)$1$1 - jacobian f (at z)$2$2) / &2 * --(h$2) +
    (jacobian f (at z)$2$1 + jacobian f (at z)$1$2) / &2 * h$1 [sufficient6] by (REWRITE_TAC [GSYM RE_DEF; GSYM IM_DEF] THEN REAL_ARITH_TAC), hyp, fact;
    ((lambda i. jacobian f (at z)$i$1 * h$1 + jacobian f (at z)$i$2 * h$2) :real^2)$
    1 =
    (jacobian f (at z)$1$1 + jacobian f (at z)$2$2) / &2 * h$1 -
    (jacobian f (at z)$2$1 - jacobian f (at z)$1$2) / &2 * h$2 +
    (jacobian f (at z)$1$1 - jacobian f (at z)$2$2) / &2 * h$1 -
    (jacobian f (at z)$2$1 + jacobian f (at z)$1$2) / &2 * --(h$2) /\
    ((lambda i. jacobian f (at z)$i$1 * h$1 + jacobian f (at z)$i$2 * h$2) :real^2)$
    2 =
    ((jacobian f (at z)$1$1 + jacobian f (at z)$2$2) / &2 * h$2 +
     (jacobian f (at z)$2$1 - jacobian f (at z)$1$2) / &2 * h$1) +
    (jacobian f (at z)$1$1 - jacobian f (at z)$2$2) / &2 * --(h$2) +
    (jacobian f (at z)$2$1 + jacobian f (at z)$1$2) / &2 * h$1 [sufficient5] by SIMP_TAC [LAMBDA_BETA; DIMINDEX_2; ARITH], hyp, fact, sufficient6;
    Re
    (lambda i. jacobian f (at z)$i$1 * h$1 + jacobian f (at z)$i$2 * h$2) =
    (jacobian f (at z)$1$1 + jacobian f (at z)$2$2) / &2 * Re h -
    (jacobian f (at z)$2$1 - jacobian f (at z)$1$2) / &2 * Im h +
    (jacobian f (at z)$1$1 - jacobian f (at z)$2$2) / &2 * Re h -
    (jacobian f (at z)$2$1 + jacobian f (at z)$1$2) / &2 * --Im h /\
    Im
    (lambda i. jacobian f (at z)$i$1 * h$1 + jacobian f (at z)$i$2 * h$2) =
    ((jacobian f (at z)$1$1 + jacobian f (at z)$2$2) / &2 * Im h +
     (jacobian f (at z)$2$1 - jacobian f (at z)$1$2) / &2 * Re h) +
    (jacobian f (at z)$1$1 - jacobian f (at z)$2$2) / &2 * --Im h +
    (jacobian f (at z)$2$1 + jacobian f (at z)$1$2) / &2 * Re h [sufficient4] by REWRITE_TAC [RE_DEF; IM_DEF], sufficient5;
    Re (jacobian f (at z) ** h) =
    Re
    (complex
     (jacobian f (at z)$1$1 + jacobian f (at z)$2$2,
      jacobian f (at z)$2$1 - jacobian f (at z)$1$2) /
     Cx (&2) *
     h +
     complex
     (jacobian f (at z)$1$1 - jacobian f (at z)$2$2,
      jacobian f (at z)$2$1 + jacobian f (at z)$1$2) /
     Cx (&2) *
     cnj h) /\
    Im (jacobian f (at z) ** h) =
    Im
    (complex
     (jacobian f (at z)$1$1 + jacobian f (at z)$2$2,
      jacobian f (at z)$2$1 - jacobian f (at z)$1$2) /
     Cx (&2) *
     h +
     complex
     (jacobian f (at z)$1$1 - jacobian f (at z)$2$2,
      jacobian f (at z)$2$1 + jacobian f (at z)$1$2) /
     Cx (&2) *
     cnj h) [sufficient3] by REWRITE_TAC
      [cnj;
      complex_mul;
      complex_add;
      RE;
      IM;
      RE_DIV_CX;
      IM_DIV_CX;
      matrix_vector_mul;
      DIMINDEX_2;
      SUM_2], sufficient4;
    jacobian f (at z) ** h =
    complex
    (jacobian f (at z)$1$1 + jacobian f (at z)$2$2,
     jacobian f (at z)$2$1 - jacobian f (at z)$1$2) /
    Cx (&2) *
    h +
    complex
    (jacobian f (at z)$1$1 - jacobian f (at z)$2$2,
     jacobian f (at z)$2$1 + jacobian f (at z)$1$2) /
    Cx (&2) *
    cnj h [sufficient2] by REWRITE_TAC [COMPLEX_EQ], sufficient3;
  qed by REWRITE_TAC [wirtinger_dz; wirtinger_dbar], sufficient2;
qed by SUBGOAL_THEN
  `f' = (\h:complex. jacobian (f:complex->complex) (at z) ** h)`
  SUBST1_TAC, hyp, fact, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Wirtinger d-bar of z-bar is 1 (conjugation).                              *)
(* This is a key test: d/dz-bar(z-bar) = 1.                                  *)
(* We need the Jacobian of the conjugation function.                         *)
(* ------------------------------------------------------------------------- *)

let HAS_DERIVATIVE_CNJ = Miz3_inline.prove
 (`!z. (cnj has_derivative cnj) (at z)`,
  ("@binding:100/green.ml:146:4:HAS_DERIVATIVE_CNJ:0", {miz|forall z. (cnj has_derivative cnj) (at z)
proof
  let z be real^2;
  linear cnj [sufficient] by REWRITE_TAC [LINEAR_CNJ];
qed by MATCH_MP_TAC HAS_DERIVATIVE_LINEAR, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Wirtinger d-bar of specific simple functions.                             *)
(* We compute d-bar(z-bar) = 1, which is needed for the area formula.        *)
(* This requires computing the Jacobian of conjugation.                      *)
(* ------------------------------------------------------------------------- *)

(* Jacobian of conjugation: cnj(x + iy) = x - iy, so J = [[1,0],[0,-1]]      *)
let JACOBIAN_CNJ = Miz3_inline.prove
 (`!z. jacobian cnj (at z) = (vector[vector[&1;&0]; vector[&0;-- &1]]:real^2^2)`,
  ("@binding:100/green.ml:158:4:JACOBIAN_CNJ:0", {miz|!z. (jacobian cnj (at z) = vector [vector [&1; &0]; vector [&0; -- &1]])
proof
  let z be real^2;
  frechet_derivative cnj (at z) = cnj [first]
  proof
    (cnj has_derivative cnj) (at z) [sufficient2] by REWRITE_TAC [HAS_DERIVATIVE_CNJ];
  qed by MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT, sufficient2;
  (matrix cnj = vector [vector [&1; &0]; vector [&0; -- &1]]) [second]
  proof
    cnj = (\x. vector [vector [&1; &0]; vector [&0; -- &1]] ** x) [first2]
    proof
      now [sufficient4]
        let w be real^2;
        thus cnj w = vector [vector [&1; &0]; vector [&0; -- &1]] ** w
        proof
          complex (w$1,--(w$2))$1 = &1 * w$1 + &0 * w$2 /\
          complex (w$1,--(w$2))$2 = &0 * w$1 + -- &1 * w$2 [sufficient8] by (REWRITE_TAC [GSYM RE_DEF; GSYM IM_DEF; RE; IM] THEN REAL_ARITH_TAC);
          complex (w$1,--(w$2))$1 =
          ((lambda i.
                (vector :(real^2)list->real^2^2)
                [vector [&1; &0]; vector [&0; -- &1]]$
                i$
                1 *
                w$1 +
                (vector :(real^2)list->real^2^2)
                [vector [&1; &0]; vector [&0; -- &1]]$
                i$
                2 *
                w$2) :real^2)$
          1 /\
          complex (w$1,--(w$2))$2 =
          ((lambda i.
                (vector :(real^2)list->real^2^2)
                [vector [&1; &0]; vector [&0; -- &1]]$
                i$
                1 *
                w$1 +
                (vector :(real^2)list->real^2^2)
                [vector [&1; &0]; vector [&0; -- &1]]$
                i$
                2 *
                w$2) :real^2)$
          2 [sufficient7] by SIMP_TAC [LAMBDA_BETA; DIMINDEX_2; ARITH; VECTOR_2], sufficient8;
          Re (complex (Re w,--Im w)) =
          Re
          (lambda i.
               (vector :(real^2)list->real^2^2)
               [vector [&1; &0]; vector [&0; -- &1]]$
               i$
               1 *
               w$1 +
               (vector :(real^2)list->real^2^2)
               [vector [&1; &0]; vector [&0; -- &1]]$
               i$
               2 *
               w$2) /\
          Im (complex (Re w,--Im w)) =
          Im
          (lambda i.
               (vector :(real^2)list->real^2^2)
               [vector [&1; &0]; vector [&0; -- &1]]$
               i$
               1 *
               w$1 +
               (vector :(real^2)list->real^2^2)
               [vector [&1; &0]; vector [&0; -- &1]]$
               i$
               2 *
               w$2) [sufficient6] by REWRITE_TAC [RE_DEF; IM_DEF], sufficient7;
          Re (cnj w) = Re (vector [vector [&1; &0]; vector [&0; -- &1]] ** w) /\
          Im (cnj w) = Im (vector [vector [&1; &0]; vector [&0; -- &1]] ** w) [sufficient5] by REWRITE_TAC [cnj; matrix_vector_mul; DIMINDEX_2; SUM_2], sufficient6;
        qed by REWRITE_TAC [COMPLEX_EQ], sufficient5;
      end;
      forall x. cnj x = vector [vector [&1; &0]; vector [&0; -- &1]] ** x [sufficient3] by X_GEN_TAC `w:complex`, sufficient4;
    qed by REWRITE_TAC [FUN_EQ_THM], sufficient3;
    ((matrix :(real^2->real^2)->real^2^2)
    (\x. vector [vector [&1; &0]; vector [&0; -- &1]] ** x) =
    vector [vector [&1; &0]; vector [&0; -- &1]]) [second2] by REWRITE_TAC [MATRIX_OF_MATRIX_VECTOR_MUL];
  qed by SUBGOAL_THEN
    `cnj = (\x:complex.
         (vector[vector[&1;&0]; vector[&0;-- &1]]:real^2^2) ** x)`
    SUBST1_TAC, first2, second2;
  (matrix (frechet_derivative cnj (at z)) =
  vector [vector [&1; &0]; vector [&0; -- &1]]) [sufficient] by SUBGOAL_THEN `frechet_derivative cnj (at z) = cnj` SUBST1_TAC, first, second;
qed by REWRITE_TAC [jacobian], sufficient;
|miz}));;

let WIRTINGER_DBAR_CNJ = Miz3_inline.prove
 (`wirtinger_dbar cnj = \z. Cx(&1)`,
  ("@binding:100/green.ml:177:4:WIRTINGER_DBAR_CNJ:0", {miz|wirtinger_dbar cnj = (\z. Cx (&1))
proof
  complex (&2,&0) / complex (&2,&0) = complex (&1,&0) [sufficient3] by (REWRITE_TAC
    [complex_div; COMPLEX_EQ; RE; IM; complex_mul; complex_inv; RE_CX; IM_CX] THEN REAL_ARITH_TAC);
  complex (&1 - -- &1,&0 + &0) / complex (&2,&0) = complex (&1,&0) [sufficient2] by CONV_TAC (ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV), sufficient3;
  complex (&1 - -- &1,&0 + &0) / Cx (&2) = Cx (&1) [sufficient] by REWRITE_TAC [CX_DEF], sufficient2;
qed by REWRITE_TAC [FUN_EQ_THM; wirtinger_dbar; JACOBIAN_CNJ; VECTOR_2], sufficient;
|miz}));;

let WIRTINGER_DBAR_I = Miz3_inline.prove
 (`wirtinger_dbar I = \z. Cx(&0)`,
  ("@binding:100/green.ml:186:4:WIRTINGER_DBAR_I:0", {miz|wirtinger_dbar I = (\z. Cx (&0)) by SIMP_TAC
  [I_DEF;
  FUN_EQ_THM;
  DIFFERENTIABLE_ID;
  WIRTINGER_DBAR_EQ_ZERO;
  COMPLEX_DIFFERENTIABLE_ID];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Wirtinger d-bar is continuous when the Jacobian is continuous.            *)
(* This is needed for the Fubini step in the Gauss-Green proof.              *)
(* ------------------------------------------------------------------------- *)

let WIRTINGER_DBAR_FRECHET = Miz3_inline.prove
 (`!f:complex->complex z.
        wirtinger_dbar f z =
        (frechet_derivative f (at z) (Cx(&1)) +
         ii * frechet_derivative f (at z) ii) / Cx(&2)`,
  ("@binding:100/green.ml:196:4:WIRTINGER_DBAR_FRECHET:0", {miz|forall f z.
    wirtinger_dbar f z =
    (frechet_derivative f (at z) (Cx (&1)) +
     ii * frechet_derivative f (at z) ii) /
    Cx (&2)
proof
  let f be real^2->real^2;
  let z be real^2;
  (frechet_derivative f (at z) (vector [&1; &0])$1 -
   frechet_derivative f (at z) (vector [&0; &1])$2) /
  &2 =
  (frechet_derivative f (at z) (vector [&1; &0])$1 +
   &0 * frechet_derivative f (at z) (vector [&0; &1])$1 -
   &1 * frechet_derivative f (at z) (vector [&0; &1])$2) /
  &2 /\
  (frechet_derivative f (at z) (vector [&1; &0])$2 +
   frechet_derivative f (at z) (vector [&0; &1])$1) /
  &2 =
  (frechet_derivative f (at z) (vector [&1; &0])$2 +
   &0 * frechet_derivative f (at z) (vector [&0; &1])$2 +
   &1 * frechet_derivative f (at z) (vector [&0; &1])$1) /
  &2 [sufficient8] by (REWRITE_TAC [GSYM RE_DEF; GSYM IM_DEF] THEN REAL_ARITH_TAC);
  (Re (frechet_derivative f (at z) (vector [&1; &0])) -
   Im (frechet_derivative f (at z) (vector [&0; &1]))) /
  &2 =
  (Re (frechet_derivative f (at z) (vector [&1; &0])) +
   &0 * Re (frechet_derivative f (at z) (vector [&0; &1])) -
   &1 * Im (frechet_derivative f (at z) (vector [&0; &1]))) /
  &2 /\
  (Im (frechet_derivative f (at z) (vector [&1; &0])) +
   Re (frechet_derivative f (at z) (vector [&0; &1]))) /
  &2 =
  (Im (frechet_derivative f (at z) (vector [&1; &0])) +
   &0 * Im (frechet_derivative f (at z) (vector [&0; &1])) +
   &1 * Re (frechet_derivative f (at z) (vector [&0; &1]))) /
  &2 [sufficient7] by REWRITE_TAC [RE_DEF; IM_DEF], sufficient8;
  (frechet_derivative f (at z) (Cx (&1))$1 -
   frechet_derivative f (at z) ii$2) /
  &2 =
  (frechet_derivative f (at z) (vector [&1; &0])$1 +
   &0 * frechet_derivative f (at z) (vector [&0; &1])$1 -
   &1 * frechet_derivative f (at z) (vector [&0; &1])$2) /
  &2 /\
  (frechet_derivative f (at z) (Cx (&1))$2 +
   frechet_derivative f (at z) ii$1) /
  &2 =
  (frechet_derivative f (at z) (vector [&1; &0])$2 +
   &0 * frechet_derivative f (at z) (vector [&0; &1])$2 +
   &1 * frechet_derivative f (at z) (vector [&0; &1])$1) /
  &2 [sufficient6] by REWRITE_TAC [GSYM RE_DEF; GSYM IM_DEF; ii; CX_DEF; complex], sufficient7;
  (frechet_derivative f (at z) (basis 1)$1 -
   frechet_derivative f (at z) (basis 2)$2) /
  &2 =
  (frechet_derivative f (at z) (vector [&1; &0])$1 +
   &0 * frechet_derivative f (at z) (vector [&0; &1])$1 -
   &1 * frechet_derivative f (at z) (vector [&0; &1])$2) /
  &2 /\
  (frechet_derivative f (at z) (basis 1)$2 +
   frechet_derivative f (at z) (basis 2)$1) /
  &2 =
  (frechet_derivative f (at z) (vector [&1; &0])$2 +
   &0 * frechet_derivative f (at z) (vector [&0; &1])$2 +
   &1 * frechet_derivative f (at z) (vector [&0; &1])$1) /
  &2 [sufficient5] by REWRITE_TAC [COMPLEX_BASIS], sufficient6;
  (frechet_derivative f (at z) (basis 1)$1 -
   frechet_derivative f (at z) (basis 2)$2) /
  &2 =
  (vector :(real)list->real^2)
  [frechet_derivative f (at z) ((vector :(real)list->real^2) [&1; &0])$1 +
   (vector :(real)list->real^2)
   [(vector :(real)list->real^2) [&0; &1]$1 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$1 -
    (vector :(real)list->real^2) [&0; &1]$2 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$2;
    (vector :(real)list->real^2) [&0; &1]$1 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$2 +
    (vector :(real)list->real^2) [&0; &1]$2 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$1]$
   1;
   frechet_derivative f (at z) ((vector :(real)list->real^2) [&1; &0])$2 +
   (vector :(real)list->real^2)
   [(vector :(real)list->real^2) [&0; &1]$1 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$1 -
    (vector :(real)list->real^2) [&0; &1]$2 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$2;
    (vector :(real)list->real^2) [&0; &1]$1 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$2 +
    (vector :(real)list->real^2) [&0; &1]$2 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$1]$
   2]$
  1 /
  &2 /\
  (frechet_derivative f (at z) (basis 1)$2 +
   frechet_derivative f (at z) (basis 2)$1) /
  &2 =
  (vector :(real)list->real^2)
  [frechet_derivative f (at z) ((vector :(real)list->real^2) [&1; &0])$1 +
   (vector :(real)list->real^2)
   [(vector :(real)list->real^2) [&0; &1]$1 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$1 -
    (vector :(real)list->real^2) [&0; &1]$2 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$2;
    (vector :(real)list->real^2) [&0; &1]$1 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$2 +
    (vector :(real)list->real^2) [&0; &1]$2 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$1]$
   1;
   frechet_derivative f (at z) ((vector :(real)list->real^2) [&1; &0])$2 +
   (vector :(real)list->real^2)
   [(vector :(real)list->real^2) [&0; &1]$1 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$1 -
    (vector :(real)list->real^2) [&0; &1]$2 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$2;
    (vector :(real)list->real^2) [&0; &1]$1 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$2 +
    (vector :(real)list->real^2) [&0; &1]$2 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$1]$
   2]$
  2 /
  &2 [sufficient4] by SIMP_TAC [LAMBDA_BETA; DIMINDEX_2; ARITH; VECTOR_2], sufficient5;
  (matrix (frechet_derivative f (at z))$1$1 -
   matrix (frechet_derivative f (at z))$2$2) /
  &2 =
  (vector :(real)list->real^2)
  [frechet_derivative f (at z) ((vector :(real)list->real^2) [&1; &0])$1 +
   (vector :(real)list->real^2)
   [(vector :(real)list->real^2) [&0; &1]$1 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$1 -
    (vector :(real)list->real^2) [&0; &1]$2 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$2;
    (vector :(real)list->real^2) [&0; &1]$1 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$2 +
    (vector :(real)list->real^2) [&0; &1]$2 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$1]$
   1;
   frechet_derivative f (at z) ((vector :(real)list->real^2) [&1; &0])$2 +
   (vector :(real)list->real^2)
   [(vector :(real)list->real^2) [&0; &1]$1 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$1 -
    (vector :(real)list->real^2) [&0; &1]$2 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$2;
    (vector :(real)list->real^2) [&0; &1]$1 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$2 +
    (vector :(real)list->real^2) [&0; &1]$2 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$1]$
   2]$
  1 /
  &2 /\
  (matrix (frechet_derivative f (at z))$2$1 +
   matrix (frechet_derivative f (at z))$1$2) /
  &2 =
  (vector :(real)list->real^2)
  [frechet_derivative f (at z) ((vector :(real)list->real^2) [&1; &0])$1 +
   (vector :(real)list->real^2)
   [(vector :(real)list->real^2) [&0; &1]$1 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$1 -
    (vector :(real)list->real^2) [&0; &1]$2 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$2;
    (vector :(real)list->real^2) [&0; &1]$1 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$2 +
    (vector :(real)list->real^2) [&0; &1]$2 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$1]$
   1;
   frechet_derivative f (at z) ((vector :(real)list->real^2) [&1; &0])$2 +
   (vector :(real)list->real^2)
   [(vector :(real)list->real^2) [&0; &1]$1 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$1 -
    (vector :(real)list->real^2) [&0; &1]$2 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$2;
    (vector :(real)list->real^2) [&0; &1]$1 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$2 +
    (vector :(real)list->real^2) [&0; &1]$2 *
    frechet_derivative f (at z) ((vector :(real)list->real^2) [&0; &1])$1]$
   2]$
  2 /
  &2 [sufficient3] by SIMP_TAC [MATRIX_COMPONENT; DIMINDEX_2; ARITH], sufficient4;
  (matrix (frechet_derivative f (at z))$1$1 -
   matrix (frechet_derivative f (at z))$2$2) /
  &2 =
  Re
  (vector
  [Re (frechet_derivative f (at z) (vector [&1; &0])) +
   Re
   (vector
   [Re (vector [&0; &1]) *
    Re (frechet_derivative f (at z) (vector [&0; &1])) -
    Im (vector [&0; &1]) *
    Im (frechet_derivative f (at z) (vector [&0; &1]));
    Re (vector [&0; &1]) *
    Im (frechet_derivative f (at z) (vector [&0; &1])) +
    Im (vector [&0; &1]) *
    Re (frechet_derivative f (at z) (vector [&0; &1]))]);
   Im (frechet_derivative f (at z) (vector [&1; &0])) +
   Im
   (vector
   [Re (vector [&0; &1]) *
    Re (frechet_derivative f (at z) (vector [&0; &1])) -
    Im (vector [&0; &1]) *
    Im (frechet_derivative f (at z) (vector [&0; &1]));
    Re (vector [&0; &1]) *
    Im (frechet_derivative f (at z) (vector [&0; &1])) +
    Im (vector [&0; &1]) *
    Re (frechet_derivative f (at z) (vector [&0; &1]))])]) /
  &2 /\
  (matrix (frechet_derivative f (at z))$2$1 +
   matrix (frechet_derivative f (at z))$1$2) /
  &2 =
  Im
  (vector
  [Re (frechet_derivative f (at z) (vector [&1; &0])) +
   Re
   (vector
   [Re (vector [&0; &1]) *
    Re (frechet_derivative f (at z) (vector [&0; &1])) -
    Im (vector [&0; &1]) *
    Im (frechet_derivative f (at z) (vector [&0; &1]));
    Re (vector [&0; &1]) *
    Im (frechet_derivative f (at z) (vector [&0; &1])) +
    Im (vector [&0; &1]) *
    Re (frechet_derivative f (at z) (vector [&0; &1]))]);
   Im (frechet_derivative f (at z) (vector [&1; &0])) +
   Im
   (vector
   [Re (vector [&0; &1]) *
    Re (frechet_derivative f (at z) (vector [&0; &1])) -
    Im (vector [&0; &1]) *
    Im (frechet_derivative f (at z) (vector [&0; &1]));
    Re (vector [&0; &1]) *
    Im (frechet_derivative f (at z) (vector [&0; &1])) +
    Im (vector [&0; &1]) *
    Re (frechet_derivative f (at z) (vector [&0; &1]))])]) /
  &2 [sufficient2] by REWRITE_TAC [RE_DEF; IM_DEF], sufficient3;
  Re
  (complex
   (matrix (frechet_derivative f (at z))$1$1 -
    matrix (frechet_derivative f (at z))$2$2,
    matrix (frechet_derivative f (at z))$2$1 +
    matrix (frechet_derivative f (at z))$1$2) /
   Cx (&2)) =
  Re
  ((frechet_derivative f (at z) (Cx (&1)) +
    ii * frechet_derivative f (at z) ii) /
   Cx (&2)) /\
  Im
  (complex
   (matrix (frechet_derivative f (at z))$1$1 -
    matrix (frechet_derivative f (at z))$2$2,
    matrix (frechet_derivative f (at z))$2$1 +
    matrix (frechet_derivative f (at z))$1$2) /
   Cx (&2)) =
  Im
  ((frechet_derivative f (at z) (Cx (&1)) +
    ii * frechet_derivative f (at z) ii) /
   Cx (&2)) [sufficient] by REWRITE_TAC
    [complex_add;
    complex_mul;
    RE;
    IM;
    RE_DIV_CX;
    IM_DIV_CX;
    ii;
    CX_DEF;
    complex], sufficient2;
qed by REWRITE_TAC [wirtinger_dbar; jacobian; COMPLEX_EQ], sufficient;
|miz}));;

let WIRTINGER_DBAR_CONTINUOUS = Miz3_inline.prove
 (`!f:complex->complex s.
        (!h. (\z. frechet_derivative f (at z) h) continuous_on s)
        ==> (\z. wirtinger_dbar f z) continuous_on s`,
  ("@binding:100/green.ml:215:4:WIRTINGER_DBAR_CONTINUOUS:0", {miz|forall f s.
    (forall h. (\z. frechet_derivative f (at z) h) continuous_on s)
    ==> (\z. wirtinger_dbar f z) continuous_on s
proof
  let f be real^2->real^2;
  let s be real^2->bool;
  assume forall h. (\z. frechet_derivative f (at z) h) continuous_on s [hyp];
  (\z. frechet_derivative f (at z) (Cx (&1))) continuous_on s /\
  (\z. ii * frechet_derivative f (at z) ii) continuous_on s [sufficient4]
  proof
    thus (\z. frechet_derivative f (at z) (Cx (&1))) continuous_on s
    proof
      (\z. frechet_derivative f (at z) (Cx (&1))) continuous_on s [fact2] by SPEC `Cx(&1)`, hyp;
      (\z. frechet_derivative f (at z) (Cx (&1))) continuous_on s
      ==> (\z. frechet_derivative f (at z) (Cx (&1))) continuous_on s [sufficient7] by REWRITE_TAC [];
    qed by MATCH_MP_TAC, sufficient7, fact2;
    thus (\z. ii * frechet_derivative f (at z) ii) continuous_on s
    proof
      (\z. frechet_derivative f (at z) ii) continuous_on s [fact] by SPEC `ii`, hyp;
      (\z. frechet_derivative f (at z) ii) continuous_on s
      ==> (\z. frechet_derivative f (at z) ii) continuous_on s [sufficient6] by REWRITE_TAC [];
      (\z. frechet_derivative f (at z) ii) continuous_on s [sufficient5] by MATCH_MP_TAC, sufficient6, fact;
    qed by MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL, sufficient5;
  end;
  (\z.
       frechet_derivative f (at z) (Cx (&1)) +
       ii * frechet_derivative f (at z) ii) continuous_on
  s [sufficient3] by MATCH_MP_TAC CONTINUOUS_ON_ADD, sufficient4;
  (\z.
       (frechet_derivative f (at z) (Cx (&1)) +
        ii * frechet_derivative f (at z) ii) *
       inv (Cx (&2))) continuous_on
  s [sufficient2] by MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_RMUL, sufficient3;
  (\z.
       (frechet_derivative f (at z) (Cx (&1)) +
        ii * frechet_derivative f (at z) ii) /
       Cx (&2)) continuous_on
  s [sufficient] by REWRITE_TAC [complex_div], sufficient2;
qed by REWRITE_TAC [WIRTINGER_DBAR_FRECHET], sufficient;
|miz}));;

(* Wirtinger d-bar has bounded support when f does                           *)
let WIRTINGER_DBAR_BOUNDED_SUPPORT = Miz3_inline.prove
 (`!f:complex->complex.
        f differentiable_on (:complex) /\
        bounded (support (+) f (:complex))
        ==> bounded (support (+) (wirtinger_dbar f) (:complex))`,
  ("@binding:100/green.ml:228:4:WIRTINGER_DBAR_BOUNDED_SUPPORT:0", {miz|!f. (f differentiable_on (:real^2) /\ bounded (support (+) f (:real^2))
==> bounded (support (+) (wirtinger_dbar f) (:real^2)))
proof
  let f be real^2->real^2;
  assume f differentiable_on (:real^2) /\ bounded (support (+) f (:real^2)) [hyp];
  exists t.
      bounded t /\ support (+) (wirtinger_dbar f) (:real^2) SUBSET t [sufficient]
  proof
    take closure (support (+) f (:real^2));
    now [sufficient4]
      let z be real^2;
      thus z IN support (+) (wirtinger_dbar f) (:real^2)
      ==> z IN closure (support (+) f (:real^2))
      proof
        ~(wirtinger_dbar f z = vec 0)
        ==> z IN closure (support (+) f (:real^2)) [sufficient5]
        proof
          assume ~(wirtinger_dbar f z = vec 0) [hyp2];
          forall e.
              &0 < e
              ==> (exists y. y IN support (+) f (:real^2) /\ dist (y,z) < e) [sufficient6]
          proof
            let e be real;
            assume &0 < e [hyp3];
            cases;
            suppose exists y. y IN support (+) f (:real^2) /\ dist (z,y) < e [case_hyp];
            qed by ASM_MESON_TAC [DIST_SYM], hyp, hyp2, hyp3, case_hyp;
            suppose ~(exists y. y IN support (+) f (:real^2) /\ dist (z,y) < e) [case_hyp2];
              forall y. dist (y,z) < e ==> f y = vec 0 [fact]
              proof
                let y be real^2;
                assume dist (y,z) < e [hyp5];
                (forall y. f y = vec 0 \/ e <= dist (z,y)) ==> f y = vec 0 [sufficient15] by (DISCH_THEN ((o) MP_TAC (SPEC `y:complex`)) THEN ASM_MESON_TAC [DIST_SYM; REAL_NOT_LE]), hyp, hyp2, hyp3, hyp5;
                ~(exists y. y IN support (+) f (:real^2) /\ dist (z,y) < e)
                ==> f y = vec 0 [sufficient14] by REWRITE_TAC
                  [NOT_EXISTS_THM;
                  DE_MORGAN_THM;
                  IN_SUPPORT;
                  IN_UNIV;
                  NEUTRAL_VECTOR_ADD;
                  REAL_NOT_LT], sufficient15;
              qed by MATCH_MP_TAC, sufficient14, case_hyp2;
              frechet_derivative f (at z) = (\h. vec 0) [fact2]
              proof
                forall x'. dist (x',z) < e ==> vec 0 = f x' [sufficient12]
                proof
                  let x' be real^2;
                  assume dist (x',z) < e [hyp4];
                  f x' = vec 0 [sufficient13] by FIRST_X_ASSUM MATCH_MP_TAC, hyp, hyp2, hyp3, case_hyp2, fact, hyp4;
                qed by CONV_TAC SYM_CONV, hyp, hyp2, hyp3, case_hyp2, fact, hyp4, sufficient13;
                &0 < e /\
                (forall x'. dist (x',z) < e ==> (\x. (vec :num->real^2) 0) x' = f x') /\
                ((\x. (vec :num->real^2) 0) has_derivative (\h. (vec :num->real^2) 0))
                (at z) [sufficient11] by ASM_REWRITE_TAC [HAS_DERIVATIVE_CONST], hyp, hyp2, hyp3, case_hyp2, fact, sufficient12;
                exists f' d.
                    &0 < d /\
                    (forall x'. dist (x',z) < d ==> f' x' = f x') /\
                    (f' has_derivative (\h. vec 0)) (at z) [sufficient10] by MAP_EVERY EXISTS_TAC
                  [`(\x:complex. vec 0):complex->complex`; `e:real`], hyp, hyp2, hyp3, case_hyp2, fact, sufficient11;
                (f has_derivative (\h. vec 0)) (at z) [sufficient9] by MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_AT, sufficient10;
              qed by MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT, sufficient9;
              ~((frechet_derivative f (at z) (Cx (&1)) +
                 ii * frechet_derivative f (at z) ii) /
                Cx (&2) =
                vec 0)
              ==> (exists y. y IN support (+) f (:real^2) /\ dist (y,z) < e) [sufficient8] by (ASM_REWRITE_TAC [COMPLEX_VEC_0; COMPLEX_MUL_RZERO] THEN REWRITE_TAC [COMPLEX_ADD_LID; complex_div; COMPLEX_MUL_LZERO]), hyp, hyp3, case_hyp2, fact, fact2;
              ~(wirtinger_dbar f z = vec 0)
              ==> (exists y. y IN support (+) f (:real^2) /\ dist (y,z) < e) [sufficient7] by REWRITE_TAC [WIRTINGER_DBAR_FRECHET], sufficient8;
            qed by MATCH_MP_TAC, sufficient7, hyp2;
          end;
        qed by REWRITE_TAC [CLOSURE_APPROACHABLE], sufficient6;
      qed by REWRITE_TAC [IN_SUPPORT; IN_UNIV; NEUTRAL_VECTOR_ADD], sufficient5;
    end;
    forall x.
        x IN support (+) (wirtinger_dbar f) (:real^2)
        ==> x IN closure (support (+) f (:real^2)) [sufficient3] by X_GEN_TAC `z:complex`, hyp, sufficient4;
    support (+) (wirtinger_dbar f) (:real^2) SUBSET
    closure (support (+) f (:real^2)) [sufficient2] by REWRITE_TAC [SUBSET], sufficient3;
  qed by ASM_SIMP_TAC [BOUNDED_CLOSURE], hyp, sufficient2;
qed by MATCH_MP_TAC BOUNDED_SUBSET, sufficient;
|miz}));;

(* ========================================================================= *)
(* The Cauchy transform inverts the d-bar operator (Pompeiu formula).        *)
(*                                                                           *)
(* The Cauchy transform of g is Tg(w) = (1/pi) int g(z)/(z-w) dA(z).         *)
(* For f in C^1_c(C), T(dbar f) = -f, or equivalently:                       *)
(*   integral (dbar f)(z) / (z - w) dA(z) = -pi * f(w)                       *)
(*                                                                           *)
(* This is the key identity CAUCHY_TRANSFORM_INVERTS_DBAR below.             *)
(* See Ahlfors, "Complex Analysis" Ch.4 Sec.6; Bonk, lecture notes,          *)
(* Lemma 20.2; Ahlfors QC Ch.5.                                              *)
(*                                                                           *)
(* Proof approach: polar coordinates centered at w, integration by parts.    *)
(* We state the theorem with explicit hypotheses rather than defining        *)
(* the Cauchy transform or C^1_c as HOL Light constants.                     *)
(* ========================================================================= *)

(* ----- Proof sketch for CAUCHY_TRANSFORM_INVERTS_DBAR -----                *)
(*                                                                           *)
(* Let g(r,t) = f(w + r * exp(i*t)). Then:                                   *)
(*   (dbar f)(w + r*exp(it)) = exp(it)/2 * [dg/dr + (i/r)*dg/dt]             *)
(*                                                                           *)
(* The integrand (dbar f)(z) / (z - w) in polar becomes:                     *)
(*   (dbar f)(w + r*exp(it)) * exp(-it)/r * r  [Jacobian = r]                *)
(*   = (dbar f)(w + r*exp(it)) * exp(-it)                                    *)
(*   = (1/2) * [dg/dr + (i/r)*dg/dt]                                         *)
(*                                                                           *)
(* After Fubini (r from 0 to R, t from 0 to 2*pi):                           *)
(*   integral = (1/2) int_0^{2pi} int_0^R dg/dr dr dt                        *)
(*            + (i/2) int_0^R (1/r) int_0^{2pi} dg/dt dt dr                  *)
(*                                                                           *)
(* Radial part: by FTC, int_0^R dg/dr dr = g(R,t) - g(0,t)                   *)
(*   = 0 - f(w) = -f(w) for large R (compact support).                       *)
(*   Hence = (1/2) * 2*pi * (-f(w)) = -pi * f(w).                            *)
(*                                                                           *)
(* Angular part: int_0^{2pi} dg/dt dt = g(r,2pi) - g(r,0) = 0                *)
(*   (periodicity of exp). So this part = 0.                                 *)
(*                                                                           *)
(* Total: -pi * f(w). QED.                                                   *)

(* Sub-lemma: translation reduces to w = 0                                   *)
let CAUCHY_TRANSFORM_DBAR_TRANSLATION = Miz3_inline.prove
 (`!f:complex->complex w.
        integral (:complex) (\z. wirtinger_dbar f z / (z - w)) =
        integral (:complex) (\z. wirtinger_dbar f (w + z) / z)`,
  ("@binding:100/green.ml:312:4:CAUCHY_TRANSFORM_DBAR_TRANSLATION:0", {miz|!f w. (integral (:real^2) (\z. wirtinger_dbar f z / (z - w)) =
integral (:real^2) (\z. wirtinger_dbar f (w + z) / z))
proof
  let f be real^2->real^2;
  let w be real^2;
  integral (IMAGE (\x. w + x) (:real^2))
  (\z. wirtinger_dbar f z / (z - w)) =
  integral (:real^2) (\z. wirtinger_dbar f (w + z) / z) [sufficient2] by REWRITE_TAC [GSYM INTEGRAL_TRANSLATION; VECTOR_ARITH `(w + x) - w:complex = x`];
  IMAGE (\x. w + x) (:real^2) = (:real^2)
  ==> integral (:real^2) (\z. wirtinger_dbar f z / (z - w)) =
      integral (:real^2) (\z. wirtinger_dbar f (w + z) / z) [sufficient] by DISCH_THEN
    (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [SYM th]), sufficient2;
qed by MP_TAC (ISPEC `w:complex` TRANSLATION_UNIV), sufficient;
|miz}));;

(* Helper lemmas for the polar coordinates proof                             *)

let CONTINUOUS_ON_TRANSLATE_UNIV = Miz3_inline.prove
 (`!f:complex->complex a.
        f continuous_on (:complex)
        ==> (\z. f(a + z)) continuous_on (:complex)`,
  ("@binding:100/green.ml:325:4:CONTINUOUS_ON_TRANSLATE_UNIV:0", {miz|!(f:real^2->real^2) a. (f continuous_on (:real^2) ==> (\z. f (a + z)) continuous_on (:real^2))
proof
  let f be real^2->real^2;
  let a be real^2;
  assume f continuous_on (:real^2) [hyp];
  (\z. f (a + z)) = f o (\z. a + z) [first] by REWRITE_TAC [o_DEF];
  f o (\z. a + z) continuous_on (:real^2) [second]
  proof
    (\z. a + z) continuous_on (:real^2) /\
    f continuous_on IMAGE (\z. a + z) (:real^2) [sufficient]
    proof
      thus (\z. a + z) continuous_on (:real^2)
      proof
        (\z. a) continuous_on (:real^2) /\ (\z. z) continuous_on (:real^2) [sufficient3] by REWRITE_TAC [CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      qed by MATCH_MP_TAC CONTINUOUS_ON_ADD, sufficient3;
      thus f continuous_on IMAGE (\z. a + z) (:real^2)
      proof
        IMAGE (\z. a + z) (:real^2) SUBSET (:real^2) [sufficient2] by REWRITE_TAC [SUBSET_UNIV];
      qed by FIRST_X_ASSUM
        ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] CONTINUOUS_ON_SUBSET))), hyp, sufficient2;
    end;
  qed by MATCH_MP_TAC CONTINUOUS_ON_COMPOSE, sufficient;
qed by SUBGOAL_THEN
  `(\z:complex. (f:complex->complex)(a + z)) =
     (f:complex->complex) o (\z:complex. a + z)`
  SUBST1_TAC, hyp, first, second;
|miz}));;

let BOUNDED_SUPPORT_TRANSLATE = Miz3_inline.prove
 (`!f:complex->complex a.
        bounded (support (+) f (:complex))
        ==> bounded (support (+) (\z. f(a + z)) (:complex))`,
  ("@binding:100/green.ml:340:4:BOUNDED_SUPPORT_TRANSLATE:0", {miz|!(f:real^2->real^2) a. (bounded (support (+) f (:real^2))
==> bounded (support (+) (\z. f (a + z)) (:real^2)))
proof
  let f be real^2->real^2;
  let a be real^2;
  assume bounded (support (+) f (:real^2)) [hyp];
  support (+) (\z. f (a + z)) (:real^2) SUBSET
  IMAGE (\z. --a + z) (support (+) f (:real^2)) [fact]
  proof
    now [sufficient3]
      let z be real^2;
      thus ~(f (a + z) = neutral (+))
      ==> (exists x'. z = --a + x' /\ ~(f x' = neutral (+)))
      proof
        assume ~(f (a + z) = neutral (+)) [hyp2];
        take a + z;
      qed by ASM_REWRITE_TAC
        [VECTOR_ARITH `--a + a + z:complex = z`; NEUTRAL_VECTOR_ADD], hyp2;
    end;
    forall x.
        ~(f (a + x) = neutral (+))
        ==> (exists x'. x = --a + x' /\ ~(f x' = neutral (+))) [sufficient2] by X_GEN_TAC `z:complex`, hyp, sufficient3;
  qed by REWRITE_TAC [SUBSET; IN_SUPPORT; IN_UNIV; IN_IMAGE], sufficient2;
  exists t. bounded t /\ support (+) (\z. f (a + z)) (:real^2) SUBSET t [sufficient]
  proof
    take IMAGE (\z. --a + z) (support (+) f (:real^2));
  qed by ASM_SIMP_TAC [BOUNDED_TRANSLATION], hyp, fact;
qed by MATCH_MP_TAC BOUNDED_SUBSET, sufficient;
|miz}));;

let POLAR_SIMPLIFY = Miz3_inline.prove
 (`!g:complex (r:real^1) (e:complex).
        &0 < drop r /\ ~(e = Cx(&0))
        ==> drop r % (g / (Cx(drop r) * e)) = g * inv e`,
  ("@binding:100/green.ml:362:4:POLAR_SIMPLIFY:0", {miz|forall g r e.
    &0 < drop r /\ ~(e = Cx (&0))
    ==> drop r % g / (Cx (drop r) * e) = g * inv e
proof
  let g be real^2;
  let r be real^1;
  let e be real^2;
  assume &0 < drop r /\ ~(e = Cx (&0)) [hyp];
  ~(Cx (drop r) = Cx (&0)) [fact] by (REWRITE_TAC [CX_INJ] THEN ASM_REAL_ARITH_TAC), hyp;
  Cx (drop r) * g * inv (Cx (drop r)) * inv e =
  (Cx (drop r) * inv (Cx (drop r))) * g * inv e [first] by SIMPLE_COMPLEX_ARITH_TAC, hyp, fact;
  (Cx (drop r) * inv (Cx (drop r))) * g * inv e = g * inv e [second] by ASM_SIMP_TAC [COMPLEX_MUL_RINV; COMPLEX_MUL_LID], fact;
  Cx (drop r) * g * inv (Cx (drop r)) * inv e = g * inv e [sufficient2] by SUBGOAL_THEN
    `Cx(drop r) * (g * (inv(Cx(drop r)) * inv e)) =
                  (Cx(drop r) * inv(Cx(drop r))) * (g * inv e)`
    SUBST1_TAC, hyp, fact, first, second;
  Cx (drop r) * g / (Cx (drop r) * e) = g * inv e [sufficient] by REWRITE_TAC [complex_div; COMPLEX_INV_MUL], sufficient2;
qed by REWRITE_TAC [COMPLEX_CMUL], sufficient;
|miz}));;

let INV_CEXP_II = Miz3_inline.prove
 (`!t. inv(cexp(ii * Cx t)) = cnj(cexp(ii * Cx t))`,
  ("@binding:100/green.ml:376:4:INV_CEXP_II:0", {miz|forall t. inv (cexp (ii * Cx t)) = cnj (cexp (ii * Cx t))
proof
  let t be real;
  cnj (ii * Cx t) = --(ii * Cx t) [sufficient4] by (REWRITE_TAC [cnj; ii; CX_DEF; complex_mul; complex_neg; RE; IM; COMPLEX_EQ] THEN REAL_ARITH_TAC);
  cexp (cnj (ii * Cx t)) = cexp (--(ii * Cx t)) [sufficient3] by AP_TERM_TAC, sufficient4;
  cexp (cnj (ii * Cx t)) = inv (cexp (ii * Cx t)) [sufficient2] by REWRITE_TAC [GSYM CEXP_NEG], sufficient3;
  inv (cexp (ii * Cx t)) = cexp (cnj (ii * Cx t)) [sufficient] by CONV_TAC SYM_CONV, sufficient2;
qed by REWRITE_TAC [CNJ_CEXP], sufficient;
|miz}));;

let POLAR_CEXP_SIMPLIFY = Miz3_inline.prove
 (`!g:complex (r:real^1) t.
        &0 < drop r
        ==> drop r % (g / (Cx(drop r) * cexp(ii * Cx(drop t)))) =
            g * cnj(cexp(ii * Cx(drop t)))`,
  ("@binding:100/green.ml:385:4:POLAR_CEXP_SIMPLIFY:0", {miz|forall g r t.
    &0 < drop r
    ==> drop r % g / (Cx (drop r) * cexp (ii * Cx (drop t))) =
        g * cnj (cexp (ii * Cx (drop t)))
proof
  let g be real^2;
  let r t be real^1;
  assume &0 < drop r [hyp];
  ~(cexp (ii * Cx (drop t)) = Cx (&0)) [fact] by REWRITE_TAC [CEXP_NZ];
qed by (ASM_SIMP_TAC [POLAR_SIMPLIFY] THEN REWRITE_TAC [INV_CEXP_II]), hyp, fact;
|miz}));;

let WIRTINGER_DBAR_FRECHET_POLAR = Miz3_inline.prove
 (`!f:complex->complex z e.
        f differentiable at z
        ==> frechet_derivative f (at z) e +
            ii * frechet_derivative f (at z) (ii * e) =
            Cx(&2) * wirtinger_dbar f z * cnj e`,
  ("@binding:100/green.ml:396:4:WIRTINGER_DBAR_FRECHET_POLAR:0", {miz|forall f z e.
    f differentiable at z
    ==> frechet_derivative f (at z) e +
        ii * frechet_derivative f (at z) (ii * e) =
        Cx (&2) * wirtinger_dbar f z * cnj e
proof
  let f be real^2->real^2;
  let z e be real^2;
  assume f differentiable at z [hyp];
  exists f'. (f has_derivative f') (at z) [fact] by REWRITE_RULE [differentiable], hyp;
  (exists f'. (f has_derivative f') (at z))
  ==> frechet_derivative f (at z) e +
      ii * frechet_derivative f (at z) (ii * e) =
      Cx (&2) * wirtinger_dbar f z * cnj e [sufficient]
  proof
    assume exists f'. (f has_derivative f') (at z) [given];
    consider f' such that (f has_derivative f') (at z) [given_fact] by MESON_TAC, given;
    (forall h. f' h = wirtinger_dz f z * h + wirtinger_dbar f z * cnj h)
    ==> frechet_derivative f (at z) e +
        ii * frechet_derivative f (at z) (ii * e) =
        Cx (&2) * wirtinger_dbar f z * cnj e [sufficient3]
    proof
      assume forall h. f' h = wirtinger_dz f z * h + wirtinger_dbar f z * cnj h [hyp2];
      f' = frechet_derivative f (at z) [first] by MATCH_MP_TAC FRECHET_DERIVATIVE_AT, given_fact;
      now [second]
        assume (f has_derivative frechet_derivative f (at z)) (at z) [hyp3];
        assume forall h.
            frechet_derivative f (at z) h =
            wirtinger_dz f z * h + wirtinger_dbar f z * cnj h [hyp4];
        thus frechet_derivative f (at z) e +
        ii * frechet_derivative f (at z) (ii * e) =
        Cx (&2) * wirtinger_dbar f z * cnj e by (ASM_REWRITE_TAC [CNJ_MUL; CNJ_II] THEN CONV_TAC COMPLEX_RING), hyp3, hyp4;
      end;
    qed by SUBGOAL_THEN
      `f' = frechet_derivative (f:complex->complex) (at z)`
      SUBST_ALL_TAC, given_fact, hyp2, first, second;
    ((f has_derivative f') (at z)
     ==> (forall h.
              f' h = wirtinger_dz f z * h + wirtinger_dbar f z * cnj h))
    ==> frechet_derivative f (at z) e +
        ii * frechet_derivative f (at z) (ii * e) =
        Cx (&2) * wirtinger_dbar f z * cnj e [sufficient2] by ASM_REWRITE_TAC [], given_fact, sufficient3;
  qed by MP_TAC
    (ISPECL
       [`f:complex->complex`;
       `f':complex->complex`;
       `z:complex`] FRECHET_WIRTINGER), given_fact, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

let CEXP_2PII = Miz3_inline.prove
 (`cexp(ii * Cx(&2 * pi)) = Cx(&1)`,
  ("@binding:100/green.ml:415:4:CEXP_2PII:0", {miz|cexp (ii * Cx (&2 * pi)) = Cx (&1) by (MP_TAC (SPEC `&1` CEXP_INTEGER_2PI) THEN REWRITE_TAC [INTEGER_CLOSED; REAL_MUL_LID; COMPLEX_MUL_SYM]);
|miz}));;

let CEXP_0II = Miz3_inline.prove
 (`cexp(ii * Cx(&0)) = Cx(&1)`,
  ("@binding:100/green.ml:420:4:CEXP_0II:0", {miz|cexp (ii * Cx (&0)) = Cx (&1) by REWRITE_TAC [COMPLEX_MUL_RZERO; CEXP_0];
|miz}));;

(* ========================================================================= *)
(* Absolutely integrable cpow.                                               *)
(* Uses polar Fubini to show (z - w) cpow p is integrable on bounded sets    *)
(* for Re p > -2.                                                            *)
(* ========================================================================= *)

let NORM_CPOW_COMPLEX = Miz3_inline.prove
 (`!w z. real z
         ==> norm(w cpow z) =
             if w = Cx(&0) /\ z = Cx(&0) then &0 else norm(w) rpow (Re z)`,
  ("@binding:100/green.ml:430:4:NORM_CPOW_COMPLEX:0", {miz|forall w z.
    real z
    ==> norm (w cpow z) =
        (if w = Cx (&0) /\ z = Cx (&0) then &0 else norm w rpow Re z)
proof
  let w be real^2;
  now [sufficient2]
    let r be real;
    thus norm (w cpow Cx r) =
    (if w = Cx (&0) /\ r = &0 then &0 else norm w rpow r)
    proof
      norm (if w = Cx (&0) then Cx (&0) else cexp (Cx r * clog w)) =
      (if w = Cx (&0) /\ r = &0 then &0 else norm w rpow r) [sufficient3]
      proof
        cases;
        suppose w = Cx (&0) [case_hyp];
        qed by ASM_SIMP_TAC [COMPLEX_NORM_0; RPOW_ZERO; COND_ID], case_hyp;
        suppose ~(w = Cx (&0)) [case_hyp2];
          norm (cexp (Cx r * clog w)) = norm w rpow r [sufficient4] by (ASM_SIMP_TAC [NORM_CEXP; RE_MUL_CX; RE_CLOG] THEN ASM_REWRITE_TAC [rpow; NORM_POS_LT; NORM_EQ_0; COMPLEX_VEC_0]), case_hyp2;
        qed by ASM_SIMP_TAC [COMPLEX_NORM_0; RPOW_ZERO; COND_ID], case_hyp2, sufficient4;
      end;
    qed by REWRITE_TAC [cpow], sufficient3;
  end;
  forall x.
      norm (w cpow Cx x) =
      (if w = Cx (&0) /\ x = &0 then &0 else norm w rpow x) [sufficient] by X_GEN_TAC `r:real`, sufficient2;
qed by REWRITE_TAC [FORALL_REAL; RE_CX; CX_INJ], sufficient;
|miz}));;

let ABSOLUTELY_INTEGRABLE_CPOW = Miz3_inline.prove
 (`!s p w.
        bounded s /\ measurable s /\ real p /\ --(&2) < Re p
        ==> (\z. (z - w) cpow p) absolutely_integrable_on s`,
  ("@binding:100/green.ml:441:4:ABSOLUTELY_INTEGRABLE_CPOW:0", {miz|forall s p w.
    bounded s /\ measurable s /\ real p /\ -- &2 < Re p
    ==> (\z. (z - w) cpow p) absolutely_integrable_on s
proof
  forall s.
      bounded s
      ==> measurable s
      ==> (forall x.
               -- &2 < Re (Cx x)
               ==> (forall w.
                        (\z. (z - w) cpow Cx x) absolutely_integrable_on
                        s)) [sufficient]
  proof
    let s be real^2->bool;
    assume bounded s [hyp];
    assume measurable s [hyp2];
    now [sufficient2]
      let p be real;
      thus -- &2 < Re (Cx p)
      ==> (forall w. (\z. (z - w) cpow Cx p) absolutely_integrable_on s)
      proof
        -- &2 < p
        ==> (forall w. (\z. (z - w) cpow Cx p) absolutely_integrable_on s) [sufficient3]
        proof
          assume -- &2 < p [hyp3];
          let w be real^2;
          now [sufficient5]
            let r be real;
            assume &0 < r [hyp4];
            assume s SUBSET cball (w,r) [hyp5];
            thus (\z. (z - w) cpow Cx p) absolutely_integrable_on s
            proof
              exists s'.
                  (\z. (z - w) cpow Cx p) absolutely_integrable_on s' /\
                  s SUBSET s' /\
                  lebesgue_measurable s [sufficient6]
              proof
                take cball (w,r);
                (\x. lift (if x = Cx (&0) /\ p = &0 then &0 else norm x rpow p)) integrable_on
                cball (Cx (&0),r) [sufficient14]
                proof
                  cases;
                  suppose p = &0 [case_hyp];
                    (vec :num->real^1) 1 = (vec :num->real^1) 0 \/
                    measurable {x | x IN cball (Cx (&0),r) /\ ~(x = Cx (&0))} [sufficient18] by REWRITE_TAC [SET_RULE `{x | x IN s /\ ~(x = a)} = s DELETE a`; MEASURABLE_DELETE; MEASURABLE_CBALL];
                    (\x. (vec :num->real^1) 0) integrable_on
                    {x | x IN cball (Cx (&0),r) /\ x = Cx (&0)} /\
                    (\x. (vec :num->real^1) 1) integrable_on
                    {x | x IN cball (Cx (&0),r) /\ ~(x = Cx (&0))} [sufficient17] by REWRITE_TAC [INTEGRABLE_ON_CONST], sufficient18;
                    (\x.
                         if x = Cx (&0) then (vec :num->real^1) 0 else (vec :num->real^1) 1) integrable_on
                    cball (Cx (&0),r) [sufficient16] by MATCH_MP_TAC INTEGRABLE_CASES, sufficient17;
                    (\x. lift (if x = Cx (&0) then &0 else norm x rpow &0)) integrable_on
                    cball (Cx (&0),r) [sufficient15] by REWRITE_TAC [RPOW_0; COND_RAND; LIFT_NUM], sufficient16;
                  qed by ASM_REWRITE_TAC [], hyp3, hyp4, case_hyp, sufficient15;
                  suppose ~(p = &0) [case_hyp2];
                    (\x.
                         if x IN cball (Cx (&0),r)
                         then (\x. lift (norm x rpow p)) x
                         else vec 0) measurable_on
                    (:real^2) [first]
                    proof
                      exists m.
                          (\x. lift (norm x rpow p)) continuous_on (:real^2) DIFF m /\
                          lebesgue_measurable (:real^2) /\
                          negligible m [sufficient26]
                      proof
                        take {Cx (&0)};
                        (\x. lift ((norm :real^2->real) x rpow p)) =
                        (lift o (\x. x rpow p) o drop) o lift o (norm :real^2->real) [first2] by REWRITE_TAC [o_DEF; LIFT_DROP];
                        (lift o (\x. x rpow p) o drop) o lift o norm continuous_on
                        (:real^2) DIFF {Cx (&0)} [second]
                        proof
                          IMAGE norm ((:real^2) DIFF {Cx (&0)}) SUBSET (:real) DELETE &0 [sufficient34] by REWRITE_TAC
                            [SUBSET;
                            FORALL_IN_IMAGE;
                            IN_DIFF;
                            IN_SING;
                            IN_UNIV;
                            IN_DELETE;
                            COMPLEX_NORM_ZERO];
                          IMAGE lift (IMAGE norm ((:real^2) DIFF {Cx (&0)})) SUBSET
                          IMAGE lift ((:real) DELETE &0) [sufficient33] by MATCH_MP_TAC IMAGE_SUBSET, sufficient34;
                          IMAGE (lift o norm) ((:real^2) DIFF {Cx (&0)}) SUBSET
                          IMAGE lift ((:real) DELETE &0) [sufficient32] by REWRITE_TAC [IMAGE_o], sufficient33;
                          lift o (\x. x rpow p) o drop continuous_on
                          IMAGE lift ((:real) DELETE &0)
                          ==> lift o (\x. x rpow p) o drop continuous_on
                              IMAGE (lift o norm) ((:real^2) DIFF {Cx (&0)}) [sufficient31] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CONTINUOUS_ON_SUBSET), sufficient32;
                          ((&0 IN (:real) DELETE &0 ==> &0 <= p)
                           ==> (\x. x rpow p) real_continuous_on (:real) DELETE &0)
                          ==> lift o (\x. x rpow p) o drop continuous_on
                              IMAGE (lift o norm) ((:real^2) DIFF {Cx (&0)}) [sufficient30] by REWRITE_TAC [IN_DELETE; REAL_CONTINUOUS_ON], sufficient31;
                          lift o (\x. x rpow p) o drop continuous_on
                          IMAGE (lift o norm) ((:real^2) DIFF {Cx (&0)}) [sufficient29] by MP_TAC
                            (SPECL [`(:real) DELETE (&0)`; `p:real`]
                               REAL_CONTINUOUS_ON_RPOW), hyp3, hyp4, case_hyp2, sufficient30;
                          lift o norm continuous_on (:real^2) DIFF {Cx (&0)} /\
                          lift o (\x. x rpow p) o drop continuous_on
                          IMAGE (lift o norm) ((:real^2) DIFF {Cx (&0)}) [sufficient28] by REWRITE_TAC [CONTINUOUS_ON_LIFT_NORM], sufficient29;
                        qed by MATCH_MP_TAC CONTINUOUS_ON_COMPOSE, sufficient28;
                        (\x. lift (norm x rpow p)) continuous_on (:real^2) DIFF {Cx (&0)} [sufficient27] by SUBGOAL_THEN
                          `(\x:complex. lift(norm x rpow p)) =
                              (lift o (\x. x rpow p) o drop) o lift o norm`
                          SUBST1_TAC, hyp3, hyp4, case_hyp2, first2, second;
                      qed by REWRITE_TAC [LEBESGUE_MEASURABLE_UNIV; NEGLIGIBLE_SING], sufficient27;
                      (\x. lift (norm x rpow p)) measurable_on (:real^2) [sufficient25] by MATCH_MP_TAC CONTINUOUS_AE_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET, sufficient26;
                      lebesgue_measurable (cball (Cx (&0),r)) /\
                      (\x. lift (norm x rpow p)) measurable_on (:real^2) [sufficient24] by REWRITE_TAC [LEBESGUE_MEASURABLE_CBALL], sufficient25;
                      lebesgue_measurable {x | x IN cball (Cx (&0),r)} /\
                      (\x. lift (norm x rpow p)) measurable_on (:real^2) /\
                      (\x. (vec :num->real^1) 0) measurable_on (:real^2) [sufficient23] by REWRITE_TAC [IN_GSPEC; MEASURABLE_ON_CONST], sufficient24;
                    qed by MATCH_MP_TAC MEASURABLE_ON_CASES, sufficient23;
                    ((\x.
                          if x IN cball (Cx (&0),r)
                          then (\x. lift (norm x rpow p)) x
                          else vec 0) absolutely_integrable_on
                     (:real^2) <=>
                     negligible
                     {r' | &0 <= drop r' /\
                           ~((\t.
                                  drop r' %
                                  (\x.
                                       if x IN cball (Cx (&0),r)
                                       then (\x. lift (norm x rpow p)) x
                                       else vec 0)
                                  (Cx (drop r') * cexp (ii * Cx (drop t)))) absolutely_integrable_on
                             interval [vec 0,lift (&2 * pi)])} /\
                     (\r'.
                          integral (interval [vec 0,lift (&2 * pi)])
                          (\t.
                               drop r' %
                               lift
                               (norm
                               ((\x.
                                     if x IN cball (Cx (&0),r)
                                     then (\x. lift (norm x rpow p)) x
                                     else vec 0)
                               (Cx (drop r') * cexp (ii * Cx (drop t))))))) integrable_on
                     {r | &0 <= drop r})
                    ==> (\x.
                             if x IN cball (Cx (&0),r)
                             then (\x. lift (norm x rpow p)) x
                             else vec 0) absolutely_integrable_on
                        (:real^2) [second2]
                    proof
                      ({x | &0 <= drop x /\ drop x <= r} = interval [vec 0,lift r]) [first3] by REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP; DROP_VEC];
                      ((\r. lift (drop r * abs (drop r) rpow p)) integrable_on
                      interval [vec 0,lift r]) [second3]
                      proof
                        cases;
                        suppose interval [vec 0,lift r] = {} [case_hyp3];
                        qed by ASM_REWRITE_TAC [INTEGRABLE_ON_EMPTY], case_hyp3;
                        suppose ~(interval [vec 0,lift r] = {}) [case_hyp4];
                          now [sufficient49]
                            assume &0 <= r [hyp6];
                            thus ((\r. lift (drop r * abs (drop r) rpow p)) integrable_on
                            interval [vec 0,lift r])
                            proof
                              (\x. inv (p + &2) * x rpow (p + &2)) real_continuous_on
                              real_interval [&0,r] /\
                              (forall x.
                                   x IN real_interval (&0,r)
                                   ==> ((\x. inv (p + &2) * x rpow (p + &2)) has_real_derivative
                                        x rpow (p + &1))
                                       (atreal x)) [first4]
                              proof
                                thus ((\x. inv (p + &2) * x rpow (p + &2)) real_continuous_on
                                real_interval [&0,r])
                                proof
                                  &0 IN real_interval [&0,r] ==> &0 <= p + &2 [sufficient57] by ASM_REAL_ARITH_TAC, hyp3;
                                  ((\x. x rpow (p + &2)) real_continuous_on real_interval [&0,r]) [sufficient56] by MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW, sufficient57;
                                qed by MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL, sufficient56;
                                thus forall x.
                                    x IN real_interval (&0,r)
                                    ==> ((\x. inv (p + &2) * x rpow (p + &2)) has_real_derivative
                                         x rpow (p + &1))
                                        (atreal x)
                                proof
                                  forall x.
                                      &0 < x /\ x < r
                                      ==> ((\x. inv (p + &2) * x rpow (p + &2)) has_real_derivative
                                           x rpow (p + &1))
                                          (atreal x) [sufficient52]
                                  proof
                                    let x be real;
                                    assume &0 < x /\ x < r [hyp7];
                                    -- &2 < p
                                    ==> inv (p + &2) * &1 * (p + &2) * x rpow (p + &1) = x rpow (p + &1) [sufficient55] by CONV_TAC REAL_FIELD, hyp4, case_hyp2, hyp6, hyp7;
                                    inv (p + &2) * &1 * (p + &2) * x rpow (p + &1) = x rpow (p + &1) [sufficient54] by MATCH_MP_TAC, sufficient55, hyp3;
                                    &0 < x /\
                                    inv (p + &2) * &1 * (p + &2) * x rpow ((p + &2) - &1) = x rpow (p + &1) [sufficient53] by ASM_REWRITE_TAC [REAL_ARITH `(p + &2) - &1:real = p + &1`], hyp3, hyp4, case_hyp2, hyp6, hyp7, sufficient54;
                                  qed by REAL_DIFF_TAC, hyp3, hyp4, case_hyp2, hyp6, hyp7, sufficient53;
                                qed by REWRITE_TAC [IN_REAL_INTERVAL], sufficient52;
                              end;
                              (((\x. x rpow (p + &1)) has_real_integral
                               inv (p + &2) * r rpow (p + &2) - inv (p + &2) * &0 rpow (p + &2))
                              (real_interval [&0,r])
                              ==> (\r. lift (drop r * abs (drop r) rpow p)) integrable_on
                                  interval [vec 0,lift r]) [second4]
                              proof
                                exists s.
                                    negligible s /\
                                    (forall x.
                                         x IN interval [vec 0,lift r] DIFF s
                                         ==> (\r. lift (drop r * abs (drop r) rpow p)) x =
                                             (lift o (\x. x rpow (p + &1)) o drop) x) [sufficient60]
                                proof
                                  take {(vec :num->real^1) 0};
                                  forall x.
                                      (&0 <= drop x /\ drop x <= r) /\ ~(drop x = &0)
                                      ==> drop x * abs (drop x) rpow p = drop x rpow (p + &1) [sufficient62] by (ASM_SIMP_TAC [real_abs; RPOW_ADD_ALT; RPOW_POW; REAL_POW_1] THEN REAL_ARITH_TAC), hyp3, hyp4, case_hyp2, hyp6;
                                  forall x.
                                      x IN interval [vec 0,lift r] /\ ~(drop x = drop (vec 0))
                                      ==> drop (lift (drop x * abs (drop x) rpow p)) =
                                          drop ((lift o (\x. x rpow (p + &1)) o drop) x) [sufficient61] by REWRITE_TAC [IN_INTERVAL_1; DROP_VEC; LIFT_DROP; o_THM], sufficient62;
                                qed by REWRITE_TAC [NEGLIGIBLE_SING; IN_SING; IN_DIFF; GSYM DROP_EQ], sufficient61;
                                (lift o (\x. x rpow (p + &1)) o drop integrable_on
                                interval [vec 0,lift r]
                                ==> (\r. lift (drop r * abs (drop r) rpow p)) integrable_on
                                    interval [vec 0,lift r]) [sufficient59] by MATCH_MP_TAC INTEGRABLE_SPIKE, sufficient60;
                                ((\x. x rpow (p + &1)) real_integrable_on real_interval [&0,r]
                                ==> (\r. lift (drop r * abs (drop r) rpow p)) integrable_on
                                    interval [vec 0,lift r]) [sufficient58] by REWRITE_TAC [REAL_INTEGRABLE_ON; IMAGE_LIFT_REAL_INTERVAL; LIFT_NUM], sufficient59;
                              qed by DISCH_THEN ((o) MP_TAC (MATCH_MP HAS_REAL_INTEGRAL_INTEGRABLE)), hyp3, hyp4, case_hyp2, hyp6, sufficient58;
                              (((\x. inv (p + &2) * x rpow (p + &2)) real_continuous_on
                               real_interval [&0,r] /\
                               (forall x.
                                    x IN real_interval (&0,r)
                                    ==> ((\x. inv (p + &2) * x rpow (p + &2)) has_real_derivative
                                         x rpow (p + &1))
                                        (atreal x))
                               ==> ((\x. x rpow (p + &1)) has_real_integral
                                    inv (p + &2) * r rpow (p + &2) - inv (p + &2) * &0 rpow (p + &2))
                                   (real_interval [&0,r]))
                              ==> (\r. lift (drop r * abs (drop r) rpow p)) integrable_on
                                  interval [vec 0,lift r]) [sufficient51] by ANTS_TAC, hyp3, hyp4, case_hyp2, hyp6, first4, second4;
                              ((&0 <= r /\
                               (\x. inv (p + &2) * x rpow (p + &2)) real_continuous_on
                               real_interval [&0,r] /\
                               (forall x.
                                    x IN real_interval (&0,r)
                                    ==> ((\x. inv (p + &2) * x rpow (p + &2)) has_real_derivative
                                         (\x. x rpow (p + &1)) x)
                                        (atreal x))
                               ==> ((\x. x rpow (p + &1)) has_real_integral
                                    (\x. inv (p + &2) * x rpow (p + &2)) r -
                                    (\x. inv (p + &2) * x rpow (p + &2)) (&0))
                                   (real_interval [&0,r]))
                              ==> (\r. lift (drop r * abs (drop r) rpow p)) integrable_on
                                  interval [vec 0,lift r]) [sufficient50] by ASM_REWRITE_TAC [], hyp3, hyp4, case_hyp2, hyp6, sufficient51;
                            qed by MP_TAC
                              (SPECL
                                 [`\x. inv(p + &2) * x rpow (p + &2)`;
                                 `\x. x rpow (p + &1)`;
                                 `&0:real`;
                                 `r:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR), hyp3, hyp4, case_hyp2, hyp6, sufficient50;
                          end;
                        qed by RULE_ASSUM_TAC (REWRITE_RULE [INTERVAL_NE_EMPTY_1; DROP_VEC; LIFT_DROP]), hyp3, hyp4, case_hyp2, case_hyp4, sufficient49;
                      end;
                      (\r. lift (drop r * abs (drop r) rpow p)) integrable_on
                      {r' | &0 <= drop r' /\ drop r' <= r} [sufficient48] by SUBGOAL_THEN
                        `{x | &0 <= drop x /\ drop x <= r} = interval[vec 0,lift r]`
                        SUBST1_TAC, hyp3, hyp4, case_hyp2, first3, second3;
                      (\r. lift (drop r * abs (drop r) rpow p)) integrable_on
                      {r' | &0 <= drop r' /\ abs (drop r') <= r} [sufficient47] by REWRITE_TAC
                        [REAL_ARITH `&0 <= x /\ abs x <= a <=> &0 <= x /\ x <= a`], sufficient48;
                      (\r. lift (drop r * abs (drop r) rpow p)) integrable_on
                      (\r'. abs (drop r') <= r) INTER {r | &0 <= drop r} [sufficient46] by REWRITE_TAC
                        [SET_RULE `(\x. P x) INTER {x | Q x} = {x | Q x /\ P x}`], sufficient47;
                      (\r.
                           content (interval [vec 0,lift (&2 * pi)]) %
                           lift (drop r * abs (drop r) rpow p)) integrable_on
                      (\r'. abs (drop r') <= r) INTER {r | &0 <= drop r} [sufficient45] by MATCH_MP_TAC INTEGRABLE_CMUL, sufficient46;
                      (\r'.
                           if abs (drop r') <= r
                           then content (interval [vec 0,lift (&2 * pi)]) %
                                lift (drop r' * abs (drop r') rpow p)
                           else vec 0) integrable_on
                      {r | &0 <= drop r} [sufficient44] by REWRITE_TAC [REWRITE_RULE [IN] INTEGRABLE_RESTRICT_INTER], sufficient45;
                      (\r'.
                           if abs (drop r') <= r
                           then content (interval [vec 0,lift (&2 * pi)]) %
                                lift (drop r' * abs (drop r') rpow p)
                           else content (interval [vec 0,lift (&2 * pi)]) % vec 0) integrable_on
                      {r | &0 <= drop r} [sufficient43] by REWRITE_TAC [VECTOR_MUL_RZERO], sufficient44;
                      negligible {(r :real^1) | false} /\
                      (\r'.
                           content (interval [vec 0,lift (&2 * pi)]) %
                           (if abs (drop r') <= r
                            then lift (drop r' * abs (drop r') rpow p)
                            else vec 0)) integrable_on
                      {(r :real^1) | &0 <= drop (r :real^1)} [sufficient42] by REWRITE_TAC [EMPTY_GSPEC; NEGLIGIBLE_EMPTY; COND_RAND], sufficient43;
                      negligible
                      {r' | &0 <= drop r' /\
                            ~((\t.
                                   if abs (drop r') <= r
                                   then lift (drop r' * abs (drop r') rpow p)
                                   else vec 0) absolutely_integrable_on
                              interval [vec 0,lift (&2 * pi)])} /\
                      (\r'.
                           integral (interval [vec 0,lift (&2 * pi)])
                           (\t.
                                if abs (drop r') <= r
                                then lift (drop r' * abs (drop r') rpow p)
                                else vec 0)) integrable_on
                      {r | &0 <= drop r} [sufficient41] by REWRITE_TAC [ABSOLUTELY_INTEGRABLE_CONST; INTEGRAL_CONST], sufficient42;
                      negligible
                      {r' | &0 <= drop r' /\
                            ~((\t.
                                   if norm (Cx (drop r')) <= r
                                   then lift (drop r' * norm (Cx (drop r')) rpow p)
                                   else vec 0) absolutely_integrable_on
                              interval [vec 0,lift (&2 * pi)])} /\
                      (\r'.
                           integral (interval [vec 0,lift (&2 * pi)])
                           (\t.
                                if norm (Cx (drop r')) <= r
                                then lift (drop r' * abs (norm (Cx (drop r')) rpow p))
                                else vec 0)) integrable_on
                      {r | &0 <= drop r} [sufficient40] by REWRITE_TAC [COMPLEX_NORM_CX; REAL_ABS_RPOW; REAL_ABS_ABS], sufficient41;
                      negligible
                      {r' | &0 <= drop r' /\
                            ~((\t.
                                   if norm (Cx (drop r')) <= r
                                   then drop r' % lift (norm (Cx (drop r')) rpow p)
                                   else vec 0) absolutely_integrable_on
                              interval [vec 0,lift (&2 * pi)])} /\
                      (\r'.
                           integral (interval [vec 0,lift (&2 * pi)])
                           (\t.
                                if norm (Cx (drop r')) <= r
                                then drop r' %
                                     lift (norm (lift (norm (Cx (drop r')) rpow p)))
                                else vec 0)) integrable_on
                      {r | &0 <= drop r} [sufficient39] by REWRITE_TAC [NORM_LIFT; REAL_ABS_NORM; GSYM LIFT_CMUL], sufficient40;
                      negligible
                      {r' | &0 <= drop r' /\
                            ~((\t.
                                   if norm (Cx (drop r')) <= r
                                   then drop r' % lift (norm (Cx (drop r')) rpow p)
                                   else drop r' % (vec 0 :real^1)) absolutely_integrable_on
                              interval [(vec 0 :real^1),lift (&2 * pi)])} /\
                      (\r'.
                           integral (interval [(vec 0 :real^1),lift (&2 * pi)])
                           (\t.
                                if norm (Cx (drop r')) <= r
                                then drop r' %
                                     lift (norm (lift (norm (Cx (drop r')) rpow p)))
                                else drop r' % lift (norm (vec 0 :real^1)))) integrable_on
                      {r | &0 <= drop r} [sufficient38] by REWRITE_TAC [NORM_0; LIFT_NUM; VECTOR_MUL_RZERO], sufficient39;
                      negligible
                      {r' | &0 <= drop r' /\
                            ~((\t.
                                   if norm (Cx (drop r') * cexp (ii * Cx (drop t))) <= r
                                   then drop r' %
                                        lift
                                        (norm (Cx (drop r') * cexp (ii * Cx (drop t))) rpow
                                         p)
                                   else drop r' % (vec 0 :real^1)) absolutely_integrable_on
                              interval [(vec 0 :real^1),lift (&2 * pi)])} /\
                      (\r'.
                           integral (interval [(vec 0 :real^1),lift (&2 * pi)])
                           (\t.
                                if norm (Cx (drop r') * cexp (ii * Cx (drop t))) <= r
                                then drop r' %
                                     lift
                                     (norm
                                     (lift
                                     (norm (Cx (drop r') * cexp (ii * Cx (drop t))) rpow p)))
                                else drop r' % lift (norm (vec 0 :real^1)))) integrable_on
                      {r | &0 <= drop r} [sufficient37] by REWRITE_TAC [COMPLEX_NORM_MUL; NORM_CEXP_II; REAL_MUL_RID], sufficient38;
                      negligible
                      {r' | &0 <= drop r' /\
                            ~((\t.
                                   if Cx (drop r') * cexp (ii * Cx (drop t)) IN
                                      cball (Cx (&0),r)
                                   then drop r' %
                                        lift
                                        (norm (Cx (drop r') * cexp (ii * Cx (drop t))) rpow
                                         p)
                                   else drop r' % (vec 0 :real^1)) absolutely_integrable_on
                              interval [(vec 0 :real^1),lift (&2 * pi)])} /\
                      (\r'.
                           integral (interval [(vec 0 :real^1),lift (&2 * pi)])
                           (\t.
                                if Cx (drop r') * cexp (ii * Cx (drop t)) IN
                                   cball (Cx (&0),r)
                                then drop r' %
                                     lift
                                     (norm
                                     (lift
                                     (norm (Cx (drop r') * cexp (ii * Cx (drop t))) rpow p)))
                                else drop r' % lift (norm (vec 0 :real^1)))) integrable_on
                      {r | &0 <= drop r} [sufficient36] by REWRITE_TAC [IN_CBALL_0; GSYM COMPLEX_VEC_0], sufficient37;
                      negligible
                      {r' | &0 <= drop r' /\
                            ~((\t.
                                   drop r' %
                                   (\x.
                                        if x IN cball (Cx (&0),r)
                                        then (\x. lift (norm x rpow p)) x
                                        else vec 0)
                                   (Cx (drop r') * cexp (ii * Cx (drop t)))) absolutely_integrable_on
                              interval [vec 0,lift (&2 * pi)])} /\
                      (\r'.
                           integral (interval [vec 0,lift (&2 * pi)])
                           (\t.
                                drop r' %
                                lift
                                (norm
                                ((\x.
                                      if x IN cball (Cx (&0),r)
                                      then (\x. lift (norm x rpow p)) x
                                      else vec 0)
                                (Cx (drop r') * cexp (ii * Cx (drop t))))))) integrable_on
                      {r | &0 <= drop r} [sufficient35] by REWRITE_TAC [COND_RAND; COND_RATOR], sufficient36;
                    qed by DISCH_THEN SUBST1_TAC, hyp3, hyp4, case_hyp2, sufficient35;
                    ((\x.
                          if x IN cball (Cx (&0),r)
                          then (\x. lift (norm x rpow p)) x
                          else vec 0) measurable_on
                     (:real^2)
                     ==> ((\x.
                               if x IN cball (Cx (&0),r)
                               then (\x. lift (norm x rpow p)) x
                               else vec 0) absolutely_integrable_on
                          (:real^2) <=>
                          negligible
                          {r' | &0 <= drop r' /\
                                ~((\t.
                                       drop r' %
                                       (\x.
                                            if x IN cball (Cx (&0),r)
                                            then (\x. lift (norm x rpow p)) x
                                            else vec 0)
                                       (Cx (drop r') * cexp (ii * Cx (drop t)))) absolutely_integrable_on
                                  interval [vec 0,lift (&2 * pi)])} /\
                          (\r'.
                               integral (interval [vec 0,lift (&2 * pi)])
                               (\t.
                                    drop r' %
                                    lift
                                    (norm
                                    ((\x.
                                          if x IN cball (Cx (&0),r)
                                          then (\x. lift (norm x rpow p)) x
                                          else vec 0)
                                    (Cx (drop r') * cexp (ii * Cx (drop t))))))) integrable_on
                          {r | &0 <= drop r}))
                    ==> (\x.
                             if x IN cball (Cx (&0),r)
                             then (\x. lift (norm x rpow p)) x
                             else vec 0) absolutely_integrable_on
                        (:real^2) [sufficient22] by ANTS_TAC, hyp3, hyp4, case_hyp2, first, second2;
                    (\x.
                         if x IN cball (Cx (&0),r)
                         then (\x. lift (norm x rpow p)) x
                         else vec 0) absolutely_integrable_on
                    (:real^2) [sufficient21] by W ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) FUBINI_TONELLI_POLAR)) snd), hyp3, hyp4, case_hyp2, sufficient22;
                    (\x. lift (norm x rpow p)) absolutely_integrable_on cball (Cx (&0),r) [sufficient20] by GEN_REWRITE_TAC I [GSYM ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV], hyp3, hyp4, case_hyp2, sufficient21;
                    (\x. lift (norm x rpow p)) integrable_on cball (Cx (&0),r) [sufficient19] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, sufficient20;
                  qed by ASM_REWRITE_TAC [], hyp3, hyp4, case_hyp2, sufficient19;
                end;
                (\x. lift (norm (x cpow Cx p))) integrable_on cball (Cx (&0),r) [sufficient13] by SIMP_TAC [NORM_CPOW_COMPLEX; REAL_CX; CX_INJ; RE_CX], hyp3, hyp4, sufficient14;
                (\y. y cpow Cx p) measurable_on cball (Cx (&0),r) /\
                (\x. lift (norm ((\y. y cpow Cx p) x))) integrable_on cball (Cx (&0),r) [sufficient12] by ASM_SIMP_TAC [MEASURABLE_ON_CPOW; LEBESGUE_MEASURABLE_CBALL], hyp3, hyp4, sufficient13;
                (\y. y cpow Cx p) absolutely_integrable_on cball (Cx (&0),r) [sufficient11] by ONCE_REWRITE_TAC [ABSOLUTELY_INTEGRABLE_MEASURABLE], sufficient12;
                (\y. ((w + y) - (w + Cx (&0))) cpow Cx p) absolutely_integrable_on
                cball (Cx (&0),r) [sufficient10] by REWRITE_TAC [COMPLEX_RING `(w + y) - (w + Cx(&0)) = y`], sufficient11;
                (\z. (z - (w + Cx (&0))) cpow Cx p) absolutely_integrable_on
                cball (w + Cx (&0),r) [sufficient9] by REWRITE_TAC [GSYM ABSOLUTELY_INTEGRABLE_TRANSLATION; CBALL_TRANSLATION], sufficient10;
                (\z. (z - w) cpow Cx p) absolutely_integrable_on cball (w,r) [sufficient8] by SUBST1_TAC (COMPLEX_RING `w = w + Cx(&0)`), hyp3, hyp4, sufficient9;
                (\z. (z - w) cpow Cx p) absolutely_integrable_on cball (w,r) [sufficient7] by REPEAT
                  (FIRST_X_ASSUM
                     ((o) ((o) (K ALL_TAC) (check (free_in `s:complex->bool`)))
                        concl)), hyp2, hyp3, hyp4, hyp5, sufficient8;
              qed by ASM_SIMP_TAC [MEASURABLE_IMP_LEBESGUE_MEASURABLE], hyp2, hyp3, hyp4, hyp5, sufficient7;
            qed by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET, sufficient6;
          end;
          (exists r. &0 < r /\ s SUBSET cball (w,r))
          ==> (\z. (z - w) cpow Cx p) absolutely_integrable_on s [sufficient4] by DISCH_THEN (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC), hyp2, hyp3, sufficient5;
        qed by FIRST_X_ASSUM
          ((o) ((o) MP_TAC (SPEC `w:complex`))
             (MATCH_MP BOUNDED_SUBSET_CBALL)), hyp, hyp2, hyp3, sufficient4;
      qed by REWRITE_TAC [RE_CX], sufficient3;
    end;
  qed by X_GEN_TAC `p:real`, hyp, hyp2, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_REAL], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* inv(z - w) is absolutely integrable on bounded measurable sets.           *)
(* ------------------------------------------------------------------------- *)

let INV_ABSOLUTELY_INTEGRABLE_BOUNDED = Miz3_inline.prove
 (`!s w:complex.
        bounded s /\ measurable s
        ==> (\z. inv(z - w)) absolutely_integrable_on s`,
  ("@binding:100/green.ml:534:4:INV_ABSOLUTELY_INTEGRABLE_BOUNDED:0", {miz|forall s w.
    bounded s /\ measurable s
    ==> (\z. inv (z - w)) absolutely_integrable_on s
proof
  let s be real^2->bool;
  let w be real^2;
  assume bounded s /\ measurable s [hyp];
  exists f s'.
      (negligible s' /\
       (forall x. x IN s DIFF s' ==> (\z. inv (z - w)) x = f x)) /\
      f absolutely_integrable_on s [sufficient]
  proof
    take \z. (z - w) cpow --Cx (&1);
    take {w};
    (forall x. x IN s DIFF {w} ==> inv (x - w) = (x - w) cpow --Cx (&1)) /\
    (\z. (z - w) cpow --Cx (&1)) absolutely_integrable_on s [sufficient2]
    proof
      thus forall x. x IN s DIFF {w} ==> inv (x - w) = (x - w) cpow --Cx (&1)
      proof
        now [sufficient4]
          let z be real^2;
          thus z IN s DIFF {w} ==> inv (z - w) = (z - w) cpow --Cx (&1)
          proof
            z IN s /\ ~(z = w) ==> inv (z - w) = (z - w) cpow --Cx (&1) [sufficient5]
            proof
              assume z IN s /\ ~(z = w) [hyp2];
              inv (z - w) = inv (if z - w = Cx (&0) then Cx (&0) else z - w) [sufficient6]
              proof
                cases;
                suppose z - w = Cx (&0) [case_hyp];
                qed by REWRITE_TAC, case_hyp;
                suppose ~(z - w = Cx (&0)) [case_hyp2];
                qed by REWRITE_TAC, case_hyp2;
              end;
            qed by REWRITE_TAC [CPOW_NEG; CPOW_N; COMPLEX_POW_1], sufficient6;
          qed by REWRITE_TAC [IN_DIFF; IN_SING], sufficient5;
        end;
      qed by X_GEN_TAC `z:complex`, hyp, sufficient4;
      thus (\z. (z - w) cpow --Cx (&1)) absolutely_integrable_on s
      proof
        bounded s /\ measurable s /\ real (--Cx (&1)) /\ -- &2 < Re (--Cx (&1)) [sufficient3] by (ASM_SIMP_TAC [REAL_NEG; REAL_CX; RE_NEG; RE_CX] THEN CONV_TAC REAL_RAT_REDUCE_CONV), hyp;
      qed by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CPOW, sufficient3;
    end;
  qed by REWRITE_TAC [NEGLIGIBLE_SING], sufficient2;
qed by MATCH_MP_TAC (REWRITE_RULE [IMP_IMP] ABSOLUTELY_INTEGRABLE_SPIKE), sufficient;
|miz}));;

(* ========================================================================= *)
(* Lp-based infrastructure.                                                  *)
(* Uses Holder's inequality and Lp-space theory to prove integrability of    *)
(* Cauchy-type kernels f(z)/(z-w).                                           *)
(* ========================================================================= *)

let LSPACE_COMPLEX_INV = Miz3_inline.prove
 (`!s p w:complex.
      bounded s /\ measurable s /\ p < &2 ==> (\z. inv(z - w)) IN lspace s p`,
  ("@binding:100/green.ml:556:4:LSPACE_COMPLEX_INV:0", {miz|forall s p w.
    bounded s /\ measurable s /\ p < &2
    ==> (\z. inv (z - w)) IN lspace s p
proof
  let s be real^2->bool;
  let p be real;
  let w be real^2;
  assume bounded s /\ measurable s /\ p < &2 [hyp];
  (\z. inv (z - w)) measurable_on s /\
  (\x. lift (norm (inv (x - w)) rpow p)) absolutely_integrable_on s [sufficient]
  proof
    thus (\z. inv (z - w)) measurable_on s
    proof
      now [sufficient22]
        let z be real^2;
        thus inv (if z = w then Cx (&0) else z - w) = inv (z - w)
        proof
          cases;
          suppose z = w [case_hyp];
          qed by ASM_REWRITE_TAC [COMPLEX_SUB_REFL; COMPLEX_INV_0], case_hyp;
          suppose ~(z = w) [case_hyp2];
          qed by REWRITE_TAC, case_hyp2;
        end;
      end;
      (\z. inv (if z = w then Cx (&0) else z - w)) = (\z. inv (z - w)) [sufficient21] by ABS_TAC, hyp, sufficient22;
      (measurable_on) (\z. inv (if z = w then Cx (&0) else z - w)) =
      (measurable_on) (\z. inv (z - w)) [sufficient20] by AP_TERM_TAC, sufficient21;
      (\z. inv (if z = w then Cx (&0) else z - w)) measurable_on s <=>
      (\z. inv (z - w)) measurable_on s [sufficient19] by AP_THM_TAC, hyp, sufficient20;
      (\z. inv (if z = w then Cx (&0) else z - w)) measurable_on s
      ==> (\z. inv (z - w)) measurable_on s [sufficient18] by MATCH_MP_TAC EQ_IMP, sufficient19;
      (\z. inv (if z = w then Cx (&0) else z - w)) measurable_on s /\
      (\x. lift (norm (inv (if x = w then Cx (&0) else x - w)))) integrable_on
      s
      ==> (\z. inv (z - w)) measurable_on s [sufficient17] by DISCH_THEN ((o) MP_TAC CONJUNCT1), hyp, sufficient18;
      (\z. inv (if z = w then Cx (&0) else z - w)) absolutely_integrable_on s
      ==> (\z. inv (z - w)) measurable_on s [sufficient16] by REWRITE_TAC [ABSOLUTELY_INTEGRABLE_MEASURABLE], sufficient17;
      (\z. inv (if z - w = Cx (&0) then Cx (&0) else (z - w) pow 1)) absolutely_integrable_on
      s
      ==> (\z. inv (z - w)) measurable_on s [sufficient15] by REWRITE_TAC [COMPLEX_POW_1; COMPLEX_SUB_0], sufficient16;
      (-- &2 < -- &1
       ==> (\z. inv (if z - w = Cx (&0) then Cx (&0) else (z - w) pow 1)) absolutely_integrable_on
           s)
      ==> (\z. inv (z - w)) measurable_on s [sufficient14] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, sufficient15;
      (bounded s /\
       measurable s /\
       real (--Cx (&1)) /\
       -- &2 < Re (--Cx (&1))
       ==> (\z. (z - w) cpow --Cx (&1)) absolutely_integrable_on s)
      ==> (\z. inv (z - w)) measurable_on s [sufficient13] by ASM_SIMP_TAC [CPOW_NEG; CPOW_N; REAL_NEG; REAL_CX; RE_NEG; RE_CX], hyp, sufficient14;
    qed by MP_TAC
      (SPECL
         [`s:complex->bool`;
         `--Cx(&1)`;
         `w:complex`] ABSOLUTELY_INTEGRABLE_CPOW), hyp, sufficient13;
    thus (\x. lift (norm (inv (x - w)) rpow p)) absolutely_integrable_on s
    proof
      exists s'.
          negligible s' /\
          (forall x.
               x IN s DIFF s'
               ==> (\x. lift (norm (inv (x - w)) rpow p)) x =
                   (\x. lift (norm (inv ((x - w) cpow Cx p)))) x) [sufficient7]
      proof
        take {w};
        now [sufficient9]
          let z be real^2;
          thus z IN s DIFF {w}
          ==> lift (norm (inv (z - w)) rpow p) =
              lift (norm (inv ((z - w) cpow Cx p)))
          proof
            z IN s /\ ~(z = w)
            ==> lift (norm (inv (z - w)) rpow p) =
                lift (norm (inv ((z - w) cpow Cx p))) [sufficient10]
            proof
              assume z IN s /\ ~(z = w) [hyp2];
              inv (norm (z - w) rpow p) = inv (norm ((z - w) cpow Cx p)) [sufficient12] by (AP_TERM_TAC THEN ASM_SIMP_TAC [NORM_CPOW_COMPLEX; REAL_CX; COMPLEX_SUB_0; RE_CX]), hyp, hyp2;
              norm (inv (z - w)) rpow p = norm (inv ((z - w) cpow Cx p)) [sufficient11] by REWRITE_TAC [COMPLEX_NORM_INV; RPOW_INV], sufficient12;
            qed by AP_TERM_TAC, sufficient11;
          qed by REWRITE_TAC [IN_DIFF; IN_SING], sufficient10;
        end;
        forall x.
            x IN s DIFF {w}
            ==> lift (norm (inv (x - w)) rpow p) =
                lift (norm (inv ((x - w) cpow Cx p))) [sufficient8] by X_GEN_TAC `z:complex`, hyp, sufficient9;
      qed by REWRITE_TAC [NEGLIGIBLE_SING], sufficient8;
      (\x. lift (norm (inv ((x - w) cpow Cx p)))) absolutely_integrable_on s
      ==> (\x. lift (norm (inv (x - w)) rpow p)) absolutely_integrable_on s [sufficient6] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_SPIKE, sufficient7;
      (\x. lift (norm ((\z. inv ((z - w) cpow Cx p)) x))) absolutely_integrable_on
      s
      ==> (\x. lift (norm (inv (x - w)) rpow p)) absolutely_integrable_on s [sufficient5] by REWRITE_TAC [], sufficient6;
      (\z. inv ((z - w) cpow Cx p)) absolutely_integrable_on s
      ==> (\x. lift (norm (inv (x - w)) rpow p)) absolutely_integrable_on s [sufficient4] by DISCH_THEN ((o) MP_TAC (MATCH_MP ABSOLUTELY_INTEGRABLE_NORM)), hyp, sufficient5;
      (-- &2 < --p
       ==> (\z. inv ((z - w) cpow Cx p)) absolutely_integrable_on s)
      ==> (\x. lift (norm (inv (x - w)) rpow p)) absolutely_integrable_on s [sufficient3] by ASM_REWRITE_TAC [REAL_LT_NEG2], hyp, sufficient4;
      (bounded s /\ measurable s /\ real (--Cx p) /\ -- &2 < Re (--Cx p)
       ==> (\z. (z - w) cpow --Cx p) absolutely_integrable_on s)
      ==> (\x. lift (norm (inv (x - w)) rpow p)) absolutely_integrable_on s [sufficient2] by ASM_SIMP_TAC [CPOW_NEG; CPOW_N; REAL_NEG; REAL_CX; RE_NEG; RE_CX], hyp, sufficient3;
    qed by MP_TAC
      (SPECL
         [`s:complex->bool`;
         `--Cx p`;
         `w:complex`] ABSOLUTELY_INTEGRABLE_CPOW), hyp, sufficient2;
  end;
qed by REWRITE_TAC [LSPACE_ALT; IN_ELIM_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* u(z) / (z - w) is absolutely integrable for compactly supported u.        *)
(* ------------------------------------------------------------------------- *)

let CAUCHY_KERNEL_ABSOLUTELY_INTEGRABLE = Miz3_inline.prove
 (`!u:complex->complex w.
        u continuous_on (:complex) /\
        bounded (support (+) u (:complex))
        ==> (\z. u(z) / (z - w)) absolutely_integrable_on (:complex)`,
  ("@binding:100/green.ml:586:4:CAUCHY_KERNEL_ABSOLUTELY_INTEGRABLE:0", {miz|!u w.
    u continuous_on (:real^2) /\
    bounded (support vector_add u (:real^2))
    ==> (\z. complex_div (u z) (vector_sub z w)) absolutely_integrable_on
        (:real^2) [1]
proof
  !u w.
      bounded (support vector_add u (:real^2))
      ==> u continuous_on (:real^2)
      ==> (\z. complex_div (u z) (vector_sub z w)) absolutely_integrable_on
          (:real^2) [2]
  proof
    let u be real^2->real^2;
    let w be real^2;
    assume bounded (support vector_add u (:real^2)) [3];
    assume u continuous_on (:real^2) [4];
    !R.
    support vector_add u (:real^2) SUBSET cball (Cx (real_of_num 0),R)
    ==> real_lt (real_of_num 0) R
    ==> (\z. complex_mul (u z) (complex_inv (vector_sub z w))) absolutely_integrable_on
    (:real^2) [5]
    proof
      let R be real;
      assume support vector_add u (:real^2) SUBSET
             cball (Cx (real_of_num 0),R) [6];
      assume real_lt (real_of_num 0) R [7];
      !z.
          complex_mul (u z) (complex_inv (vector_sub z w)) =
          (if z IN cball (Cx (real_of_num 0),R)
           then complex_mul (u z) (complex_inv (vector_sub z w))
           else vec 0) [8]
      proof
        let z be real^2;
        z IN cball (Cx (real_of_num 0),R)
        ==> complex_mul (u z) (complex_inv (vector_sub z w)) =
            complex_mul (u z) (complex_inv (vector_sub z w)) [9]
        proof
          assume z IN cball (Cx (real_of_num 0),R) [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,7,6,10;
        ~(z IN cball (Cx (real_of_num 0),R))
        ==> complex_mul (u z) (complex_inv (vector_sub z w)) = vec 0 [11]
        proof
          assume ~(z IN cball (Cx (real_of_num 0),R)) [12];
          ~(z IN support vector_add u (:real^2)) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [SUBSET]),4,7,6,12;
          u z = vec 0
          ==> complex_mul (u z) (complex_inv (vector_sub z w)) = vec 0 [14]
          proof
            assume u z = vec 0 [15];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COMPLEX_MUL_LZERO; COMPLEX_VEC_0]),4,7,6,12,15;
          ~(z IN support vector_add u (:real^2))
          ==> complex_mul (u z) (complex_inv (vector_sub z w)) = vec 0 [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [support; IN_ELIM_THM; IN_UNIV; NEUTRAL_VECTOR_ADD]),4,7,6,12,14;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "~((z:real^2) IN support (+) (u:real^2->real^2) (:real^2))")
  MP_TAC),4,7,6,12,13,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),4,7,6,9,11;
      !x.
          complex_mul (u x) (complex_inv (vector_sub x w)) =
          (if x IN cball (Cx (real_of_num 0),R)
           then complex_mul (u x) (complex_inv (vector_sub x w))
           else vec 0) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "z:complex")),4,7,6,8;
      (\z. complex_mul (u z) (complex_inv (vector_sub z w))) =
      (\z. complex_mul (u z) ((\z. complex_inv (vector_sub z w)) z)) [18]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [])),4,7,6;
      u measurable_on (:real^2) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON),4,7,6,4;
      measurable (cball (Cx (real_of_num 0),R)) [20]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [MEASURABLE_CBALL]),4,7,6;
      lebesgue_measurable (cball (Cx (real_of_num 0),R)) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_IMP_LEBESGUE_MEASURABLE),4,7,6,20;
      u measurable_on (:real^2) /\
      lebesgue_measurable (cball (Cx (real_of_num 0),R)) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,7,6,19,21;
      cball (Cx (real_of_num 0),R) SUBSET (:real^2) /\
      u measurable_on (:real^2) /\
      lebesgue_measurable (cball (Cx (real_of_num 0),R)) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET_UNIV]),4,7,6,22;
      ?t.
          cball (Cx (real_of_num 0),R) SUBSET t /\
          u measurable_on t /\
          lebesgue_measurable (cball (Cx (real_of_num 0),R)) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "(:complex)")),4,7,6,23;
      u measurable_on cball (Cx (real_of_num 0),R) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET),4,7,6,24;
      u continuous_on (:real^2) /\
      cball (Cx (real_of_num 0),R) SUBSET (:real^2) [26]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [SUBSET_UNIV]),4,7,6;
      ?s. u continuous_on s /\ cball (Cx (real_of_num 0),R) SUBSET s [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "(:complex)")),4,7,6,26;
      u continuous_on cball (Cx (real_of_num 0),R) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CONTINUOUS_ON_SUBSET),4,7,6,27;
      compact (cball (Cx (real_of_num 0),R)) [29]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [COMPACT_CBALL]),4,7,6;
      u continuous_on cball (Cx (real_of_num 0),R) /\
      compact (cball (Cx (real_of_num 0),R)) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,7,6,28,29;
      compact (IMAGE u (cball (Cx (real_of_num 0),R))) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE),4,7,6,30;
      bounded (IMAGE u (cball (Cx (real_of_num 0),R))) [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC COMPACT_IMP_BOUNDED),4,7,6,31;
      bounded (cball (Cx (real_of_num 0),R)) /\
      measurable (cball (Cx (real_of_num 0),R)) [33]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [BOUNDED_CBALL; MEASURABLE_CBALL]),4,7,6;
      (\z. complex_inv (vector_sub z w)) absolutely_integrable_on
      cball (Cx (real_of_num 0),R) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INV_ABSOLUTELY_INTEGRABLE_BOUNDED),4,7,6,33;
      u measurable_on cball (Cx (real_of_num 0),R) /\
      bounded (IMAGE u (cball (Cx (real_of_num 0),R))) /\
      (\z. complex_inv (vector_sub z w)) absolutely_integrable_on
      cball (Cx (real_of_num 0),R) [35]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT CONJ_TAC),4,7,6,25,32,34;
      bilinear complex_mul /\
      u measurable_on cball (Cx (real_of_num 0),R) /\
      bounded (IMAGE u (cball (Cx (real_of_num 0),R))) /\
      (\z. complex_inv (vector_sub z w)) absolutely_integrable_on
      cball (Cx (real_of_num 0),R) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [BILINEAR_COMPLEX_MUL]),4,7,6,35;
      (\z. complex_mul (u z) ((\z. complex_inv (vector_sub z w)) z)) absolutely_integrable_on
      cball (Cx (real_of_num 0),R) [37]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT)),4,7,6,36;
      (\z. complex_mul (u z) (complex_inv (vector_sub z w))) absolutely_integrable_on
      cball (Cx (real_of_num 0),R) [38] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(\\z:real^2. (u:real^2->real^2) z * inv(z - w)) =\n       (\\z. u z * (\\z. inv(z - w)) z)")
  SUBST1_TAC),4,7,6,18,37;
      (\z.
           if z IN cball (Cx (real_of_num 0),R)
           then complex_mul (u z) (complex_inv (vector_sub z w))
           else vec 0) absolutely_integrable_on
      (:real^2) [39]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV]),4,7,6,38;
      (!x.
           complex_mul (u x) (complex_inv (vector_sub x w)) =
           (if x IN cball (Cx (real_of_num 0),R)
            then complex_mul (u x) (complex_inv (vector_sub x w))
            else vec 0)) /\
      (\z.
           if z IN cball (Cx (real_of_num 0),R)
           then complex_mul (u z) (complex_inv (vector_sub z w))
           else vec 0) absolutely_integrable_on
      (:real^2) [40]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,7,6,17,39;
      (negligible ({} :real^2->bool) /\
       (!x.
            x IN (:real^2) DIFF ({} :real^2->bool)
            ==> (\z. complex_mul (u z) (complex_inv (vector_sub z w)))
                x =
                (\z.
                     if z IN cball (Cx (real_of_num 0),R)
                     then complex_mul (u z)
                          (complex_inv (vector_sub z w))
                     else vec 0)
                x)) /\
      (\z.
           if z IN cball (Cx (real_of_num 0),R)
           then complex_mul (u z) (complex_inv (vector_sub z w))
           else vec 0) absolutely_integrable_on
      (:real^2) [41]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NEGLIGIBLE_EMPTY; IN_DIFF; NOT_IN_EMPTY; IN_UNIV])),4,7,6,40;
      ?s.
          (negligible s /\
           (!x.
                x IN (:real^2) DIFF s
                ==> (\z.
                         complex_mul (u z)
                         (complex_inv (vector_sub z w)))
                    x =
                    (\z.
                         if z IN cball (Cx (real_of_num 0),R)
                         then complex_mul (u z)
                              (complex_inv (vector_sub z w))
                         else vec 0)
                    x)) /\
          (\z.
               if z IN cball (Cx (real_of_num 0),R)
               then complex_mul (u z) (complex_inv (vector_sub z w))
               else vec 0) absolutely_integrable_on
          (:real^2) [42]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "{}:complex->bool"))),4,7,6,41;
      ?f s.
          (negligible s /\
           (!x.
                x IN (:real^2) DIFF s
                ==> (\z.
                         complex_mul (u z)
                         (complex_inv (vector_sub z w)))
                    x =
                    f x)) /\
          f absolutely_integrable_on (:real^2) [43]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(\\z:complex. if z IN cball(Cx(&0),R) then\n                     u z * inv(z - w) else vec 0)"))),4,7,6,42;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_IMP] ABSOLUTELY_INTEGRABLE_SPIKE)),4,7,6,43;
    (?r.
    real_lt (real_of_num 0) r /\
    support vector_add u (:real^2) SUBSET cball (Cx (real_of_num 0),r))
    ==> (\z. complex_mul (u z) (complex_inv (vector_sub z w))) absolutely_integrable_on
    (:real^2) [44]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "R:real") STRIP_ASSUME_TAC)),4,5;
    (\z. complex_mul (u z) (complex_inv (vector_sub z w))) absolutely_integrable_on
    (:real^2) [45] by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "Cx(&0)")))
     (MATCH_MP BOUNDED_SUBSET_CBALL))),4,3,44;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [complex_div]),4,3,45;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Helper: if-then-else with constant predicate under integral.              *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_IF_CONST = Miz3_inline.prove
 (`!s P (f:real^M->real^N).
    integral s (\y. if P then f y else vec 0) =
    if P then integral s f else vec 0`,
  ("@binding:100/green.ml:633:4:INTEGRAL_IF_CONST:0", {miz|!s P (f:real^M->real^N). (integral s (\y. if P then f y else vec 0) =
(if P then integral s f else vec 0))
proof
  let s be real^M->bool;
  let P be bool;
  let f be real^M->real^N;
  cases;
  suppose P [case_hyp];
  qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [ETA_AX; INTEGRAL_0]), case_hyp;
  suppose ~P [case_hyp2];
  qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [ETA_AX; INTEGRAL_0]), case_hyp2;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Negligibility of a graph in the product space real^1 x complex.           *)
(* The graph {(x,y) | y = h(x)} is a 1-dim curve in 3-dim space.             *)
(* Uses FUBINI_TONELLI_NEGLIGIBLE: each x-slice is a singleton (negligible). *)
(* ------------------------------------------------------------------------- *)

let NEGLIGIBLE_GRAPH_PRODUCT = Miz3_inline.prove
 (`!h:real^1->complex. h measurable_on (:real^1) ==>
    negligible {p:real^(1,2)finite_sum | sndcart p = h(fstcart p)}`,
  ("@binding:100/green.ml:645:4:NEGLIGIBLE_GRAPH_PRODUCT:0", {miz|!(h:real^1->real^2). (h measurable_on (:real^1)
==> negligible {p | sndcart p = h (fstcart p)})
proof
  let h be real^1->real^2;
  assume h measurable_on (:real^1) [hyp];
  (\p. sndcart p - h (fstcart p)) measurable_on (:real^(1,2)finite_sum) [fact]
  proof
    sndcart measurable_on (:real^(1,2)finite_sum) /\
    (\p. h (fstcart p)) measurable_on (:real^(1,2)finite_sum) [sufficient7]
    proof
      thus sndcart measurable_on (:real^(1,2)finite_sum)
      proof
        (linear :(real^(1,2)finite_sum->real^2)->bool) sndcart [sufficient9] by REWRITE_TAC [LINEAR_SNDCART];
        sndcart continuous_on (:real^(1,2)finite_sum) [sufficient8] by MATCH_MP_TAC LINEAR_CONTINUOUS_ON, sufficient9;
      qed by MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON, sufficient8;
      thus (\p. h (fstcart p)) measurable_on (:real^(1,2)finite_sum) by MATCH_MP_TAC
        (INST_TYPE [((parse_type "2"), (parse_type "N"))]
           MEASURABLE_ON_COMPOSE_FSTCART), hyp;
    end;
  qed by MATCH_MP_TAC MEASURABLE_ON_SUB, sufficient7;
  lebesgue_measurable {p | sndcart p = h (fstcart p)} [fact2]
  proof
    {p | sndcart p = h (fstcart p)} =
    {p | (\p. sndcart p - h (fstcart p)) p IN {vec 0}} [first2]
    proof
      forall x.
          sndcart x = h (fstcart x) <=> sndcart x - h (fstcart x) = vec 0 [sufficient5]
      proof
        let x be real^(1,2)finite_sum;
      qed by CONV_TAC VECTOR_ARITH, hyp, fact;
    qed by REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_SING], sufficient5;
    lebesgue_measurable {p | (\p. sndcart p - h (fstcart p)) p IN {vec 0}} [second2]
    proof
      (\p. sndcart p - h (fstcart p)) measurable_on (:real^(1,2)finite_sum) /\
      (closed :(real^2->bool)->bool) {vec 0} [sufficient6] by ASM_REWRITE_TAC [CLOSED_SING], fact;
    qed by MATCH_MP_TAC LEBESGUE_MEASURABLE_PREIMAGE_CLOSED, sufficient6;
  qed by SUBGOAL_THEN
    `{p:real^(1,2)finite_sum | sndcart p = h(fstcart p)} =
      {p | (\p:real^(1,2)finite_sum. sndcart p - h(fstcart p)) p IN
           {vec 0:complex}}`
    SUBST1_TAC, hyp, fact, first2, second2;
  negligible {p | sndcart p = h (fstcart p)} <=>
  negligible
  {x | ~negligible {y | pastecart x y IN {p | sndcart p = h (fstcart p)}}} [fact3] by MATCH_MP
    (INST_TYPE
       [((parse_type "1"), (parse_type "M"));
       ((parse_type "2"), (parse_type "N"))] FUBINI_TONELLI_NEGLIGIBLE), fact2;
  {x | ~negligible {y | y = h x}} = {} [first]
  proof
    forall x. negligible {y | y = h x} [sufficient4]
    proof
      let x be real^1;
    qed by REWRITE_TAC [SET_RULE `{y:complex | y = a} = {a}`; NEGLIGIBLE_SING];
  qed by REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY], sufficient4;
  (negligible :(real^1->bool)->bool) {} [second] by REWRITE_TAC [NEGLIGIBLE_EMPTY];
  negligible {x | ~negligible {y | y = h x}} [sufficient3] by SUBGOAL_THEN
    `{x:real^1 | ~negligible {y:complex | y = (h:real^1->complex) x}} = {}`
    SUBST1_TAC, hyp, fact, first, second;
  negligible
  {x | ~negligible {y | pastecart x y IN {p | sndcart p = h (fstcart p)}}} [sufficient2] by REWRITE_TAC [IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART], sufficient3;
  (negligible {p | sndcart p = h (fstcart p)} <=>
   negligible
   {x | ~negligible
         {y | pastecart x y IN {p | sndcart p = h (fstcart p)}}})
  ==> negligible {p | sndcart p = h (fstcart p)} [sufficient] by DISCH_THEN SUBST1_TAC, hyp, fact, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Measurability of the Fubini integrand on the product space.               *)
(* Key idea: extend g from [0,1] to all of R via Tietze, then factor the     *)
(* function as u(y) * inv(y - G(x)) * (if x IN [0,1] then g'(x) else 0).     *)
(* Each factor is measurable using standard library lemmas.                  *)
(* ------------------------------------------------------------------------- *)

let MEASURABLE_ON_FUBINI_INTEGRAND = Miz3_inline.prove
 (`!u:complex->complex g:real^1->complex.
    u continuous_on (:complex) /\
    g absolutely_continuous_on interval[vec 0,vec 1]
    ==> (\p:real^(1,2)finite_sum.
            if fstcart p IN interval[vec 0,vec 1]
            then u(sndcart p) / (sndcart p - g(fstcart p)) *
                 vector_derivative g (at (fstcart p))
            else vec 0)
        measurable_on (:real^(1,2)finite_sum)`,
  ("@binding:100/green.ml:686:4:MEASURABLE_ON_FUBINI_INTEGRAND:0", {miz|!u g. (u continuous_on (:real^2) /\
g absolutely_continuous_on interval [vec 0,vec 1]
==> (\p.
         if fstcart p IN interval [vec 0,vec 1]
         then u (sndcart p) / (sndcart p - g (fstcart p)) *
              vector_derivative g (at (fstcart p))
         else vec 0) measurable_on
    (:real^(1,2)finite_sum))
proof
  let u be real^2->real^2;
  let g be real^1->real^2;
  assume (u continuous_on (:real^2) /\
  g absolutely_continuous_on interval [vec 0,vec 1]) [hyp];
  exists G.
      G continuous_on (:real^1) /\
      (forall x. x IN interval [vec 0,vec 1] ==> G x = g x) [first]
  proof
    (closed_in (subtopology euclidean (:real^1)) (interval [vec 0,vec 1]) /\
    g continuous_on interval [vec 0,vec 1]) [first2]
    proof
      thus closed_in (subtopology euclidean (:real^1)) (interval [vec 0,vec 1])
      proof
        (interval :(real^1#real^1)list->real^1->bool) [vec 0,vec 1] SUBSET
        (:real^1) /\
        closed ((interval :(real^1#real^1)list->real^1->bool) [vec 0,vec 1]) [sufficient2] by REWRITE_TAC [CLOSED_INTERVAL; SUBSET_UNIV];
      qed by MATCH_MP_TAC CLOSED_SUBSET, sufficient2;
      thus (g continuous_on interval [vec 0,vec 1]) by ASM_MESON_TAC [ABSOLUTELY_CONTINUOUS_IMP_PATH; path], hyp;
    end;
    (exists g'.
         g' continuous_on (:real^1) /\
         (forall x. x IN interval [vec 0,vec 1] ==> g' x = g x))
    ==> (exists G.
             G continuous_on (:real^1) /\
             (forall x. x IN interval [vec 0,vec 1] ==> G x = g x)) [second] by MESON_TAC [], hyp;
    (closed_in (subtopology euclidean (:real^1)) (interval [vec 0,vec 1]) /\
     g continuous_on interval [vec 0,vec 1]
     ==> (exists g'.
              g' continuous_on (:real^1) /\
              (forall x. x IN interval [vec 0,vec 1] ==> g' x = g x)))
    ==> (exists G.
             G continuous_on (:real^1) /\
             (forall x. x IN interval [vec 0,vec 1] ==> G x = g x)) [sufficient] by ANTS_TAC, hyp, first2, second;
  qed by MP_TAC
    (ISPECL
       [`g:real^1->complex`;
       `(:real^1)`;
       `interval[vec 0:real^1,vec 1]`] TIETZE_UNBOUNDED), hyp, sufficient;
  now [second2]
    let G be real^1->real^2;
    assume G continuous_on (:real^1) [hyp2];
    assume forall x. x IN interval [vec 0,vec 1] ==> G x = g x [hyp3];
    thus (\p.
         if fstcart p IN interval [vec 0,vec 1]
         then u (sndcart p) / (sndcart p - g (fstcart p)) *
              vector_derivative g (at (fstcart p))
         else vec 0) measurable_on
    (:real^(1,2)finite_sum)
    proof
      exists f.
          (forall x.
               x IN (:real^(1,2)finite_sum)
               ==> f x =
                   (\p.
                        if fstcart p IN interval [vec 0,vec 1]
                        then u (sndcart p) / (sndcart p - g (fstcart p)) *
                             vector_derivative g (at (fstcart p))
                        else vec 0)
                   x) /\
          f measurable_on (:real^(1,2)finite_sum) [sufficient3]
      proof
        take \p.
            u (sndcart p) *
            inv (sndcart p - G (fstcart p)) *
            (if fstcart p IN interval [vec 0,vec 1]
             then vector_derivative g (at (fstcart p))
             else vec 0);
        thus forall x.
            x IN (:real^(1,2)finite_sum)
            ==> (\p.
                     u (sndcart p) *
                     inv (sndcart p - G (fstcart p)) *
                     (if fstcart p IN interval [vec 0,vec 1]
                      then vector_derivative g (at (fstcart p))
                      else vec 0))
                x =
                (\p.
                     if fstcart p IN interval [vec 0,vec 1]
                     then u (sndcart p) / (sndcart p - g (fstcart p)) *
                          vector_derivative g (at (fstcart p))
                     else vec 0)
                x
        proof
          now [sufficient20]
            let p be real^(1,2)finite_sum;
            thus p IN (:real^(1,2)finite_sum)
            ==> (\p.
                     u (sndcart p) *
                     inv (sndcart p - G (fstcart p)) *
                     (if fstcart p IN interval [vec 0,vec 1]
                      then vector_derivative g (at (fstcart p))
                      else vec 0))
                p =
                (\p.
                     if fstcart p IN interval [vec 0,vec 1]
                     then u (sndcart p) / (sndcart p - g (fstcart p)) *
                          vector_derivative g (at (fstcart p))
                     else vec 0)
                p
            proof
              u (sndcart p) *
              inv (sndcart p - G (fstcart p)) *
              (if fstcart p IN interval [vec 0,vec 1]
               then vector_derivative g (at (fstcart p))
               else vec 0) =
              (if fstcart p IN interval [vec 0,vec 1]
               then u (sndcart p) / (sndcart p - g (fstcart p)) *
                    vector_derivative g (at (fstcart p))
               else vec 0) [sufficient21]
              proof
                cases;
                suppose (fstcart p IN interval [vec 0,vec 1]) [case_hyp];
                  u (sndcart p) *
                  inv (sndcart p - G (fstcart p)) *
                  vector_derivative g (at (fstcart p)) =
                  (if true
                   then u (sndcart p) / (sndcart p - g (fstcart p)) *
                        vector_derivative g (at (fstcart p))
                   else vec 0) [reduced] by (ASM_SIMP_TAC [] THEN REWRITE_TAC [complex_div; COMPLEX_MUL_ASSOC]), hyp, hyp2, hyp3, case_hyp;
                qed by REWRITE_TAC, case_hyp, reduced;
                suppose ~(fstcart p IN interval [vec 0,vec 1]) [case_hyp2];
                qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [COMPLEX_VEC_0; COMPLEX_MUL_RZERO]), hyp, hyp2, hyp3, case_hyp2;
              end;
            qed by REWRITE_TAC [IN_UNIV], sufficient21;
          end;
        qed by X_GEN_TAC `p:real^(1,2)finite_sum`, hyp, hyp2, hyp3, sufficient20;
        thus (\p.
             u (sndcart p) *
             inv (sndcart p - G (fstcart p)) *
             (if fstcart p IN interval [vec 0,vec 1]
              then vector_derivative g (at (fstcart p))
              else vec 0)) measurable_on
        (:real^(1,2)finite_sum)
        proof
          (\p. u (sndcart p)) measurable_on (:real^(1,2)finite_sum) /\
          (\p.
               inv (sndcart p - G (fstcart p)) *
               (if fstcart p IN interval [vec 0,vec 1]
                then vector_derivative g (at (fstcart p))
                else vec 0)) measurable_on
          (:real^(1,2)finite_sum) [sufficient4]
          proof
            thus (\p. u (sndcart p)) measurable_on (:real^(1,2)finite_sum)
            proof
              u measurable_on (:real^2) [sufficient19] by MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON, hyp;
            qed by MATCH_MP_TAC
              (INST_TYPE [((parse_type "1"), (parse_type "M"))]
                 MEASURABLE_ON_COMPOSE_SNDCART), sufficient19;
            thus (\p.
                 inv (sndcart p - G (fstcart p)) *
                 (if fstcart p IN interval [vec 0,vec 1]
                  then vector_derivative g (at (fstcart p))
                  else vec 0)) measurable_on
            (:real^(1,2)finite_sum)
            proof
              (\p. inv (sndcart p - G (fstcart p))) measurable_on
              (:real^(1,2)finite_sum) /\
              (\p.
                   if fstcart p IN interval [vec 0,vec 1]
                   then vector_derivative g (at (fstcart p))
                   else vec 0) measurable_on
              (:real^(1,2)finite_sum) [sufficient5]
              proof
                thus (\p. inv (sndcart p - G (fstcart p))) measurable_on
                (:real^(1,2)finite_sum)
                proof
                  (\p. sndcart p - G (fstcart p)) measurable_on (:real^(1,2)finite_sum) /\
                  negligible {p | sndcart p - G (fstcart p) = Cx (&0)} [sufficient12]
                  proof
                    thus (\p. sndcart p - G (fstcart p)) measurable_on (:real^(1,2)finite_sum)
                    proof
                      sndcart measurable_on (:real^(1,2)finite_sum) /\
                      (\p. G (fstcart p)) measurable_on (:real^(1,2)finite_sum) [sufficient15]
                      proof
                        thus sndcart measurable_on (:real^(1,2)finite_sum)
                        proof
                          (linear :(real^(1,2)finite_sum->real^2)->bool) sndcart [sufficient18] by REWRITE_TAC [LINEAR_SNDCART];
                          sndcart continuous_on (:real^(1,2)finite_sum) [sufficient17] by MATCH_MP_TAC LINEAR_CONTINUOUS_ON, sufficient18;
                        qed by MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON, sufficient17;
                        thus (\p. G (fstcart p)) measurable_on (:real^(1,2)finite_sum)
                        proof
                          G measurable_on (:real^1) [sufficient16] by MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON, hyp2;
                        qed by MATCH_MP_TAC
                          (INST_TYPE [((parse_type "2"), (parse_type "N"))]
                             MEASURABLE_ON_COMPOSE_FSTCART), sufficient16;
                      end;
                    qed by MATCH_MP_TAC MEASURABLE_ON_SUB, sufficient15;
                    thus negligible {p | sndcart p - G (fstcart p) = Cx (&0)}
                    proof
                      {p | sndcart p - G (fstcart p) = Cx (&0)} =
                      {p | sndcart p = G (fstcart p)} [first4]
                      proof
                        forall x.
                            sndcart x - G (fstcart x) = vec 0 <=> sndcart x = G (fstcart x) [sufficient13]
                        proof
                          let x be real^(1,2)finite_sum;
                        qed by CONV_TAC VECTOR_ARITH, hyp, hyp2, hyp3;
                      qed by REWRITE_TAC [EXTENSION; IN_ELIM_THM; GSYM COMPLEX_VEC_0], sufficient13;
                      negligible {p | sndcart p = G (fstcart p)} [second4]
                      proof
                        G measurable_on (:real^1) [sufficient14] by MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON, hyp2;
                      qed by MATCH_MP_TAC NEGLIGIBLE_GRAPH_PRODUCT, sufficient14;
                    qed by SUBGOAL_THEN
                      `{p:real^(1,2)finite_sum |
                              sndcart p - (G:real^1->complex)(fstcart p) = Cx(&0)} =
                            {p | sndcart p = G(fstcart p)}`
                      SUBST1_TAC, hyp, hyp2, hyp3, first4, second4;
                  end;
                qed by MATCH_MP_TAC MEASURABLE_ON_COMPLEX_INV, sufficient12;
                thus (\p.
                     if fstcart p IN interval [vec 0,vec 1]
                     then vector_derivative g (at (fstcart p))
                     else vec 0) measurable_on
                (:real^(1,2)finite_sum)
                proof
                  (\t.
                       if t IN interval [vec 0,vec 1]
                       then vector_derivative g (at t)
                       else vec 0) measurable_on
                  (:real^1) [first3]
                  proof
                    ((\t. vector_derivative g (at t)) absolutely_integrable_on
                    interval [vec 0,vec 1]) [sufficient8] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_VECTOR_DERIVATIVE_ABSOLUTELY_CONTINUOUS, hyp;
                    ((\t. vector_derivative g (at t)) integrable_on interval [vec 0,vec 1]) [sufficient7] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, sufficient8;
                    ((\t. vector_derivative g (at t)) measurable_on interval [vec 0,vec 1]) [sufficient6] by MATCH_MP_TAC INTEGRABLE_IMP_MEASURABLE, sufficient7;
                  qed by REWRITE_TAC [MEASURABLE_ON_UNIV], sufficient6;
                  (\t.
                       if t IN interval [vec 0,vec 1]
                       then vector_derivative g (at t)
                       else vec 0) measurable_on
                  (:real^1)
                  ==> (\p.
                           if fstcart p IN interval [vec 0,vec 1]
                           then vector_derivative g (at (fstcart p))
                           else vec 0) measurable_on
                      (:real^(1,2)finite_sum) [second3]
                  proof
                    now [sufficient11]
                      let p be real^(1,2)finite_sum;
                      thus p IN (:real^(1,2)finite_sum)
                      ==> (\z.
                               (\t.
                                    if t IN interval [vec 0,vec 1]
                                    then vector_derivative g (at t)
                                    else vec 0)
                               (fstcart z))
                          p =
                          (\p.
                               if fstcart p IN interval [vec 0,vec 1]
                               then vector_derivative g (at (fstcart p))
                               else vec 0)
                          p by REWRITE_TAC [IN_UNIV];
                    end;
                    forall x.
                        x IN (:real^(1,2)finite_sum)
                        ==> (\z.
                                 (\t.
                                      if t IN interval [vec 0,vec 1]
                                      then vector_derivative g (at t)
                                      else vec 0)
                                 (fstcart z))
                            x =
                            (\p.
                                 if fstcart p IN interval [vec 0,vec 1]
                                 then vector_derivative g (at (fstcart p))
                                 else vec 0)
                            x [sufficient10] by X_GEN_TAC `p:real^(1,2)finite_sum`, hyp, hyp2, hyp3, sufficient11;
                    (\z.
                         (\t.
                              if t IN interval [vec 0,vec 1]
                              then vector_derivative g (at t)
                              else vec 0)
                         (fstcart z)) measurable_on
                    (:real^(1,2)finite_sum)
                    ==> (\p.
                             if fstcart p IN interval [vec 0,vec 1]
                             then vector_derivative g (at (fstcart p))
                             else vec 0) measurable_on
                        (:real^(1,2)finite_sum) [sufficient9] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] MEASURABLE_ON_EQ), sufficient10;
                  qed by DISCH_THEN
                    ((o) MP_TAC
                       (MATCH_MP
                          (INST_TYPE [((parse_type "2"), (parse_type "N"))]
                             MEASURABLE_ON_COMPOSE_FSTCART))), hyp, hyp2, hyp3, sufficient9;
                qed by SUBGOAL_THEN
                  `(\t:real^1. if t IN interval[vec 0,vec 1]
                        then vector_derivative (g:real^1->complex) (at t)
                        else vec 0) measurable_on (:real^1)`
                  MP_TAC, hyp, hyp2, hyp3, first3, second3;
              end;
            qed by MATCH_MP_TAC MEASURABLE_ON_COMPLEX_MUL, sufficient5;
          end;
        qed by MATCH_MP_TAC MEASURABLE_ON_COMPLEX_MUL, sufficient4;
      end;
    qed by MATCH_MP_TAC MEASURABLE_ON_EQ, sufficient3;
  end;
qed by SUBGOAL_THEN
  `?G:real^1->complex. G continuous_on (:real^1) /\
     (!x. x IN interval[vec 0,vec 1] ==> G x = (g:real^1->complex) x)`
  STRIP_ASSUME_TAC, hyp, first, second2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Uniform bound on Cauchy kernel L^1 norm over compact sets of poles.       *)
(* For w in compact K, integral |u(y)/(y-w)| dy <= C uniformly.              *)
(* Key tool: cball(0,R) subset cball(w,R+S) + translation of integral.       *)
(* ------------------------------------------------------------------------- *)

let CAUCHY_KERNEL_NORM_UNIFORM_BOUND = Miz3_inline.prove
 (`!u:complex->complex K.
        u continuous_on (:complex) /\
        bounded (support (+) u (:complex)) /\
        compact K
        ==> ?C. &0 <= C /\
                !w. w IN K ==>
                  drop(integral (:complex)
                       (\y. lift(norm(u y / (y - w))))) <= C`,
  ("@binding:100/green.ml:774:4:CAUCHY_KERNEL_NORM_UNIFORM_BOUND:0", {miz|!u K. (u continuous_on (:real^2) /\
bounded (support (+) u (:real^2)) /\
compact K
==> (exists C.
         &0 <= C /\
         (forall w.
              w IN K
              ==> drop
                  (integral (:real^2)
                  (\y. lift (norm (u y / (y - w))))) <=
                  C)))
proof
  let u be real^2->real^2;
  let K be real^2->bool;
  assume u continuous_on (:real^2) /\
  bounded (support (+) u (:real^2)) /\
  compact K [hyp];
  u continuous_on (:real^2) [part] by MESON_TAC, hyp;
  bounded (support (+) u (:real^2)) [part2] by MESON_TAC, hyp;
  compact K [part3] by MESON_TAC, hyp;
  now [sufficient2]
    let R be real;
    assume &0 < R [hyp2];
    assume support (+) u (:real^2) SUBSET cball (Cx (&0),R) [hyp3];
    thus exists C.
        &0 <= C /\
        (forall w.
             w IN K
             ==> drop
                 (integral (:real^2) (\y. lift (norm (u y / (y - w))))) <=
                 C)
    proof
      bounded K [fact] by MATCH_MP COMPACT_IMP_BOUNDED, part3;
      now [sufficient5]
        let S be real;
        assume &0 < S [hyp4];
        assume K SUBSET cball (Cx (&0),S) [hyp5];
        thus exists C.
            &0 <= C /\
            (forall w.
                 w IN K
                 ==> drop
                     (integral (:real^2) (\y. lift (norm (u y / (y - w))))) <=
                     C)
        proof
          exists M. &0 <= M /\ (forall y. norm (u y) <= M) [first]
          proof
            (forall x e.
                 &0 < e
                 ==> (exists d.
                          &0 < d /\
                          (forall y. dist (y,x) < d ==> dist (u y,u x) < e)))
            ==> (exists M. &0 <= M /\ (forall y. norm (u y) <= M)) [sufficient7]
            proof
              assume forall x e.
                  &0 < e
                  ==> (exists d.
                           &0 < d /\
                           (forall y. dist (y,x) < d ==> dist (u y,u x) < e)) [hyp6];
              u continuous_on cball (Cx (&0),R) /\ compact (cball (Cx (&0),R)) [first2]
              proof
                thus u continuous_on cball (Cx (&0),R)
                proof
                  exists s. u continuous_on s /\ cball (Cx (&0),R) SUBSET s [sufficient9]
                  proof
                    take (:real^2);
                  qed by ASM_REWRITE_TAC [SUBSET_UNIV], part, hyp2, hyp3, hyp4, hyp5, hyp6;
                qed by MATCH_MP_TAC CONTINUOUS_ON_SUBSET, sufficient9;
                thus compact (cball (Cx (&0),R)) by REWRITE_TAC [COMPACT_CBALL];
              end;
              compact (IMAGE u (cball (Cx (&0),R)))
              ==> (exists M. &0 <= M /\ (forall y. norm (u y) <= M)) [second]
              proof
                now [sufficient12]
                  let M be real;
                  assume &0 < M [hyp7];
                  assume forall x. x IN cball (Cx (&0),R) ==> norm (u x) <= M [hyp8];
                  thus exists M. &0 <= M /\ (forall y. norm (u y) <= M)
                  proof
                    &0 <= M /\ (forall y. norm (u y) <= M) [sufficient13]
                    proof
                      thus &0 <= M by ASM_REAL_ARITH_TAC, part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8;
                      thus forall y. norm (u y) <= M
                      proof
                        let y be real^2;
                        cases;
                        suppose y IN cball (Cx (&0),R) [case_hyp];
                        qed by ASM_SIMP_TAC [], part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, case_hyp;
                        suppose ~(y IN cball (Cx (&0),R)) [case_hyp2];
                          ~(y IN support (+) u (:real^2)) [first3] by ASM_MESON_TAC [SUBSET], part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, case_hyp2;
                          ~(y IN support (+) u (:real^2)) ==> norm (u y) <= M [second2]
                          proof
                            u y = vec 0 ==> norm (u y) <= M [sufficient14]
                            proof
                              assume u y = vec 0 [hyp9];
                            qed by (ASM_REWRITE_TAC [NORM_0] THEN ASM_REAL_ARITH_TAC), part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, case_hyp2, hyp9;
                          qed by REWRITE_TAC [support; IN_ELIM_THM; IN_UNIV; NEUTRAL_VECTOR_ADD], sufficient14;
                        qed by SUBGOAL_THEN
                          `~(y IN support (+) (u:complex->complex) (:complex))` MP_TAC, part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, case_hyp2, first3, second2;
                      end;
                    end;
                  qed by EXISTS_TAC `M:real`, part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient13;
                end;
                (exists b.
                     &0 < b /\ (forall x. x IN cball (Cx (&0),R) ==> norm (u x) <= b))
                ==> (exists M. &0 <= M /\ (forall y. norm (u y) <= M)) [sufficient11] by DISCH_THEN (X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC), part, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient12;
                bounded (IMAGE u (cball (Cx (&0),R)))
                ==> (exists M. &0 <= M /\ (forall y. norm (u y) <= M)) [sufficient10] by REWRITE_TAC [BOUNDED_POS; FORALL_IN_IMAGE], sufficient11;
              qed by DISCH_THEN ((o) MP_TAC (MATCH_MP COMPACT_IMP_BOUNDED)), part, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient10;
              (u continuous_on cball (Cx (&0),R) /\ compact (cball (Cx (&0),R))
               ==> compact (IMAGE u (cball (Cx (&0),R))))
              ==> (exists M. &0 <= M /\ (forall y. norm (u y) <= M)) [sufficient8] by ANTS_TAC, part, hyp2, hyp3, hyp4, hyp5, hyp6, first2, second;
            qed by MP_TAC
              (ISPECL [`u:complex->complex`; `cball(Cx(&0),R)`]
                 COMPACT_CONTINUOUS_IMAGE), part, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient8;
            (u continuous_on closure (:real^2) <=>
             (forall x e.
                  x IN closure (:real^2) /\ &0 < e
                  ==> (exists d.
                           &0 < d /\
                           (forall y.
                                y IN (:real^2) /\ dist (y,x) < d
                                ==> dist (u y,u x) < e))))
            ==> (exists M. &0 <= M /\ (forall y. norm (u y) <= M)) [sufficient6] by ASM_REWRITE_TAC [CLOSURE_UNIV; IN_UNIV], part, hyp2, hyp3, hyp4, hyp5, sufficient7;
          qed by MP_TAC
            (ISPECL [`u:complex->complex`; `(:complex)`]
               CONTINUOUS_ON_CLOSURE), part, hyp2, hyp3, hyp4, hyp5, sufficient6;
          now [second3]
            let M be real;
            assume &0 <= M [hyp10];
            assume forall y. norm (u y) <= M [hyp11];
            thus exists C.
                &0 <= C /\
                (forall w.
                     w IN K
                     ==> drop
                         (integral (:real^2) (\y. lift (norm (u y / (y - w))))) <=
                         C)
            proof
              forall w.
                  (\z. inv (z - w)) absolutely_integrable_on cball (Cx (&0),R + S) [fact2]
              proof
                let w be real^2;
                bounded (cball (Cx (&0),R + S)) /\ measurable (cball (Cx (&0),R + S)) [sufficient75] by REWRITE_TAC [BOUNDED_CBALL; MEASURABLE_CBALL];
              qed by MATCH_MP_TAC INV_ABSOLUTELY_INTEGRABLE_BOUNDED, sufficient75;
              set C = M * drop (integral (cball (Cx (&0),R + S)) (\z. lift (norm (inv z)))) [definition];
              M * drop (integral (cball (Cx (&0),R + S)) (\z. lift (norm (inv z)))) =
              C [fold] by SYM, definition;
              &0 <= C /\
              (forall w.
                   w IN K
                   ==> drop (integral (:real^2) (\y. lift (norm (u y / (y - w))))) <=
                       C) [sufficient15]
              proof
                thus &0 <= C
                proof
                  (\z. lift (norm (inv z))) integrable_on cball (Cx (&0),R + S) /\
                  (forall x.
                       x IN cball (Cx (&0),R + S)
                       ==> &0 <= drop ((\z. lift (norm (inv z))) x)) [sufficient72]
                  proof
                    thus (\z. lift (norm (inv z))) integrable_on cball (Cx (&0),R + S)
                    proof
                      (\z. inv (z - Cx (&0))) absolutely_integrable_on cball (Cx (&0),R + S) [fact4] by SPEC `Cx(&0)`, fact2;
                      (\z. inv z) absolutely_integrable_on cball (Cx (&0),R + S)
                      ==> (\z. lift (norm (inv z))) integrable_on cball (Cx (&0),R + S) [sufficient74] by DISCH_THEN
                        (fun th ->
                           ACCEPT_TAC
                             (MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE
                                (CONV_RULE (ONCE_DEPTH_CONV BETA_CONV)
                                   (MATCH_MP ABSOLUTELY_INTEGRABLE_NORM th)))), part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fold;
                      (\z. inv (z - Cx (&0))) absolutely_integrable_on cball (Cx (&0),R + S)
                      ==> (\z. lift (norm (inv z))) integrable_on cball (Cx (&0),R + S) [sufficient73] by REWRITE_TAC [COMPLEX_SUB_RZERO], sufficient74;
                    qed by MATCH_MP_TAC, sufficient73, fact4;
                    thus forall x.
                        x IN cball (Cx (&0),R + S)
                        ==> &0 <= drop ((\z. lift (norm (inv z))) x) by REWRITE_TAC [LIFT_DROP; NORM_POS_LE];
                  end;
                  &0 <= drop (integral (cball (Cx (&0),R + S)) (\z. lift (norm (inv z)))) [sufficient71] by MATCH_MP_TAC INTEGRAL_DROP_POS, sufficient72;
                  &0 <= M /\
                  &0 <= drop (integral (cball (Cx (&0),R + S)) (\z. lift (norm (inv z)))) [sufficient70] by ASM_REWRITE_TAC [], part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, sufficient71;
                  &0 <=
                  M * drop (integral (cball (Cx (&0),R + S)) (\z. lift (norm (inv z)))) [sufficient69] by MATCH_MP_TAC REAL_LE_MUL, sufficient70;
                qed by EXPAND_TAC "C", part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, sufficient69;
                thus forall w.
                    w IN K
                    ==> drop (integral (:real^2) (\y. lift (norm (u y / (y - w))))) <=
                        C
                proof
                  let w be real^2;
                  assume w IN K [hyp12];
                  integral (:real^2) (\y. lift (norm (u y / (y - w)))) =
                  integral (cball (Cx (&0),R)) (\y. lift (norm (u y / (y - w)))) [first4]
                  proof
                    now [sufficient19]
                      let y be real^2;
                      thus y IN (:real^2)
                      ==> (\x.
                               if x IN cball (Cx (&0),R)
                               then (\y. lift (norm (u y / (y - w)))) x
                               else vec 0)
                          y =
                          (\y. lift (norm (u y / (y - w)))) y
                      proof
                        (if y IN cball (Cx (&0),R) then lift (norm (u y / (y - w))) else vec 0) =
                        lift (norm (u y / (y - w))) [sufficient20]
                        proof
                          cases;
                          suppose y IN cball (Cx (&0),R) [case_hyp3];
                          qed by REWRITE_TAC, case_hyp3;
                          suppose ~(y IN cball (Cx (&0),R)) [case_hyp4];
                            u y = vec 0 [first5]
                            proof
                              ~(y IN support (+) u (:real^2)) [first6] by ASM_MESON_TAC [SUBSET], part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, case_hyp4;
                              ~(y IN support (+) u (:real^2)) ==> u y = vec 0 [second4] by REWRITE_TAC [support; IN_ELIM_THM; IN_UNIV; NEUTRAL_VECTOR_ADD];
                            qed by SUBGOAL_THEN
                              `~(y IN support (+) (u:complex->complex) (:complex))` MP_TAC, part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, case_hyp4, first6, second4;
                            vec 0 = lift (norm (vec 0 / (y - w))) [second5] by REWRITE_TAC
                              [COMPLEX_VEC_0;
                              complex_div;
                              COMPLEX_MUL_LZERO;
                              COMPLEX_NORM_CX;
                              REAL_ABS_NUM;
                              NORM_0;
                              LIFT_NUM];
                            vec 0 = lift (norm (u y / (y - w))) [reduced] by SUBGOAL_THEN `(u:complex->complex) y = vec 0` SUBST1_TAC, part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, case_hyp4, first5, second5;
                          qed by REWRITE_TAC, case_hyp4, reduced;
                        end;
                      qed by REWRITE_TAC [IN_UNIV], sufficient20;
                    end;
                    forall x.
                        x IN (:real^2)
                        ==> (\x.
                                 if x IN cball (Cx (&0),R)
                                 then (\y. lift (norm (u y / (y - w)))) x
                                 else vec 0)
                            x =
                            (\y. lift (norm (u y / (y - w)))) x [sufficient18] by X_GEN_TAC `y:complex`, part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, sufficient19;
                    integral (:real^2)
                    (\x.
                         if x IN cball (Cx (&0),R)
                         then (\y. lift (norm (u y / (y - w)))) x
                         else vec 0) =
                    integral (:real^2) (\y. lift (norm (u y / (y - w)))) [sufficient17] by MATCH_MP_TAC INTEGRAL_EQ, sufficient18;
                    integral (cball (Cx (&0),R)) (\y. lift (norm (u y / (y - w)))) =
                    integral (:real^2) (\y. lift (norm (u y / (y - w)))) [sufficient16] by GEN_REWRITE_TAC LAND_CONV [GSYM INTEGRAL_RESTRICT_UNIV], part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, sufficient17;
                  qed by CONV_TAC SYM_CONV, part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, sufficient16;
                  drop (integral (cball (Cx (&0),R)) (\y. lift (norm (u y / (y - w))))) <=
                  C [second6]
                  proof
                    drop (integral (cball (Cx (&0),R)) (\y. lift (norm (u y / (y - w))))) <=
                    M * drop (integral (cball (Cx (&0),R)) (\y. lift (norm (inv (y - w))))) [first7]
                    proof
                      exists y.
                          drop
                          (integral (cball (Cx (&0),R)) (\y. lift (norm (u y / (y - w))))) <=
                          y /\
                          y <=
                          M *
                          drop (integral (cball (Cx (&0),R)) (\y. lift (norm (inv (y - w))))) [sufficient21]
                      proof
                        take drop (integral (cball (Cx (&0),R)) (\y. lift (M * norm (inv (y - w)))));
                        thus drop (integral (cball (Cx (&0),R)) (\y. lift (norm (u y / (y - w))))) <=
                        drop (integral (cball (Cx (&0),R)) (\y. lift (M * norm (inv (y - w)))))
                        proof
                          (\y. lift (norm (u y / (y - w)))) integrable_on cball (Cx (&0),R) [branch]
                          proof
                            exists s.
                                (\y. u y / (y - w)) absolutely_integrable_on s /\
                                cball (Cx (&0),R) SUBSET s /\
                                lebesgue_measurable (cball (Cx (&0),R)) [sufficient30]
                            proof
                              take (:real^2);
                              (\y. u y / (y - w)) absolutely_integrable_on (:real^2) /\
                              lebesgue_measurable (cball (Cx (&0),R)) [sufficient31]
                              proof
                                thus (\y. u y / (y - w)) absolutely_integrable_on (:real^2)
                                proof
                                  u continuous_on (:real^2) /\ bounded (support (+) u (:real^2)) [sufficient33] by ASM_REWRITE_TAC [], part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, part2;
                                qed by MATCH_MP_TAC CAUCHY_KERNEL_ABSOLUTELY_INTEGRABLE, sufficient33;
                                thus lebesgue_measurable (cball (Cx (&0),R))
                                proof
                                  measurable (cball (Cx (&0),R)) [sufficient32] by REWRITE_TAC [MEASURABLE_CBALL];
                                qed by MATCH_MP_TAC MEASURABLE_IMP_LEBESGUE_MEASURABLE, sufficient32;
                              end;
                            qed by ASM_REWRITE_TAC [SUBSET_UNIV], part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, sufficient31;
                            (\y. u y / (y - w)) absolutely_integrable_on cball (Cx (&0),R) [sufficient29] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET, sufficient30;
                            (\y. lift (norm (u y / (y - w)))) absolutely_integrable_on
                            cball (Cx (&0),R) [sufficient28] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM, sufficient29;
                          qed by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, sufficient28;
                          (\y. lift (M * norm (inv (y - w)))) integrable_on cball (Cx (&0),R) [branch2]
                          proof
                            bounded (cball (Cx (&0),R)) /\ measurable (cball (Cx (&0),R)) [sufficient38] by REWRITE_TAC [BOUNDED_CBALL; MEASURABLE_CBALL];
                            (\y. inv (y - w)) absolutely_integrable_on cball (Cx (&0),R) [sufficient37] by MATCH_MP_TAC INV_ABSOLUTELY_INTEGRABLE_BOUNDED, sufficient38;
                            (\y. lift (norm (inv (y - w)))) absolutely_integrable_on
                            cball (Cx (&0),R) [sufficient36] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM, sufficient37;
                            (\y. lift (norm (inv (y - w)))) integrable_on cball (Cx (&0),R) [sufficient35] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, sufficient36;
                            (\y. M % lift (norm (inv (y - w)))) integrable_on cball (Cx (&0),R) [sufficient34] by MATCH_MP_TAC INTEGRABLE_CMUL, sufficient35;
                          qed by REWRITE_TAC [LIFT_CMUL], sufficient34;
                          forall x.
                              x IN cball (Cx (&0),R)
                              ==> drop ((\y. lift (norm (u y / (y - w)))) x) <=
                                  drop ((\y. lift (M * norm (inv (y - w)))) x) [branch3]
                          proof
                            now [sufficient39]
                              let y be real^2;
                              thus y IN cball (Cx (&0),R)
                              ==> drop ((\y. lift (norm (u y / (y - w)))) y) <=
                                  drop ((\y. lift (M * norm (inv (y - w)))) y)
                              proof
                                assume y IN cball (Cx (&0),R) [hyp13];
                                norm (u y) <= M /\ &0 <= norm (inv (y - w)) [sufficient42] by ASM_REWRITE_TAC [NORM_POS_LE], part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, hyp13;
                                norm (u y) * norm (inv (y - w)) <= M * norm (inv (y - w)) [sufficient41] by MATCH_MP_TAC REAL_LE_RMUL, sufficient42;
                                norm (u y / (y - w)) <= M * norm (inv (y - w)) [sufficient40] by REWRITE_TAC [complex_div; COMPLEX_NORM_MUL], sufficient41;
                              qed by REWRITE_TAC [LIFT_DROP], sufficient40;
                            end;
                          qed by X_GEN_TAC `y:complex`, part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, sufficient39;
                          (\y. lift (norm (u y / (y - w)))) integrable_on cball (Cx (&0),R) /\
                          (\y. lift (M * norm (inv (y - w)))) integrable_on cball (Cx (&0),R) /\
                          (forall x.
                               x IN cball (Cx (&0),R)
                               ==> drop ((\y. lift (norm (u y / (y - w)))) x) <=
                                   drop ((\y. lift (M * norm (inv (y - w)))) x)) [sufficient27] by REPEAT CONJ_TAC, part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, branch, branch2, branch3;
                        qed by MATCH_MP_TAC INTEGRAL_DROP_LE, sufficient27;
                        thus drop (integral (cball (Cx (&0),R)) (\y. lift (M * norm (inv (y - w))))) <=
                        M * drop (integral (cball (Cx (&0),R)) (\y. lift (norm (inv (y - w)))))
                        proof
                          bounded (cball (Cx (&0),R)) /\ measurable (cball (Cx (&0),R)) [sufficient26] by REWRITE_TAC [BOUNDED_CBALL; MEASURABLE_CBALL];
                          (\y. inv (y - w)) absolutely_integrable_on cball (Cx (&0),R) [sufficient25] by MATCH_MP_TAC INV_ABSOLUTELY_INTEGRABLE_BOUNDED, sufficient26;
                          (\y. lift (norm (inv (y - w)))) absolutely_integrable_on
                          cball (Cx (&0),R) [sufficient24] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM, sufficient25;
                          (\y. lift (norm (inv (y - w)))) integrable_on cball (Cx (&0),R) [sufficient23] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, sufficient24;
                          drop (integral (cball (Cx (&0),R)) (\y. M % lift (norm (inv (y - w))))) <=
                          M * drop (integral (cball (Cx (&0),R)) (\y. lift (norm (inv (y - w))))) [sufficient22] by SUBGOAL_THEN
                            `(\y:complex. lift(norm(inv(y - w)))) integrable_on cball(Cx(&0),R)`
                            (fun th ->
                               SIMP_TAC
                                 [CONV_RULE (ONCE_DEPTH_CONV BETA_CONV) (MATCH_MP INTEGRAL_CMUL th);
                                 DROP_CMUL;
                                 REAL_LE_REFL]), part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, sufficient23;
                        qed by REWRITE_TAC [LIFT_CMUL], sufficient22;
                      end;
                    qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient21;
                    M * drop (integral (cball (Cx (&0),R)) (\y. lift (norm (inv (y - w))))) <=
                    C [second7]
                    proof
                      cball (Cx (&0),R) SUBSET cball (w,R + S) [fact3]
                      proof
                        now [sufficient64]
                          let y be real^2;
                          thus y IN cball (Cx (&0),R) ==> y IN cball (w,R + S)
                          proof
                            assume y IN cball (Cx (&0),R) [hyp15];
                            w IN cball (Cx (&0),S) [first10] by ASM_MESON_TAC [SUBSET], part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, hyp15;
                            w IN cball (Cx (&0),S) ==> y IN cball (w,R + S) [second10]
                            proof
                              norm y <= R ==> norm w <= S ==> norm (w - y) <= R + S [sufficient67]
                              proof
                                assume norm y <= R [hyp16];
                                assume norm w <= S [hyp17];
                                dist (w,y) <= dist (w,Cx (&0)) + dist (Cx (&0),y)
                                ==> norm (w - y) <= R + S [sufficient68] by (REWRITE_TAC [dist; COMPLEX_SUB_RZERO; COMPLEX_SUB_LZERO; NORM_NEG] THEN ASM_REAL_ARITH_TAC), part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, hyp16, hyp17;
                              qed by MP_TAC
                                (ISPECL
                                   [`w:complex`; `Cx(&0)`; `y:complex`]
                                   DIST_TRIANGLE), part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, hyp16, hyp17, sufficient68;
                              y IN cball (Cx (&0),R) ==> norm w <= S ==> norm (w - y) <= R + S [sufficient66] by REWRITE_TAC [IN_CBALL; dist; COMPLEX_SUB_LZERO; NORM_NEG], sufficient67;
                              norm w <= S ==> norm (w - y) <= R + S [sufficient65] by MATCH_MP_TAC, sufficient66, hyp15;
                            qed by REWRITE_TAC [IN_CBALL; dist; COMPLEX_SUB_LZERO; NORM_NEG], sufficient65;
                          qed by SUBGOAL_THEN `w:complex IN cball(Cx(&0),S)` MP_TAC, part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, hyp15, first10, second10;
                        end;
                        forall x. x IN cball (Cx (&0),R) ==> x IN cball (w,R + S) [sufficient63] by X_GEN_TAC `y:complex`, part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, sufficient64;
                      qed by REWRITE_TAC [SUBSET], sufficient63;
                      M * drop (integral (cball (Cx (&0),R)) (\y. lift (norm (inv (y - w))))) <=
                      M * drop (integral (cball (w,R + S)) (\y. lift (norm (inv (y - w))))) [first8]
                      proof
                        (\y. lift (norm (inv (y - w)))) integrable_on cball (Cx (&0),R) /\
                        (\y. lift (norm (inv (y - w)))) integrable_on cball (w,R + S) [sufficient46]
                        proof
                          thus (\y. lift (norm (inv (y - w)))) integrable_on cball (Cx (&0),R)
                          proof
                            bounded (cball (Cx (&0),R)) /\ measurable (cball (Cx (&0),R)) [sufficient52] by REWRITE_TAC [BOUNDED_CBALL; MEASURABLE_CBALL];
                            (\y. inv (y - w)) absolutely_integrable_on cball (Cx (&0),R) [sufficient51] by MATCH_MP_TAC INV_ABSOLUTELY_INTEGRABLE_BOUNDED, sufficient52;
                            (\y. lift (norm (inv (y - w)))) absolutely_integrable_on
                            cball (Cx (&0),R) [sufficient50] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM, sufficient51;
                          qed by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, sufficient50;
                          thus (\y. lift (norm (inv (y - w)))) integrable_on cball (w,R + S)
                          proof
                            bounded (cball (w,R + S)) /\ measurable (cball (w,R + S)) [sufficient49] by REWRITE_TAC [BOUNDED_CBALL; MEASURABLE_CBALL];
                            (\y. inv (y - w)) absolutely_integrable_on cball (w,R + S) [sufficient48] by MATCH_MP_TAC INV_ABSOLUTELY_INTEGRABLE_BOUNDED, sufficient49;
                            (\y. lift (norm (inv (y - w)))) absolutely_integrable_on
                            cball (w,R + S) [sufficient47] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM, sufficient48;
                          qed by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, sufficient47;
                        end;
                        cball (Cx (&0),R) SUBSET cball (w,R + S) /\
                        (\y. lift (norm (inv (y - w)))) integrable_on cball (Cx (&0),R) /\
                        (\y. lift (norm (inv (y - w)))) integrable_on cball (w,R + S) /\
                        (forall x.
                             x IN cball (w,R + S)
                             ==> &0 <= drop ((\y. lift (norm (inv (y - w)))) x)) [sufficient45] by ASM_REWRITE_TAC [LIFT_DROP; NORM_POS_LE], part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, fact3, sufficient46;
                        drop (integral (cball (Cx (&0),R)) (\y. lift (norm (inv (y - w))))) <=
                        drop (integral (cball (w,R + S)) (\y. lift (norm (inv (y - w))))) [sufficient44] by MATCH_MP_TAC INTEGRAL_SUBSET_DROP_LE, sufficient45;
                        &0 <= M /\
                        drop (integral (cball (Cx (&0),R)) (\y. lift (norm (inv (y - w))))) <=
                        drop (integral (cball (w,R + S)) (\y. lift (norm (inv (y - w))))) [sufficient43] by ASM_REWRITE_TAC [], part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, fact3, sufficient44;
                      qed by MATCH_MP_TAC REAL_LE_LMUL, sufficient43;
                      M * drop (integral (cball (w,R + S)) (\y. lift (norm (inv (y - w))))) <=
                      C [second8]
                      proof
                        cball (w,R + S) = IMAGE (\z. w + z) (cball (Cx (&0),R + S)) [first9] by REWRITE_TAC [GSYM CBALL_TRANSLATION; COMPLEX_ADD_RID];
                        integral (IMAGE (\z. w + z) (cball (Cx (&0),R + S)))
                        (\y. lift (norm (inv (y - w)))) =
                        integral (cball (Cx (&0),R + S)) (\z. lift (norm (inv z))) [second9]
                        proof
                          now [sufficient59]
                            let z be real^2;
                            thus z IN cball (Cx (&0),R + S)
                            ==> (\z. lift (norm (inv ((w + z) - w)))) z =
                                (\z. lift (norm (inv z))) z
                            proof
                              assume z IN cball (Cx (&0),R + S) [hyp14];
                              inv ((w + z) - w) = inv z [sufficient62] by (AP_TERM_TAC THEN SIMPLE_COMPLEX_ARITH_TAC), part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, fact3, hyp14;
                              norm (inv ((w + z) - w)) = norm (inv z) [sufficient61] by AP_TERM_TAC, sufficient62;
                              lift (norm (inv ((w + z) - w))) = lift (norm (inv z)) [sufficient60] by AP_TERM_TAC, sufficient61;
                            qed by BETA_TAC, part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, fact3, hyp14, sufficient60;
                          end;
                          forall x.
                              x IN cball (Cx (&0),R + S)
                              ==> (\z. lift (norm (inv ((w + z) - w)))) x =
                                  (\z. lift (norm (inv z))) x [sufficient58] by X_GEN_TAC `z:complex`, part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, fact3, sufficient59;
                          integral (cball (Cx (&0),R + S)) (\z. lift (norm (inv ((w + z) - w)))) =
                          integral (cball (Cx (&0),R + S)) (\z. lift (norm (inv z))) [sufficient57] by MATCH_MP_TAC INTEGRAL_EQ, sufficient58;
                        qed by REWRITE_TAC [GSYM INTEGRAL_TRANSLATION], sufficient57;
                        integral (cball (w,R + S)) (\y. lift (norm (inv (y - w)))) =
                        integral (cball (Cx (&0),R + S)) (\z. lift (norm (inv z))) [sufficient56] by SUBGOAL_THEN
                          `cball(w:complex,R + S) = IMAGE (\z. w + z) (cball(Cx(&0),R + S))`
                          SUBST1_TAC, part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, fact3, first9, second9;
                        drop (integral (cball (w,R + S)) (\y. lift (norm (inv (y - w))))) =
                        drop (integral (cball (Cx (&0),R + S)) (\z. lift (norm (inv z)))) [sufficient55] by AP_TERM_TAC, sufficient56;
                        M * drop (integral (cball (w,R + S)) (\y. lift (norm (inv (y - w))))) =
                        M * drop (integral (cball (Cx (&0),R + S)) (\z. lift (norm (inv z)))) [sufficient54] by AP_TERM_TAC, sufficient55;
                        M * drop (integral (cball (w,R + S)) (\y. lift (norm (inv (y - w))))) =
                        C [sufficient53] by EXPAND_TAC "C", part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, fact3, sufficient54;
                      qed by SUBGOAL_THEN
                        `M * drop(integral (cball(w:complex,R + S))
                             (\y. lift(norm(inv(y - w))))) = C`
                        (fun th -> ASM_REWRITE_TAC [th; REAL_LE_REFL]), part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, fact3, sufficient53;
                    qed by SUBGOAL_THEN
                      `M * drop(integral (cball(Cx(&0),R))
                           (\y:complex. lift(norm(inv(y - w))))) <=
                         M * drop(integral (cball(w:complex,R + S))
                           (\y. lift(norm(inv(y - w)))))`
                      (fun th ->
                         thenl_
                           (then_
                              (then_ (MATCH_MP_TAC REAL_LE_TRANS)
                                 (EXISTS_TAC
                                    `M * drop(integral (cball(w:complex,R + S))
                             (\y. lift(norm(inv(y - w)))))`))
                              CONJ_TAC) [ACCEPT_TAC th; ALL_TAC]), part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, fact3, first8, second8;
                  qed by SUBGOAL_THEN
                    `drop(integral (cball(Cx(&0),R))
                         (\y:complex. lift(norm((u:complex->complex) y / (y - w))))) <=
                       M * drop(integral (cball(Cx(&0),R))
                         (\y:complex. lift(norm(inv(y - w)))))`
                    (fun th ->
                       thenl_
                         (then_
                            (then_ (MATCH_MP_TAC REAL_LE_TRANS)
                               (EXISTS_TAC
                                  `M * drop(integral (cball(Cx(&0),R))
                           (\y:complex. lift(norm(inv(y - w:complex)))))`))
                            CONJ_TAC) [ACCEPT_TAC th; ALL_TAC]), part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, first7, second7;
                qed by SUBGOAL_THEN
                  `integral (:complex) (\y. lift(norm((u:complex->complex) y / (y - w)))) =
                     integral (cball(Cx(&0),R)) (\y:complex. lift(norm(u y / (y - w))))`
                  SUBST1_TAC, part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, hyp12, first4, second6;
              end;
            qed by EXISTS_TAC `C:real`, part, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, fact2, fold, sufficient15;
          end;
        qed by SUBGOAL_THEN
          `?M. &0 <= M /\ !y:complex. norm((u:complex->complex) y) <= M`
          STRIP_ASSUME_TAC, part, hyp2, hyp3, hyp4, hyp5, first, second3;
      end;
      (exists r. &0 < r /\ K SUBSET cball (Cx (&0),r))
      ==> (exists C.
               &0 <= C /\
               (forall w.
                    w IN K
                    ==> drop
                        (integral (:real^2)
                        (\y. lift (norm (u y / (y - w))))) <=
                        C)) [sufficient4] by DISCH_THEN (X_CHOOSE_THEN `S:real` STRIP_ASSUME_TAC), part, hyp2, hyp3, sufficient5;
      bounded K
      ==> (exists C.
               &0 <= C /\
               (forall w.
                    w IN K
                    ==> drop
                        (integral (:real^2)
                        (\y. lift (norm (u y / (y - w))))) <=
                        C)) [sufficient3] by DISCH_THEN
        ((o) ((o) MP_TAC (SPEC `Cx(&0)`))
           (MATCH_MP BOUNDED_SUBSET_CBALL)), part, hyp2, hyp3, sufficient4;
    qed by MATCH_MP_TAC, sufficient3, fact;
  end;
  (exists r. &0 < r /\ support (+) u (:real^2) SUBSET cball (Cx (&0),r))
  ==> (exists C.
           &0 <= C /\
           (forall w.
                w IN K
                ==> drop
                    (integral (:real^2)
                    (\y. lift (norm (u y / (y - w))))) <=
                    C)) [sufficient] by DISCH_THEN (X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC), part, part3, sufficient2;
qed by FIRST_X_ASSUM
  ((o) ((o) MP_TAC (SPEC `Cx(&0)`))
     (MATCH_MP BOUNDED_SUBSET_CBALL)), part, part2, part3, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Measurability of the weighted Cauchy kernel norm integral on [0,1].       *)
(* Uses dominated convergence to show continuity and convergence of          *)
(* truncated integrals, then MEASURABLE_ON_LIMIT + MEASURABLE_ON_DROP_MUL.   *)
(* ------------------------------------------------------------------------- *)

let SUPPORT_BOUNDED_OUTSIDE = Miz3_inline.prove
 (`!(u:real^M->real^N) R y.
    (!z. z IN support (+) u (:real^M) ==> norm z <= R) /\
    norm(y) > R ==> u y = vec 0`,
  ("@binding:100/green.ml:960:4:SUPPORT_BOUNDED_OUTSIDE:0", {miz|!(u:real^M->real^N) R y. ((forall z. z IN support (+) u (:real^M) ==> norm z <= R) /\ norm y > R
==> u y = vec 0)
proof
  let u be real^M->real^N;
  let R be real;
  let y be real^M;
  assume (forall z. z IN support (+) u (:real^M) ==> norm z <= R) /\ norm y > R [hyp];
  forall z. z IN support (+) u (:real^M) ==> norm z <= R [part] by MESON_TAC, hyp;
  norm y > R [part2] by MESON_TAC, hyp;
  cases;
  suppose u y = vec 0 [case_hyp];
  qed by ASM_REWRITE_TAC [], case_hyp;
  suppose ~(u y = vec 0) [case_hyp2];
    y IN support (+) u (:real^M) ==> norm y <= R [fact] by SPEC `y:real^M`, part;
    ~(~(u y = vec 0) ==> norm y <= R) [sufficient3] by (ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC), part2, case_hyp2;
    (y IN support (+) u (:real^M) ==> norm y <= R) ==> false [sufficient2] by REWRITE_TAC [IN_SUPPORT; IN_UNIV; NEUTRAL_VECTOR_ADD], sufficient3;
    false [sufficient] by MATCH_MP_TAC, sufficient2, fact;
  qed by ASM_REWRITE_TAC [], part, part2, case_hyp2, sufficient;
end;
|miz}));;

let CAUCHY_KERNEL_NORM_TRUNC_INTEGRABLE = Miz3_inline.prove
 (`!u:complex->complex w:complex n:num.
    u continuous_on (:complex) /\ bounded(support (+) u (:complex))
    ==> (\y. lift(real_min (norm(u y / (y - w))) (&n)))
        integrable_on (:complex)`,
  ("@binding:100/green.ml:970:4:CAUCHY_KERNEL_NORM_TRUNC_INTEGRABLE:0", {miz|!u w n. (u continuous_on (:real^2) /\ bounded (support (+) u (:real^2))
==> (\y. lift (min (norm (u y / (y - w))) (&n))) integrable_on
    (:real^2))
proof
  let u be real^2->real^2;
  let w be real^2;
  let n be num;
  assume u continuous_on (:real^2) /\ bounded (support (+) u (:real^2)) [hyp];
  exists g.
      (\y. lift (min (norm (u y / (y - w))) (&n))) measurable_on
      (:real^2) /\
      g integrable_on (:real^2) /\
      (forall x.
           x IN (:real^2)
           ==> norm ((\y. lift (min (norm (u y / (y - w))) (&n))) x) <=
               drop (g x)) [sufficient]
  proof
    take \y. lift (norm (u y / (y - w)));
    (\y. lift (min (norm (u y / (y - w))) (&n))) measurable_on (:real^2) [branch]
    proof
      (\y. lift (norm (u y / (y - w)))) measurable_on (:real^2) [fact]
      proof
        (\y. u y / (y - w)) absolutely_integrable_on (:real^2) [sufficient6] by MATCH_MP_TAC CAUCHY_KERNEL_ABSOLUTELY_INTEGRABLE, hyp;
        (\y. lift (norm (u y / (y - w)))) integrable_on (:real^2) [sufficient5] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_LIFT_NORM_INTEGRABLE, sufficient6;
      qed by MATCH_MP_TAC INTEGRABLE_IMP_MEASURABLE, sufficient5;
      (\y. lift (min (norm (u y / (y - w))) (&n))) =
      (\y. lambda i. min (lift (norm (u y / (y - w)))$i) (lift (&n)$i)) [first]
      proof
        now [sufficient3]
          let y be real^2;
          thus lift (min (norm (u y / (y - w))) (&n)) =
          (lambda i. min (lift (norm (u y / (y - w)))$i) (lift (&n)$i)) by (SIMP_TAC [CART_EQ; LAMBDA_BETA; DIMINDEX_1; FORALL_1] THEN REWRITE_TAC [GSYM drop; LIFT_DROP; real_min]), hyp, fact;
        end;
        forall x.
            lift (min (norm (u x / (x - w))) (&n)) =
            (lambda i. min (lift (norm (u x / (x - w)))$i) (lift (&n)$i)) [sufficient2] by X_GEN_TAC `y:complex`, hyp, fact, sufficient3;
      qed by REWRITE_TAC [FUN_EQ_THM], sufficient2;
      (\y.
           ((lambda i. min (lift (norm (u y / (y - w)))$i) (lift (&n)$i)) :real^1)) measurable_on
      (:real^2) [second]
      proof
        (\y. lift (norm (u y / (y - w)))) measurable_on (:real^2) /\
        (\y. lift (&n)) measurable_on (:real^2) [sufficient4] by ASM_REWRITE_TAC [MEASURABLE_ON_CONST], fact;
      qed by MATCH_MP_TAC MEASURABLE_ON_MIN, sufficient4;
    qed by SUBGOAL_THEN
      `(\y:complex. lift(real_min (norm(u y / (y - w))) (&n))) =
          (\y. (lambda i. min (lift(norm(u y / (y - w)))$i) (lift(&n)$i)):real^1)`
      SUBST1_TAC, hyp, fact, first, second;
    (\y. lift (norm (u y / (y - w)))) integrable_on (:real^2) [branch2]
    proof
      (\y. u y / (y - w)) absolutely_integrable_on (:real^2) [sufficient7] by MATCH_MP_TAC CAUCHY_KERNEL_ABSOLUTELY_INTEGRABLE, hyp;
    qed by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_LIFT_NORM_INTEGRABLE, sufficient7;
    forall x.
        x IN (:real^2)
        ==> norm ((\y. lift (min (norm (u y / (y - w))) (&n))) x) <=
            drop ((\y. lift (norm (u y / (y - w)))) x) [branch3]
    proof
      now [sufficient8]
        let y be real^2;
        thus y IN (:real^2)
        ==> norm ((\y. lift (min (norm (u y / (y - w))) (&n))) y) <=
            drop ((\y. lift (norm (u y / (y - w)))) y)
        proof
          abs (if norm (u y / (y - w)) <= &n then norm (u y / (y - w)) else &n) <=
          norm (u y / (y - w)) [sufficient9]
          proof
            cases;
            suppose norm (u y / (y - w)) <= &n [case_hyp];
            qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_ABS_NORM; REAL_LE_REFL]), hyp, case_hyp;
            suppose ~(norm (u y / (y - w)) <= &n) [case_hyp2];
              abs (&n) <= norm (u y / (y - w)) [reduced] by ASM_REAL_ARITH_TAC, case_hyp2;
            qed by REWRITE_TAC, case_hyp2, reduced;
          end;
        qed by REWRITE_TAC [IN_UNIV; NORM_LIFT; LIFT_DROP; real_min], sufficient9;
      end;
    qed by X_GEN_TAC `y:complex`, hyp, sufficient8;
  qed by REPEAT CONJ_TAC, hyp, branch, branch2, branch3;
qed by MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, sufficient;
|miz}));;

let CAUCHY_KERNEL_NORM_TRUNC_CONTINUOUS = Miz3_inline.prove
 (`!u:complex->complex n:num.
    u continuous_on (:complex) /\ bounded(support (+) u (:complex))
    ==> (\w. integral (:complex)
               (\y. lift(real_min (norm(u y / (y - w))) (&n))))
        continuous_on (:complex)`,
  ("@binding:100/green.ml:993:4:CAUCHY_KERNEL_NORM_TRUNC_CONTINUOUS:0", {miz|!u n. (u continuous_on (:real^2) /\ bounded (support (+) u (:real^2))
==> (\w.
         integral (:real^2)
         (\y. lift (min (norm (u y / (y - w))) (&n)))) continuous_on
    (:real^2))
proof
  let u be real^2->real^2;
  let n be num;
  assume u continuous_on (:real^2) /\ bounded (support (+) u (:real^2)) [hyp];
  u continuous_on (:real^2) [part] by MESON_TAC, hyp;
  bounded (support (+) u (:real^2)) [part2] by MESON_TAC, hyp;
  now [sufficient2]
    let w be num->real^2;
    let w0 be real^2;
    thus (w --> w0) sequentially
    ==> ((\x.
              integral (:real^2)
              (\y. lift (min (norm (u y / (y - w x))) (&n)))) -->
         integral (:real^2) (\y. lift (min (norm (u y / (y - w0))) (&n))))
        sequentially
    proof
      assume (w --> w0) sequentially [hyp2];
      now [sufficient4]
        let R be real;
        assume &0 < R [hyp3];
        assume forall x. x IN support (+) u (:real^2) ==> norm x <= R [hyp4];
        thus ((\x.
              integral (:real^2) (\y. lift (min (norm (u y / (y - w x))) (&n)))) -->
         integral (:real^2) (\y. lift (min (norm (u y / (y - w0))) (&n))))
        sequentially
        proof
          forall k.
              (\y. lift (min (norm (u y / (y - w k))) (&n))) integrable_on
              (:real^2) [fact]
          proof
            let k be num;
          qed by MATCH_MP_TAC CAUCHY_KERNEL_NORM_TRUNC_INTEGRABLE, hyp;
          (\y. if y IN cball (vec 0,R) then lift (&n) else vec 0) integrable_on
          (:real^2) [fact2]
          proof
            exists s.
                (forall x.
                     ~(x IN s)
                     ==> (\y. if y IN cball (vec 0,R) then lift (&n) else vec 0) x =
                         vec 0) /\
                s SUBSET (:real^2) /\
                (\y. if y IN cball (vec 0,R) then lift (&n) else vec 0) integrable_on
                s [sufficient24]
            proof
              take (cball :real^2#real->real^2->bool) (vec 0,R);
              forall x.
                  ~(x IN (cball :real^2#real->real^2->bool) (vec 0,R))
                  ==> (\y.
                           if y IN (cball :real^2#real->real^2->bool) (vec 0,R)
                           then lift (&n)
                           else vec 0)
                      x =
                      vec 0 [branch]
              proof
                now [sufficient25]
                  let y be real^2;
                  thus ~(y IN cball (vec 0,R))
                  ==> (\y. if y IN cball (vec 0,R) then lift (&n) else vec 0) y = vec 0
                  proof
                    ~(y IN cball (vec 0,R))
                    ==> (if y IN cball (vec 0,R) then lift (&n) else vec 0) = vec 0 [sufficient26]
                    proof
                      assume ~(y IN cball (vec 0,R)) [hyp7];
                    qed by ASM_REWRITE_TAC [], part, part2, hyp2, hyp3, hyp4, fact, hyp7;
                  qed by REWRITE_TAC [], sufficient26;
                end;
              qed by X_GEN_TAC `y:complex`, part, part2, hyp2, hyp3, hyp4, fact, sufficient25;
              cball (vec 0,R) SUBSET (:real^2) [branch2] by REWRITE_TAC [SUBSET_UNIV];
              (\y.
                   if y IN (cball :real^2#real->real^2->bool) (vec 0,R)
                   then lift (&n)
                   else vec 0) integrable_on
              (cball :real^2#real->real^2->bool) (vec 0,R) [branch3]
              proof
                exists f.
                    (forall x.
                         x IN (cball :real^2#real->real^2->bool) (vec 0,R)
                         ==> f x =
                             (\y.
                                  if y IN (cball :real^2#real->real^2->bool) (vec 0,R)
                                  then lift (&n)
                                  else vec 0)
                             x) /\
                    f integrable_on (cball :real^2#real->real^2->bool) (vec 0,R) [sufficient27]
                proof
                  take \(y :real^2). lift (&n);
                  thus forall x.
                      x IN (cball :real^2#real->real^2->bool) (vec 0,R)
                      ==> (\y. lift (&n)) x =
                          (\y.
                               if y IN (cball :real^2#real->real^2->bool) (vec 0,R)
                               then lift (&n)
                               else vec 0)
                          x
                  proof
                    now [sufficient28]
                      let y be real^2;
                      thus y IN cball (vec 0,R)
                      ==> (\y. lift (&n)) y =
                          (\y. if y IN cball (vec 0,R) then lift (&n) else vec 0) y
                      proof
                        assume y IN cball (vec 0,R) [hyp8];
                      qed by (BETA_TAC THEN ASM_REWRITE_TAC []), part, part2, hyp2, hyp3, hyp4, fact, hyp8;
                    end;
                  qed by X_GEN_TAC `y:complex`, part, part2, hyp2, hyp3, hyp4, fact, sufficient28;
                  thus (\y. lift (&n)) integrable_on
                  (cball :real^2#real->real^2->bool) (vec 0,R) by REWRITE_TAC [INTEGRABLE_ON_CONST; MEASURABLE_CBALL];
                end;
              qed by MATCH_MP_TAC INTEGRABLE_EQ, sufficient27;
            qed by REPEAT CONJ_TAC, part, part2, hyp2, hyp3, hyp4, fact, branch, branch2, branch3;
          qed by MATCH_MP_TAC INTEGRABLE_ON_SUPERSET, sufficient24;
          forall k y.
              ~(y = w0)
              ==> norm (lift (min (norm (u y / (y - w k))) (&n))) <=
                  drop (if y IN cball (vec 0,R) then lift (&n) else vec 0) [fact3]
          proof
            let k be num;
            let y be real^2;
            assume ~(y = w0) [hyp6];
            abs (min (norm (u y / (y - w k))) (&n)) <=
            drop (if y IN cball (vec 0,R) then lift (&n) else vec 0) [sufficient15]
            proof
              cases;
              suppose y IN cball (vec 0,R) [case_hyp];
                abs
                (if norm (u y / (y - w k)) <= &n then norm (u y / (y - w k)) else &n) <=
                &n [sufficient17]
                proof
                  cases;
                  suppose norm (u y / (y - w k)) <= &n [case_hyp2];
                    abs (norm (u y / (y - w k))) <= &n [reduced] by (REWRITE_TAC [REAL_ABS_NORM] THEN ASM_REAL_ARITH_TAC), part, part2, hyp2, hyp3, hyp4, fact, fact2, hyp6, case_hyp, case_hyp2;
                  qed by REWRITE_TAC, case_hyp2, reduced;
                  suppose ~(norm (u y / (y - w k)) <= &n) [case_hyp3];
                    abs (&n) <= &n [reduced2] by ASM_REAL_ARITH_TAC;
                  qed by REWRITE_TAC, case_hyp3, reduced2;
                end;
                abs (min (norm (u y / (y - w k))) (&n)) <= &n [sufficient16] by REWRITE_TAC [real_min], sufficient17;
              qed by ASM_REWRITE_TAC [LIFT_DROP], part, part2, hyp2, hyp3, hyp4, fact, fact2, hyp6, case_hyp, sufficient16;
              suppose ~(y IN cball (vec 0,R)) [case_hyp4];
                u y = vec 0 [first2]
                proof
                  ~(y IN cball (vec 0,R)) ==> norm y > R [sufficient22] by (REWRITE_TAC [IN_CBALL_0] THEN ASM_REAL_ARITH_TAC), part, part2, hyp2, hyp3, hyp4, fact, fact2, hyp6;
                  norm y > R [sufficient21] by MATCH_MP_TAC, sufficient22, case_hyp4;
                  (norm y > R ==> u y = vec 0) ==> u y = vec 0 [sufficient20] by DISCH_THEN MATCH_MP_TAC, part, part2, hyp2, hyp3, hyp4, fact, fact2, hyp6, case_hyp4, sufficient21;
                  ((forall z. z IN support (+) u (:real^2) ==> norm z <= R) /\ norm y > R
                   ==> u y = vec 0)
                  ==> u y = vec 0 [sufficient19] by ASM_REWRITE_TAC [], part, part2, hyp2, hyp3, hyp4, fact, fact2, hyp6, case_hyp4, sufficient20;
                qed by MP_TAC
                  (ISPECL
                     [`u:complex->complex`;
                     `R:real`;
                     `y:complex`] SUPPORT_BOUNDED_OUTSIDE), part, part2, hyp2, hyp3, hyp4, fact, fact2, hyp6, case_hyp4, sufficient19;
                abs (min (norm (vec 0 / (y - w k))) (&n)) <= &0 [second2]
                proof
                  abs (if &0 <= &n then &0 else &n) <= &0 [sufficient23] by REAL_ARITH_TAC, part, part2, hyp2, hyp3, hyp4, fact, fact2, hyp6, case_hyp4;
                qed by REWRITE_TAC
                  [complex_div;
                  COMPLEX_VEC_0;
                  COMPLEX_MUL_LZERO;
                  COMPLEX_NORM_CX;
                  REAL_ABS_NUM;
                  real_min], sufficient23;
                abs (min (norm (u y / (y - w k))) (&n)) <= &0 [sufficient18] by SUBGOAL_THEN `(u:complex->complex) y = vec 0` SUBST1_TAC, part, part2, hyp2, hyp3, hyp4, fact, fact2, hyp6, case_hyp4, first2, second2;
              qed by ASM_REWRITE_TAC [DROP_VEC], part, part2, hyp2, hyp3, hyp4, fact, fact2, hyp6, case_hyp4, sufficient18;
            end;
          qed by REWRITE_TAC [NORM_LIFT], sufficient15;
          forall y.
              ~(y = w0)
              ==> ((\k. lift (min (norm (u y / (y - w k))) (&n))) -->
                   lift (min (norm (u y / (y - w0))) (&n)))
                  sequentially [fact4]
          proof
            let y be real^2;
            assume ~(y = w0) [hyp5];
            forall z.
                lift (min (norm (u y / (y - z))) (&n)) =
                (lambda i. min (lift (norm (u y / (y - z)))$i) (lift (&n)$i)) [first]
            proof
              let z be real^2;
            qed by (SIMP_TAC [CART_EQ; LAMBDA_BETA; DIMINDEX_1; FORALL_1] THEN REWRITE_TAC [GSYM drop; LIFT_DROP; real_min]), part, part2, hyp2, hyp3, hyp4, fact, fact2, fact3, hyp5;
            ((\k. lambda i. min (lift (norm (u y / (y - w k)))$i) (lift (&n)$i)) -->
             ((lambda i. min (lift (norm (u y / (y - w0)))$i) (lift (&n)$i)) :real^1))
            sequentially [second]
            proof
              ((\k. lift (norm (u y / (y - w k)))) --> lift (norm (u y / (y - w0))))
              sequentially /\
              ((\k. lift (&n)) --> lift (&n)) sequentially [sufficient9]
              proof
                thus ((\k. lift (norm (u y / (y - w k)))) --> lift (norm (u y / (y - w0))))
                sequentially
                proof
                  ((\k. u y) --> u y) sequentially /\
                  ((\k. inv (y - w k)) --> inv (y - w0)) sequentially [sufficient12]
                  proof
                    thus ((\k. u y) --> u y) sequentially by REWRITE_TAC [LIM_CONST];
                    thus ((\k. inv (y - w k)) --> inv (y - w0)) sequentially
                    proof
                      ((\k. y - w k) --> y - w0) sequentially /\ ~(y - w0 = Cx (&0)) [sufficient13]
                      proof
                        thus ((\k. y - w k) --> y - w0) sequentially
                        proof
                          ((\k. y) --> y) sequentially /\ (w --> w0) sequentially [sufficient14] by (REWRITE_TAC [LIM_CONST] THEN ASM_REWRITE_TAC []), part, part2, hyp2, hyp3, hyp4, fact, fact2, fact3, hyp5;
                        qed by MATCH_MP_TAC LIM_SUB, sufficient14;
                        thus ~(y - w0 = Cx (&0)) by (REWRITE_TAC [COMPLEX_SUB_0] THEN ASM_MESON_TAC []), part, part2, hyp2, hyp3, hyp4, fact, fact2, fact3, hyp5;
                      end;
                    qed by MATCH_MP_TAC LIM_COMPLEX_INV, sufficient13;
                  end;
                  ((\k. u y * inv (y - w k)) --> u y * inv (y - w0)) sequentially [sufficient11] by MATCH_MP_TAC LIM_COMPLEX_MUL, sufficient12;
                  ((\k. u y / (y - w k)) --> u y / (y - w0)) sequentially [sufficient10] by REWRITE_TAC [complex_div], sufficient11;
                qed by MATCH_MP_TAC LIM_NORM, sufficient10;
                thus ((\k. lift (&n)) --> lift (&n)) sequentially by REWRITE_TAC [LIM_CONST];
              end;
            qed by MATCH_MP_TAC LIM_MIN, sufficient9;
          qed by SUBGOAL_THEN
            `!z:complex. lift(real_min (norm((u:complex->complex) (y:complex) / (y - z))) (&(n:num))) =
                 (lambda i. min (lift(norm(u y / (y - z)))$i) (lift(&n)$i)):real^1`
            (fun th -> REWRITE_TAC [th]), part, part2, hyp2, hyp3, hyp4, fact, fact2, fact3, hyp5, first, second;
          (\y. lift (min (norm (u y / (y - w0))) (&n))) integrable_on (:real^2) /\
          ((\k.
                integral (:real^2) (\y. lift (min (norm (u y / (y - w k))) (&n)))) -->
           integral (:real^2) (\y. lift (min (norm (u y / (y - w0))) (&n))))
          sequentially
          ==> ((\x.
                    integral (:real^2)
                    (\y. lift (min (norm (u y / (y - w x))) (&n)))) -->
               integral (:real^2) (\y. lift (min (norm (u y / (y - w0))) (&n))))
              sequentially [sufficient8] by DISCH_THEN (fun th -> ACCEPT_TAC (CONJUNCT2 th)), part, part2, hyp2, hyp3, hyp4, fact, fact2, fact3, fact4;
          ((forall k.
                (\y. lift (min (norm (u y / (y - w k))) (&n))) integrable_on
                (:real^2)) /\
           (\y. if y IN cball (vec 0,R) then lift (&n) else vec 0) integrable_on
           (:real^2) /\
           negligible {w0} /\
           (forall k x.
                ~(x = w0)
                ==> norm (lift (min (norm (u x / (x - w k))) (&n))) <=
                    drop (if x IN cball (vec 0,R) then lift (&n) else vec 0)) /\
           (forall x.
                ~(x = w0)
                ==> ((\k. lift (min (norm (u x / (x - w k))) (&n))) -->
                     lift (min (norm (u x / (x - w0))) (&n)))
                    sequentially)
           ==> (\y. lift (min (norm (u y / (y - w0))) (&n))) integrable_on
               (:real^2) /\
               ((\k.
                     integral (:real^2)
                     (\y. lift (min (norm (u y / (y - w k))) (&n)))) -->
                integral (:real^2) (\y. lift (min (norm (u y / (y - w0))) (&n))))
               sequentially)
          ==> ((\x.
                    integral (:real^2)
                    (\y. lift (min (norm (u y / (y - w x))) (&n)))) -->
               integral (:real^2) (\y. lift (min (norm (u y / (y - w0))) (&n))))
              sequentially [sufficient7] by DISCH_THEN
            (fun th ->
               then_ (then_ (ASM_REWRITE_TAC []) (MP_TAC th))
                 (ASM_REWRITE_TAC [NEGLIGIBLE_SING])), part, part2, hyp2, hyp3, hyp4, fact, fact2, fact3, fact4, sufficient8;
          ((forall k.
                (\y. lift (min (norm (u y / (y - w k))) (&n))) integrable_on
                (:real^2)) /\
           (\y. if y IN cball (vec 0,R) then lift (&n) else vec 0) integrable_on
           (:real^2) /\
           negligible {w0} /\
           (forall k x.
                x IN (:real^2) DIFF {w0}
                ==> norm (lift (min (norm (u x / (x - w k))) (&n))) <=
                    drop (if x IN cball (vec 0,R) then lift (&n) else vec 0)) /\
           (forall x.
                x IN (:real^2) DIFF {w0}
                ==> ((\k. lift (min (norm (u x / (x - w k))) (&n))) -->
                     lift (min (norm (u x / (x - w0))) (&n)))
                    sequentially)
           ==> (\y. lift (min (norm (u y / (y - w0))) (&n))) integrable_on
               (:real^2) /\
               ((\k.
                     integral (:real^2)
                     (\y. lift (min (norm (u y / (y - w k))) (&n)))) -->
                integral (:real^2) (\y. lift (min (norm (u y / (y - w0))) (&n))))
               sequentially)
          ==> ((\x.
                    integral (:real^2)
                    (\y. lift (min (norm (u y / (y - w x))) (&n)))) -->
               integral (:real^2) (\y. lift (min (norm (u y / (y - w0))) (&n))))
              sequentially [sufficient6] by REWRITE_TAC [IN_UNIV; IN_DIFF; IN_SING], sufficient7;
          ((forall k.
                (\k y. lift (min (norm (u y / (y - w k))) (&n))) k integrable_on
                (:real^2)) /\
           (\y. if y IN cball (vec 0,R) then lift (&n) else vec 0) integrable_on
           (:real^2) /\
           negligible {w0} /\
           (forall k x.
                x IN (:real^2) DIFF {w0}
                ==> norm ((\k y. lift (min (norm (u y / (y - w k))) (&n))) k x) <=
                    drop
                    ((\y. if y IN cball (vec 0,R) then lift (&n) else vec 0) x)) /\
           (forall x.
                x IN (:real^2) DIFF {w0}
                ==> ((\k. (\k y. lift (min (norm (u y / (y - w k))) (&n))) k x) -->
                     (\y. lift (min (norm (u y / (y - w0))) (&n))) x)
                    sequentially)
           ==> (\y. lift (min (norm (u y / (y - w0))) (&n))) integrable_on
               (:real^2) /\
               ((\k.
                     integral (:real^2)
                     ((\k y. lift (min (norm (u y / (y - w k))) (&n))) k)) -->
                integral (:real^2) (\y. lift (min (norm (u y / (y - w0))) (&n))))
               sequentially)
          ==> ((\x.
                    integral (:real^2)
                    (\y. lift (min (norm (u y / (y - w x))) (&n)))) -->
               integral (:real^2) (\y. lift (min (norm (u y / (y - w0))) (&n))))
              sequentially [sufficient5] by CONV_TAC (LAND_CONV (DEPTH_CONV BETA_CONV)), part, part2, hyp2, hyp3, hyp4, fact, fact2, fact3, fact4, sufficient6;
        qed by MP_TAC
          (ISPECL
             [`\k:num. \y:complex.
               lift(real_min (norm((u:complex->complex) y / (y - (w:num->complex) k))) (&(n:num)))`;
             `\y:complex.
               lift(real_min (norm((u:complex->complex) y / (y - w0:complex))) (&(n:num)))`;
             `\y:complex.
               if y IN cball(vec 0:complex, R:real) then lift(&(n:num)) else vec 0`;
             `(:complex)`;
             `{w0:complex}`] DOMINATED_CONVERGENCE_AE), part, part2, hyp2, hyp3, hyp4, fact, fact2, fact3, fact4, sufficient5;
      end;
      (exists b.
           &0 < b /\ (forall x. x IN support (+) u (:real^2) ==> norm x <= b))
      ==> ((\x.
                integral (:real^2)
                (\y. lift (min (norm (u y / (y - w x))) (&n)))) -->
           integral (:real^2) (\y. lift (min (norm (u y / (y - w0))) (&n))))
          sequentially [sufficient3] by DISCH_THEN (X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC), part, part2, hyp2, sufficient4;
    qed by FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [BOUNDED_POS])), part, part2, hyp2, sufficient3;
  end;
  forall x a.
      (x --> a) sequentially
      ==> ((\x'.
                integral (:real^2)
                (\y. lift (min (norm (u y / (y - x x'))) (&n)))) -->
           integral (:real^2)
           (\y. lift (min (norm (u y / (y - a))) (&n))))
          sequentially [sufficient] by MAP_EVERY X_GEN_TAC [`w:num->complex`; `w0:complex`], part, part2, sufficient2;
qed by REWRITE_TAC [CONTINUOUS_ON_SEQUENTIALLY; IN_UNIV; o_DEF], sufficient;
|miz}));;

let CAUCHY_KERNEL_NORM_TRUNC_CONVERGES = Miz3_inline.prove
 (`!u:complex->complex w:complex.
    u continuous_on (:complex) /\ bounded(support (+) u (:complex))
    ==> ((\n. integral (:complex)
               (\y. lift(real_min (norm(u y / (y - w))) (&n))))
         --> integral (:complex)
               (\y. lift(norm(u y / (y - w))))) sequentially`,
  ("@binding:100/green.ml:1084:4:CAUCHY_KERNEL_NORM_TRUNC_CONVERGES:0", {miz|!u w. (u continuous_on (:real^2) /\ bounded (support (+) u (:real^2))
==> ((\n.
          integral (:real^2)
          (\y. lift (min (norm (u y / (y - w))) (&n)))) -->
     integral (:real^2) (\y. lift (norm (u y / (y - w)))))
    sequentially)
proof
  let u be real^2->real^2;
  let w be real^2;
  assume u continuous_on (:real^2) /\ bounded (support (+) u (:real^2)) [hyp];
  (forall k.
       (\y. lift (min (norm (u y / (y - w))) (&k))) integrable_on
       (:real^2)) /\
  (\y. lift (norm (u y / (y - w)))) integrable_on (:real^2) /\
  (forall k x.
       norm (lift (min (norm (u x / (x - w))) (&k))) <=
       drop (lift (norm (u x / (x - w))))) /\
  (forall x.
       ((\k. lift (min (norm (u x / (x - w))) (&k))) -->
        lift (norm (u x / (x - w))))
       sequentially) [first]
  proof
    forall k.
        (\y. lift (min (norm (u y / (y - w))) (&k))) integrable_on
        (:real^2) [branch]
    proof
      let k be num;
    qed by MATCH_MP_TAC CAUCHY_KERNEL_NORM_TRUNC_INTEGRABLE, hyp;
    (\y. lift (norm (u y / (y - w)))) integrable_on (:real^2) [branch2]
    proof
      (\y. u y / (y - w)) absolutely_integrable_on (:real^2) [sufficient4] by MATCH_MP_TAC CAUCHY_KERNEL_ABSOLUTELY_INTEGRABLE, hyp;
    qed by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_LIFT_NORM_INTEGRABLE, sufficient4;
    forall k x.
        norm (lift (min (norm (u x / (x - w))) (&k))) <=
        drop (lift (norm (u x / (x - w)))) [branch3]
    proof
      let k be num;
      let x be real^2;
      abs (if norm (u x / (x - w)) <= &k then norm (u x / (x - w)) else &k) <=
      norm (u x / (x - w)) [sufficient5]
      proof
        cases;
        suppose norm (u x / (x - w)) <= &k [case_hyp];
        qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_ABS_NORM; REAL_LE_REFL]), hyp, case_hyp;
        suppose ~(norm (u x / (x - w)) <= &k) [case_hyp2];
          abs (&k) <= norm (u x / (x - w)) [reduced] by ASM_REAL_ARITH_TAC, case_hyp2;
        qed by REWRITE_TAC, case_hyp2, reduced;
      end;
    qed by REWRITE_TAC [NORM_LIFT; LIFT_DROP; real_min], sufficient5;
    forall x.
        ((\k. lift (min (norm (u x / (x - w))) (&k))) -->
         lift (norm (u x / (x - w))))
        sequentially [branch4]
    proof
      now [sufficient6]
        let y be real^2;
        thus ((\k. lift (min (norm (u y / (y - w))) (&k))) -->
         lift (norm (u y / (y - w))))
        sequentially
        proof
          (exists n. norm (u y / (y - w)) <= &n)
          ==> (exists N.
                   forall n.
                       N <= n
                       ==> lift (min (norm (u y / (y - w))) (&n)) =
                           lift (norm (u y / (y - w)))) [sufficient9]
          proof
            assume exists n. norm (u y / (y - w)) <= &n [given];
            consider N such that norm (u y / (y - w)) <= &N [given_fact] by MESON_TAC, given;
            now [sufficient11]
              let k be num;
              thus N <= k
              ==> lift (min (norm (u y / (y - w))) (&k)) =
                  lift (norm (u y / (y - w)))
              proof
                assume N <= k [hyp2];
                (if norm (u y / (y - w)) <= &k then norm (u y / (y - w)) else &k) =
                norm (u y / (y - w)) [sufficient13]
                proof
                  cases;
                  suppose norm (u y / (y - w)) <= &k [case_hyp3];
                  qed by REWRITE_TAC, case_hyp3;
                  suppose ~(norm (u y / (y - w)) <= &k) [case_hyp4];
                    &k < norm (u y / (y - w)) ==> &k = norm (u y / (y - w)) [sufficient15]
                    proof
                      assume &k < norm (u y / (y - w)) [hyp3];
                      N <= k ==> &k = norm (u y / (y - w)) [sufficient16] by (REWRITE_TAC [GSYM REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC), hyp, given_fact, hyp3;
                    qed by MATCH_MP_TAC, sufficient16, hyp2;
                    ~(norm (u y / (y - w)) <= &k) ==> &k = norm (u y / (y - w)) [sufficient14] by REWRITE_TAC [REAL_NOT_LE], sufficient15;
                    &k = norm (u y / (y - w)) [reduced2] by MATCH_MP_TAC, sufficient14, case_hyp4;
                  qed by REWRITE_TAC, case_hyp4, reduced2;
                end;
                min (norm (u y / (y - w))) (&k) = norm (u y / (y - w)) [sufficient12] by REWRITE_TAC [real_min], sufficient13;
              qed by AP_TERM_TAC, sufficient12;
            end;
            forall n.
                N <= n
                ==> lift (min (norm (u y / (y - w))) (&n)) =
                    lift (norm (u y / (y - w))) [sufficient10] by X_GEN_TAC `k:num`, hyp, given_fact, sufficient11;
          qed by EXISTS_TAC `N:num`, hyp, given_fact, sufficient10;
          exists N.
              forall n.
                  N <= n
                  ==> lift (min (norm (u y / (y - w))) (&n)) =
                      lift (norm (u y / (y - w))) [sufficient8] by MP_TAC
            (SPEC `norm((u:complex->complex) y / (y - w:complex))`
               REAL_ARCH_SIMPLE), hyp, sufficient9;
          eventually
          (\x.
               (\k. lift (min (norm (u y / (y - w))) (&k))) x =
               lift (norm (u y / (y - w))))
          sequentially [sufficient7] by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY], sufficient8;
        qed by MATCH_MP_TAC LIM_EVENTUALLY, sufficient7;
      end;
    qed by X_GEN_TAC `y:complex`, hyp, sufficient6;
  qed by REPEAT CONJ_TAC, hyp, branch, branch2, branch3, branch4;
  (\y. lift (norm (u y / (y - w)))) integrable_on (:real^2) /\
  ((\k. integral (:real^2) (\y. lift (min (norm (u y / (y - w))) (&k)))) -->
   integral (:real^2) (\y. lift (norm (u y / (y - w)))))
  sequentially
  ==> ((\n.
            integral (:real^2)
            (\y. lift (min (norm (u y / (y - w))) (&n)))) -->
       integral (:real^2) (\y. lift (norm (u y / (y - w)))))
      sequentially [second] by STRIP_TAC, hyp;
  ((forall k.
        (\y. lift (min (norm (u y / (y - w))) (&k))) integrable_on
        (:real^2)) /\
   (\y. lift (norm (u y / (y - w)))) integrable_on (:real^2) /\
   (forall k x.
        norm (lift (min (norm (u x / (x - w))) (&k))) <=
        drop (lift (norm (u x / (x - w))))) /\
   (forall x.
        ((\k. lift (min (norm (u x / (x - w))) (&k))) -->
         lift (norm (u x / (x - w))))
        sequentially)
   ==> (\y. lift (norm (u y / (y - w)))) integrable_on (:real^2) /\
       ((\k.
             integral (:real^2)
             (\y. lift (min (norm (u y / (y - w))) (&k)))) -->
        integral (:real^2) (\y. lift (norm (u y / (y - w)))))
       sequentially)
  ==> ((\n.
            integral (:real^2)
            (\y. lift (min (norm (u y / (y - w))) (&n)))) -->
       integral (:real^2) (\y. lift (norm (u y / (y - w)))))
      sequentially [sufficient3] by ANTS_TAC, hyp, first, second;
  ((forall k.
        (\y. lift (min (norm (u y / (y - w))) (&k))) integrable_on
        (:real^2)) /\
   (\y. lift (norm (u y / (y - w)))) integrable_on (:real^2) /\
   negligible ({} :real^2->bool) /\
   (forall k x.
        x IN (:real^2) DIFF ({} :real^2->bool)
        ==> norm (lift (min (norm (u x / (x - w))) (&k))) <=
            drop (lift (norm (u x / (x - w))))) /\
   (forall x.
        x IN (:real^2) DIFF ({} :real^2->bool)
        ==> ((\k. lift (min (norm (u x / (x - w))) (&k))) -->
             lift (norm (u x / (x - w))))
            sequentially)
   ==> (\y. lift (norm (u y / (y - w)))) integrable_on (:real^2) /\
       ((\k.
             integral (:real^2)
             (\y. lift (min (norm (u y / (y - w))) (&k)))) -->
        integral (:real^2) (\y. lift (norm (u y / (y - w)))))
       sequentially)
  ==> ((\n.
            integral (:real^2)
            (\y. lift (min (norm (u y / (y - w))) (&n)))) -->
       integral (:real^2) (\y. lift (norm (u y / (y - w)))))
      sequentially [sufficient2] by REWRITE_TAC [IN_UNIV; IN_DIFF; NOT_IN_EMPTY; NEGLIGIBLE_EMPTY], sufficient3;
  ((forall k.
        (\k y. lift (min (norm (u y / (y - w))) (&k))) k integrable_on
        (:real^2)) /\
   (\y. lift (norm (u y / (y - w)))) integrable_on (:real^2) /\
   negligible ({} :real^2->bool) /\
   (forall k x.
        x IN (:real^2) DIFF ({} :real^2->bool)
        ==> norm ((\k y. lift (min (norm (u y / (y - w))) (&k))) k x) <=
            drop ((\y. lift (norm (u y / (y - w)))) x)) /\
   (forall x.
        x IN (:real^2) DIFF ({} :real^2->bool)
        ==> ((\k. (\k y. lift (min (norm (u y / (y - w))) (&k))) k x) -->
             (\y. lift (norm (u y / (y - w)))) x)
            sequentially)
   ==> (\y. lift (norm (u y / (y - w)))) integrable_on (:real^2) /\
       ((\k.
             integral (:real^2)
             ((\k y. lift (min (norm (u y / (y - w))) (&k))) k)) -->
        integral (:real^2) (\y. lift (norm (u y / (y - w)))))
       sequentially)
  ==> ((\n.
            integral (:real^2)
            (\y. lift (min (norm (u y / (y - w))) (&n)))) -->
       integral (:real^2) (\y. lift (norm (u y / (y - w)))))
      sequentially [sufficient] by CONV_TAC (LAND_CONV (DEPTH_CONV BETA_CONV)), hyp, sufficient2;
qed by MP_TAC
  (ISPECL
     [`\k:num. \y:complex.
       lift(real_min (norm((u:complex->complex) y / (y - w:complex))) (&k))`;
     `\y:complex.
       lift(norm((u:complex->complex) y / (y - w:complex)))`;
     `\y:complex.
       lift(norm((u:complex->complex) y / (y - w:complex)))`;
     `(:complex)`;
     `{}:complex->bool`] DOMINATED_CONVERGENCE_AE), hyp, sufficient;
|miz}));;

let CAUCHY_KERNEL_WEIGHTED_MEASURABLE = Miz3_inline.prove
 (`!u:complex->complex g:real^1->complex.
    u continuous_on (:complex) /\ bounded(support (+) u (:complex)) /\
    g absolutely_continuous_on interval[vec 0,vec 1]
    ==> (\x. norm(vector_derivative g (at x)) %
             integral (:complex) (\y. lift(norm(u y / (y - g x)))))
        measurable_on interval[vec 0, vec 1]`,
  ("@binding:100/green.ml:1132:4:CAUCHY_KERNEL_WEIGHTED_MEASURABLE:0", {miz|!u g. (u continuous_on (:real^2) /\
bounded (support (+) u (:real^2)) /\
g absolutely_continuous_on interval [vec 0,vec 1]
==> (\x.
         norm (vector_derivative g (at x)) %
         integral (:real^2) (\y. lift (norm (u y / (y - g x))))) measurable_on
    interval [vec 0,vec 1])
proof
  let u be real^2->real^2;
  let g be real^1->real^2;
  assume (u continuous_on (:real^2) /\
  bounded (support (+) u (:real^2)) /\
  g absolutely_continuous_on interval [vec 0,vec 1]) [hyp];
  (\x.
       norm (vector_derivative g (at x)) %
       integral (:real^2) (\y. lift (norm (u y / (y - g x))))) =
  (\x.
       drop ((\x. lift (norm (vector_derivative g (at x)))) x) %
       (\x. integral (:real^2) (\y. lift (norm (u y / (y - g x))))) x) [first] by REWRITE_TAC [FUN_EQ_THM; LIFT_DROP];
  ((\x.
       drop ((\x. lift (norm (vector_derivative g (at x)))) x) %
       (\x. integral (:real^2) (\y. lift (norm (u y / (y - g x))))) x) measurable_on
  interval [vec 0,vec 1]) [second]
  proof
    ((\x. lift (norm (vector_derivative g (at x)))) measurable_on
    interval [vec 0,vec 1] /\
    (\x. integral (:real^2) (\y. lift (norm (u y / (y - g x))))) measurable_on
    interval [vec 0,vec 1]) [sufficient]
    proof
      thus ((\x. lift (norm (vector_derivative g (at x)))) measurable_on
      interval [vec 0,vec 1])
      proof
        ((\x. vector_derivative g (at x)) absolutely_integrable_on
        interval [vec 0,vec 1]) [sufficient15] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_VECTOR_DERIVATIVE_ABSOLUTELY_CONTINUOUS, hyp;
        ((\x. vector_derivative g (at x)) integrable_on interval [vec 0,vec 1]) [sufficient14] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, sufficient15;
        ((\x. vector_derivative g (at x)) measurable_on interval [vec 0,vec 1]) [sufficient13] by MATCH_MP_TAC INTEGRABLE_IMP_MEASURABLE, sufficient14;
      qed by MATCH_MP_TAC MEASURABLE_ON_NORM, sufficient13;
      thus ((\x. integral (:real^2) (\y. lift (norm (u y / (y - g x))))) measurable_on
      interval [vec 0,vec 1])
      proof
        (forall n.
             (\x.
                  integral (:real^2)
                  (\y. lift (min (norm (u y / (y - g x))) (&n)))) measurable_on
             interval [vec 0,vec 1]) /\
        (forall x.
             x IN interval [vec 0,vec 1]
             ==> ((\n.
                       integral (:real^2)
                       (\y. lift (min (norm (u y / (y - g x))) (&n)))) -->
                  integral (:real^2) (\y. lift (norm (u y / (y - g x)))))
                 sequentially) [sufficient4]
        proof
          thus (forall n.
              (\x.
                   integral (:real^2)
                   (\y. lift (min (norm (u y / (y - g x))) (&n)))) measurable_on
              interval [vec 0,vec 1])
          proof
            now [sufficient6]
              let nn be num;
              thus ((\x.
                   integral (:real^2) (\y. lift (min (norm (u y / (y - g x))) (&nn)))) measurable_on
              interval [vec 0,vec 1])
              proof
                (\x.
                     integral (:real^2) (\y. lift (min (norm (u y / (y - g x))) (&nn)))) =
                (\w. integral (:real^2) (\y. lift (min (norm (u y / (y - w))) (&nn)))) o
                g [first2] by REWRITE_TAC [o_DEF];
                ((\w. integral (:real^2) (\y. lift (min (norm (u y / (y - w))) (&nn)))) o
                g continuous_on
                interval [vec 0,vec 1]) [second2]
                proof
                  g continuous_on interval [vec 0,vec 1] /\
                  (\w. integral (:real^2) (\y. lift (min (norm (u y / (y - w))) (&nn)))) continuous_on
                  IMAGE g (interval [vec 0,vec 1]) [sufficient9]
                  proof
                    thus (g continuous_on interval [vec 0,vec 1]) by ASM_MESON_TAC [ABSOLUTELY_CONTINUOUS_IMP_PATH; path], hyp;
                    thus (\w. integral (:real^2) (\y. lift (min (norm (u y / (y - w))) (&nn)))) continuous_on
                    IMAGE g (interval [vec 0,vec 1])
                    proof
                      exists s.
                          (\w.
                               integral (:real^2)
                               (\y. lift (min (norm (u y / (y - w))) (&nn)))) continuous_on
                          s /\
                          IMAGE g (interval [vec 0,vec 1]) SUBSET s [sufficient10]
                      proof
                        take (:real^2);
                        u continuous_on (:real^2) /\ bounded (support (+) u (:real^2)) [sufficient12] by ASM_REWRITE_TAC [], hyp;
                        (\w. integral (:real^2) (\y. lift (min (norm (u y / (y - w))) (&nn)))) continuous_on
                        (:real^2) [sufficient11] by MATCH_MP_TAC CAUCHY_KERNEL_NORM_TRUNC_CONTINUOUS, sufficient12;
                      qed by REWRITE_TAC [SUBSET_UNIV], sufficient11;
                    qed by MATCH_MP_TAC CONTINUOUS_ON_SUBSET, sufficient10;
                  end;
                qed by MATCH_MP_TAC CONTINUOUS_ON_COMPOSE, sufficient9;
                ((\x.
                     integral (:real^2) (\y. lift (min (norm (u y / (y - g x))) (&nn)))) continuous_on
                interval [vec 0,vec 1]) [sufficient8] by SUBGOAL_THEN
                  `(\x:real^1. integral (:complex)
                           (\y:complex. lift(real_min (norm((u:complex->complex) y / (y - (g:real^1->complex) x))) (&nn)))) =
                         (\w. integral (:complex)
                           (\y. lift(real_min (norm(u y / (y - w))) (&nn)))) o g`
                  SUBST1_TAC, hyp, first2, second2;
                (\x.
                     integral (:real^2) (\y. lift (min (norm (u y / (y - g x))) (&nn)))) continuous_on
                (interval :(real^1#real^1)list->real^1->bool) [vec 0,vec 1] /\
                closed ((interval :(real^1#real^1)list->real^1->bool) [vec 0,vec 1]) [sufficient7] by REWRITE_TAC [CLOSED_INTERVAL], sufficient8;
              qed by MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_CLOSED_SUBSET, sufficient7;
            end;
          qed by X_GEN_TAC `nn:num`, hyp, sufficient6;
          thus forall x.
              x IN interval [vec 0,vec 1]
              ==> ((\n.
                        integral (:real^2)
                        (\y. lift (min (norm (u y / (y - g x))) (&n)))) -->
                   integral (:real^2) (\y. lift (norm (u y / (y - g x)))))
                  sequentially
          proof
            let x be real^1;
            assume (x IN interval [vec 0,vec 1]) [hyp2];
            (u continuous_on (:real^2) /\ bounded (support (+) u (:real^2))
             ==> ((\n.
                       integral (:real^2)
                       (\y. lift (min (norm (u y / (y - g x))) (&n)))) -->
                  integral (:real^2) (\y. lift (norm (u y / (y - g x)))))
                 sequentially)
            ==> ((\n.
                      integral (:real^2)
                      (\y. lift (min (norm (u y / (y - g x))) (&n)))) -->
                 integral (:real^2) (\y. lift (norm (u y / (y - g x)))))
                sequentially [sufficient5] by ASM_REWRITE_TAC [], hyp;
          qed by MP_TAC
            (ISPECL
               [`u:complex->complex`; `(g:real^1->complex) x`]
               CAUCHY_KERNEL_NORM_TRUNC_CONVERGES), hyp, hyp2, sufficient5;
        end;
        (forall n.
             (\x.
                  integral (:real^2)
                  (\y. lift (min (norm (u y / (y - g x))) (&n)))) measurable_on
             interval [vec 0,vec 1]) /\
        negligible ({} :real^1->bool) /\
        (forall x.
             x IN interval [vec 0,vec 1] DIFF ({} :real^1->bool)
             ==> ((\n.
                       (\n x.
                            integral (:real^2)
                            (\y. lift (min (norm (u y / (y - g x))) (&n))))
                       n
                       x) -->
                  (\x. integral (:real^2) (\y. lift (norm (u y / (y - g x)))))
                  x)
                 sequentially) [sufficient3] by REWRITE_TAC [NEGLIGIBLE_EMPTY; IN_DIFF; NOT_IN_EMPTY; IN_UNIV], sufficient4;
        (forall n.
             (\n x.
                  integral (:real^2)
                  (\y. lift (min (norm (u y / (y - g x))) (&n))))
             n measurable_on
             interval [vec 0,vec 1]) /\
        negligible ({} :real^1->bool) /\
        (forall x.
             x IN interval [vec 0,vec 1] DIFF ({} :real^1->bool)
             ==> ((\n.
                       (\n x.
                            integral (:real^2)
                            (\y. lift (min (norm (u y / (y - g x))) (&n))))
                       n
                       x) -->
                  (\x. integral (:real^2) (\y. lift (norm (u y / (y - g x)))))
                  x)
                 sequentially) [sufficient2] by CONV_TAC (LAND_CONV (DEPTH_CONV BETA_CONV)), hyp, sufficient3;
      qed by MATCH_MP_TAC
        (ISPECL
           [`\n:num. \x:real^1. integral (:complex)
               (\y:complex. lift(real_min (norm((u:complex->complex) y / (y - (g:real^1->complex) x))) (&n)))`;
           `\x:real^1. integral (:complex)
               (\y:complex. lift(norm((u:complex->complex) y / (y - (g:real^1->complex) x))))`;
           `interval[vec 0:real^1, vec 1]`;
           `{}:real^1->bool`] MEASURABLE_ON_LIMIT), sufficient2;
    end;
  qed by MATCH_MP_TAC MEASURABLE_ON_DROP_MUL, sufficient;
qed by SUBGOAL_THEN
  `(\x. norm(vector_derivative (g:real^1->complex) (at x)) %
          integral (:complex) (\y. lift(norm((u:complex->complex) y / (y - g x))))) =
     (\x. drop((\x. lift(norm(vector_derivative g (at x)))) x) %
          (\x. integral (:complex) (\y. lift(norm(u y / (y - g x))))) x)`
  SUBST1_TAC, hyp, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Fubini exchange: swap path integral and area integral.                    *)
(* Uses FUBINI_INTEGRAL_SWAP on the product space real^1 x complex.          *)
(* LMUL integrability handled via INTEGRAL_SPIKE + NEGLIGIBLE_AC_PATH.       *)
(* ------------------------------------------------------------------------- *)

(* AC path image is negligible (measure zero in R^2)                         *)
let NEGLIGIBLE_ABSOLUTELY_CONTINUOUS_PATH_IMAGE = Miz3_inline.prove
 (`!g:real^1->complex.
    g absolutely_continuous_on interval[vec 0,vec 1]
    ==> negligible(path_image g)`,
  ("@binding:100/green.ml:1192:4:NEGLIGIBLE_ABSOLUTELY_CONTINUOUS_PATH_IMAGE:0", {miz|!(g:real^1->real^2). (g absolutely_continuous_on interval [vec 0,vec 1]
==> negligible (path_image g))
proof
  let g be real^1->real^2;
  assume (g absolutely_continuous_on interval [vec 0,vec 1]) [hyp];
  2 <= dimindex (:2) [sufficient3] by (REWRITE_TAC [DIMINDEX_2] THEN ARITH_TAC), hyp;
  2 <= dimindex (:2) /\
  g absolutely_continuous_on
  (interval :(real^1#real^1)list->real^1->bool) [vec 0,vec 1] /\
  is_interval
  ((interval :(real^1#real^1)list->real^1->bool) [vec 0,vec 1]) [sufficient2] by ASM_REWRITE_TAC [IS_INTERVAL_INTERVAL], hyp, sufficient3;
  negligible (IMAGE g (interval [vec 0,vec 1])) [sufficient] by MATCH_MP_TAC NEGLIGIBLE_ABSOLUTELY_CONTINUOUS_IMAGE_LOWDIM, sufficient2;
qed by REWRITE_TAC [path_image], sufficient;
|miz}));;

let PATH_INTEGRABLE_CONTINUOUS_ABSOLUTELY_CONTINUOUS = Miz3_inline.prove
 (`!f:complex->complex g:real^1->complex.
    f continuous_on path_image g /\
    g absolutely_continuous_on interval[vec 0,vec 1]
    ==> f path_integrable_on g`,
  ("@binding:100/green.ml:1202:4:PATH_INTEGRABLE_CONTINUOUS_ABSOLUTELY_CONTINUOUS:0", {miz|forall f g.
    f continuous_on path_image g /\
    g absolutely_continuous_on interval [vec 0,vec 1]
    ==> f path_integrable_on g
proof
  let f be real^2->real^2;
  let g be real^1->real^2;
  assume (f continuous_on path_image g /\
  g absolutely_continuous_on interval [vec 0,vec 1]) [hyp];
  f continuous_on path_image g [part] by MESON_TAC, hyp;
  (g absolutely_continuous_on interval [vec 0,vec 1]) [part2] by MESON_TAC, hyp;
  (g has_bounded_variation_on interval [vec 0,vec 1]) [fact]
  proof
    g absolutely_continuous_on
    (interval :(real^1#real^1)list->real^1->bool) [vec 0,vec 1] /\
    bounded ((interval :(real^1#real^1)list->real^1->bool) [vec 0,vec 1]) [sufficient23] by ASM_REWRITE_TAC [BOUNDED_INTERVAL], part2;
  qed by MATCH_MP_TAC ABSOLUTELY_CONTINUOUS_ON_IMP_HAS_BOUNDED_VARIATION_ON, sufficient23;
  (exists f' s.
      negligible s /\
      (forall x.
           x IN interval [vec 0,vec 1] DIFF s
           ==> (g has_vector_derivative f' x) (at x)) /\
      f' absolutely_integrable_on interval [vec 0,vec 1]) [fact2] by MATCH_MP ABSOLUTELY_INTEGRABLE_BOUNDED_VARIATION_DERIVATIVE, fact;
  now [sufficient4]
    let s be real^1->bool;
    let gd be real^1->real^2;
    thus (negligible s /\
    (forall x.
         x IN interval [vec 0,vec 1] DIFF s
         ==> (g has_vector_derivative gd x) (at x)) /\
    gd absolutely_integrable_on interval [vec 0,vec 1]
    ==> (\x. f (g x) * vector_derivative g (at x)) integrable_on
        interval [vec 0,vec 1])
    proof
      assume (negligible s /\
      (forall x.
           x IN interval [vec 0,vec 1] DIFF s
           ==> (g has_vector_derivative gd x) (at x)) /\
      gd absolutely_integrable_on interval [vec 0,vec 1]) [hyp2];
      negligible s [part3] by MESON_TAC, hyp2;
      forall x.
          x IN interval [vec 0,vec 1] DIFF s
          ==> (g has_vector_derivative gd x) (at x) [part4] by MESON_TAC, hyp2;
      (gd absolutely_integrable_on interval [vec 0,vec 1]) [part5] by MESON_TAC, hyp2;
      path g [fact3] by (REWRITE_TAC [path] THEN ASM_MESON_TAC [ABSOLUTELY_CONTINUOUS_ON_IMP_CONTINUOUS; IS_INTERVAL_INTERVAL]), part, part2, fact, part3, part4, part5;
      ((\t. f (g t)) continuous_on interval [vec 0,vec 1]) [fact4]
      proof
        g continuous_on interval [vec 0,vec 1] /\
        f continuous_on IMAGE g (interval [vec 0,vec 1]) [sufficient22]
        proof
          thus (g continuous_on interval [vec 0,vec 1]) by ASM_MESON_TAC [path], part, part2, fact, part3, part4, part5, fact3;
          thus f continuous_on IMAGE g (interval [vec 0,vec 1]) by ASM_MESON_TAC [CONTINUOUS_ON_SUBSET; path_image; IMAGE_o; SUBSET_REFL], part, part2, fact, part3, part4, part5, fact3;
        end;
        (f o g continuous_on interval [vec 0,vec 1]) [sufficient21] by MATCH_MP_TAC CONTINUOUS_ON_COMPOSE, sufficient22;
      qed by REWRITE_TAC [GSYM o_DEF], sufficient21;
      ((\t. f (g t) * gd t) integrable_on interval [vec 0,vec 1]) [fact5]
      proof
        (\t. f (g t)) measurable_on interval [vec 0,vec 1] /\
        bounded (IMAGE (\t. f (g t)) (interval [vec 0,vec 1])) [sufficient17]
        proof
          thus ((\t. f (g t)) measurable_on interval [vec 0,vec 1])
          proof
            (\t. f (g t)) continuous_on
            (interval :(real^1#real^1)list->real^1->bool) [vec 0,vec 1] /\
            closed ((interval :(real^1#real^1)list->real^1->bool) [vec 0,vec 1]) [sufficient20] by ASM_REWRITE_TAC [CLOSED_INTERVAL], part, part2, fact, part3, part4, part5, fact3, fact4;
          qed by MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_CLOSED_SUBSET, sufficient20;
          thus bounded (IMAGE (\t. f (g t)) (interval [vec 0,vec 1]))
          proof
            (\t. f (g t)) continuous_on
            (interval :(real^1#real^1)list->real^1->bool) [vec 0,vec 1] /\
            compact ((interval :(real^1#real^1)list->real^1->bool) [vec 0,vec 1]) [sufficient19] by ASM_REWRITE_TAC [COMPACT_INTERVAL], part, part2, fact, part3, part4, part5, fact3, fact4;
            compact (IMAGE (\t. f (g t)) (interval [vec 0,vec 1])) [sufficient18] by MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE, sufficient19;
          qed by MATCH_MP_TAC COMPACT_IMP_BOUNDED, sufficient18;
        end;
        (bilinear (*) /\
        (\t. f (g t)) measurable_on interval [vec 0,vec 1] /\
        bounded (IMAGE (\t. f (g t)) (interval [vec 0,vec 1])) /\
        gd absolutely_integrable_on interval [vec 0,vec 1]) [sufficient16] by ASM_REWRITE_TAC [BILINEAR_COMPLEX_MUL], part, part2, fact, part3, part4, part5, fact3, fact4, sufficient17;
        ((\t. f (g t) * gd t) absolutely_integrable_on interval [vec 0,vec 1]) [sufficient15] by MATCH_MP_TAC
          (ISPEC `( * ):complex->complex->complex`
             ABSOLUTELY_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT), sufficient16;
      qed by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, sufficient15;
      now [sufficient10]
        let t be real^1;
        thus t IN interval [vec 0,vec 1] DIFF s
        ==> f (g t) * vector_derivative g (at t) = f (g t) * gd t
        proof
          t IN interval [vec 0,vec 1] /\ ~(t IN s)
          ==> f (g t) * vector_derivative g (at t) = f (g t) * gd t [sufficient11]
          proof
            assume t IN interval [vec 0,vec 1] /\ ~(t IN s) [hyp3];
            (t IN interval [vec 0,vec 1]) [part6] by MESON_TAC, hyp3;
            ~(t IN s) [part7] by MESON_TAC, hyp3;
            t IN interval [vec 0,vec 1] DIFF s [sufficient14] by ASM_REWRITE_TAC [IN_DIFF], part, part2, fact, part3, part5, fact3, fact4, fact5, part6, part7;
            (g has_vector_derivative gd t) (at t) [sufficient13] by FIRST_X_ASSUM MATCH_MP_TAC, part, part2, fact, part3, part4, part5, fact3, fact4, fact5, part6, part7, sufficient14;
            vector_derivative g (at t) = gd t [sufficient12] by MATCH_MP_TAC VECTOR_DERIVATIVE_AT, sufficient13;
          qed by AP_TERM_TAC, sufficient12;
        qed by REWRITE_TAC [IN_DIFF], sufficient11;
      end;
      forall x.
          x IN interval [vec 0,vec 1] DIFF s
          ==> f (g x) * vector_derivative g (at x) = f (g x) * gd x [sufficient9] by X_GEN_TAC `t:real^1`, part, part2, fact, part3, part4, part5, fact3, fact4, fact5, sufficient10;
      ((negligible s /\
       (forall x.
            x IN interval [vec 0,vec 1] DIFF s
            ==> f (g x) * vector_derivative g (at x) = f (g x) * gd x)) /\
      (\x. f (g x) * gd x) integrable_on interval [vec 0,vec 1]) [sufficient8] by ASM_REWRITE_TAC [], part, part2, fact, part3, part4, part5, fact3, fact4, fact5, sufficient9;
      (((negligible s /\
        (forall x.
             x IN interval [vec 0,vec 1] DIFF s
             ==> f (g x) * vector_derivative g (at x) = f (g x) * gd x)) /\
       (\t. f (g t) * gd t) integrable_on interval [vec 0,vec 1]
       ==> (\t. f (g t) * vector_derivative g (at t)) integrable_on
           interval [vec 0,vec 1])
      ==> (\x. f (g x) * vector_derivative g (at x)) integrable_on
          interval [vec 0,vec 1]) [sufficient7] by DISCH_THEN MATCH_MP_TAC, part, part2, fact, part3, part4, part5, fact3, fact4, fact5, sufficient8;
      ((negligible s /\
       (forall x.
            x IN interval [vec 0,vec 1] DIFF s
            ==> f (g x) * vector_derivative g (at x) = f (g x) * gd x)
       ==> (\t. f (g t) * gd t) integrable_on interval [vec 0,vec 1]
       ==> (\t. f (g t) * vector_derivative g (at t)) integrable_on
           interval [vec 0,vec 1])
      ==> (\x. f (g x) * vector_derivative g (at x)) integrable_on
          interval [vec 0,vec 1]) [sufficient6] by REWRITE_TAC [IMP_IMP], sufficient7;
      ((negligible s /\
       (forall x.
            x IN interval [vec 0,vec 1] DIFF s
            ==> (\t. f (g t) * vector_derivative g (at t)) x =
                (\t. f (g t) * gd t) x)
       ==> (\t. f (g t) * gd t) integrable_on interval [vec 0,vec 1]
       ==> (\t. f (g t) * vector_derivative g (at t)) integrable_on
           interval [vec 0,vec 1])
      ==> (\x. f (g x) * vector_derivative g (at x)) integrable_on
          interval [vec 0,vec 1]) [sufficient5] by CONV_TAC (LAND_CONV (DEPTH_CONV BETA_CONV)), part, part2, fact, part3, part4, part5, fact3, fact4, fact5, sufficient6;
    qed by MP_TAC
      (ISPECL
         [`\t. (f:complex->complex)((g:real^1->complex) t) *
              (gd:real^1->complex) t`;
         `\t. (f:complex->complex)((g:real^1->complex) t) *
              vector_derivative g (at t)`;
         `s:real^1->bool`;
         `interval[vec 0:real^1,vec 1]`] INTEGRABLE_SPIKE), part, part2, fact, part3, part4, part5, fact3, fact4, fact5, sufficient5;
  end;
  (forall f' s.
      negligible s /\
      (forall x.
           x IN interval [vec 0,vec 1] DIFF s
           ==> (g has_vector_derivative f' x) (at x)) /\
      f' absolutely_integrable_on interval [vec 0,vec 1]
      ==> (\x. f (g x) * vector_derivative g (at x)) integrable_on
          interval [vec 0,vec 1]) [sufficient3] by MAP_EVERY X_GEN_TAC
    [`gd:real^1->complex`; `s:real^1->bool`], part, part2, fact, sufficient4;
  ((exists f' s.
       negligible s /\
       (forall x.
            x IN interval [vec 0,vec 1] DIFF s
            ==> (g has_vector_derivative f' x) (at x)) /\
       f' absolutely_integrable_on interval [vec 0,vec 1])
  ==> (\x. f (g x) * vector_derivative g (at x)) integrable_on
      interval [vec 0,vec 1]) [sufficient2] by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient3;
  ((\x. f (g x) * vector_derivative g (at x)) integrable_on
  interval [vec 0,vec 1]) [sufficient] by MATCH_MP_TAC, sufficient2, fact2;
qed by REWRITE_TAC [path_integrable_on; HAS_PATH_INTEGRAL; GSYM integrable_on], sufficient;
|miz}));;

let FUBINI_PATH_AREA = Miz3_inline.prove
 (`!u:complex->complex g.
        u continuous_on (:complex) /\
        bounded (support (+) u (:complex)) /\
        g absolutely_continuous_on interval[vec 0,vec 1] /\
        pathfinish g = pathstart g
        ==> path_integral g (\w. integral (:complex)
               (\z. u(z) / (z - w))) =
            integral (:complex)
               (\z. u(z) * path_integral g (\w. Cx(&1) / (z - w)))`,
  ("@binding:100/green.ml:1259:4:FUBINI_PATH_AREA:0", {miz|!u g. (u continuous_on (:real^2) /\
bounded (support (+) u (:real^2)) /\
g absolutely_continuous_on interval [vec 0,vec 1] /\
pathfinish g = pathstart g
==> path_integral g (\w. integral (:real^2) (\z. u z / (z - w))) =
    integral (:real^2)
    (\z. u z * path_integral g (\w. Cx (&1) / (z - w))))
proof
  let u be real^2->real^2;
  let g be real^1->real^2;
  assume u continuous_on (:real^2) /\
  bounded (support (+) u (:real^2)) /\
  g absolutely_continuous_on interval [vec 0,vec 1] /\
  pathfinish g = pathstart g [hyp];
  forall w. (\z. u z / (z - w)) absolutely_integrable_on (:real^2) [fact]
  proof
    let w be real^2;
    u continuous_on (:real^2) /\ bounded (support (+) u (:real^2)) [sufficient69] by ASM_REWRITE_TAC [], hyp;
  qed by MATCH_MP_TAC CAUCHY_KERNEL_ABSOLUTELY_INTEGRABLE, sufficient69;
  forall w. (\z. u z / (z - w)) integrable_on (:real^2) [fact2]
  proof
    let w be real^2;
    (\z. u z / (z - w)) absolutely_integrable_on (:real^2) [sufficient68] by ASM_REWRITE_TAC [], fact;
  qed by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, sufficient68;
  (\p.
       if fstcart p IN interval [vec 0,vec 1]
       then u (sndcart p) / (sndcart p - g (fstcart p)) *
            vector_derivative g (at (fstcart p))
       else vec 0) absolutely_integrable_on
  (:real^(1,2)finite_sum) [fact3]
  proof
    (\p.
         if fstcart p IN interval [vec 0,vec 1]
         then u (sndcart p) / (sndcart p - g (fstcart p)) *
              vector_derivative g (at (fstcart p))
         else vec 0) measurable_on
    (:real^(1,2)finite_sum) [first4]
    proof
      (u continuous_on (:real^2) /\
      g absolutely_continuous_on interval [vec 0,vec 1]) [sufficient26] by ASM_REWRITE_TAC [], hyp, fact, fact2;
    qed by MATCH_MP_TAC MEASURABLE_ON_FUBINI_INTEGRAND, sufficient26;
    (\p.
         if fstcart p IN interval [vec 0,vec 1]
         then u (sndcart p) / (sndcart p - g (fstcart p)) *
              vector_derivative g (at (fstcart p))
         else vec 0) measurable_on
    (:real^(1,2)finite_sum)
    ==> (\p.
             if fstcart p IN interval [vec 0,vec 1]
             then u (sndcart p) / (sndcart p - g (fstcart p)) *
                  vector_derivative g (at (fstcart p))
             else vec 0) absolutely_integrable_on
        (:real^(1,2)finite_sum) [second4]
    proof
      negligible
      {x | ~((\y.
                  if x IN interval [vec 0,vec 1]
                  then u y / (y - g x) * vector_derivative g (at x)
                  else vec 0) absolutely_integrable_on
             (:real^2))} /\
      (\x.
           integral (:real^2)
           (\y.
                lift
                (norm
                (if x IN interval [vec 0,vec 1]
                 then u y / (y - g x) * vector_derivative g (at x)
                 else vec 0)))) integrable_on
      (:real^1) [sufficient29]
      proof
        thus negligible
        {x | ~((\y.
                    if x IN interval [vec 0,vec 1]
                    then u y / (y - g x) * vector_derivative g (at x)
                    else vec 0) absolutely_integrable_on
               (:real^2))}
        proof
          {x | ~((\y.
                      if x IN interval [vec 0,vec 1]
                      then u y / (y - g x) * vector_derivative g (at x)
                      else vec 0) absolutely_integrable_on
                 (:real^2))} =
          {} [first8]
          proof
            now [sufficient64]
              let t be real^1;
              thus (\y.
                   if t IN interval [vec 0,vec 1]
                   then u y / (y - g t) * vector_derivative g (at t)
                   else vec 0) absolutely_integrable_on
              (:real^2)
              proof
                cases;
                suppose (t IN interval [vec 0,vec 1]) [case_hyp3];
                  u continuous_on (:real^2) /\ bounded (support (+) u (:real^2)) [sufficient67] by ASM_REWRITE_TAC [], hyp, fact, fact2, case_hyp3;
                  (\y. u y / (y - g t)) absolutely_integrable_on (:real^2) [sufficient66] by MATCH_MP_TAC CAUCHY_KERNEL_ABSOLUTELY_INTEGRABLE, sufficient67;
                  (\y. u y / (y - g t) * vector_derivative g (at t)) absolutely_integrable_on
                  (:real^2) [sufficient65] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_RMUL, sufficient66;
                qed by ASM_REWRITE_TAC [], hyp, fact, fact2, case_hyp3, sufficient65;
                suppose ~(t IN interval [vec 0,vec 1]) [case_hyp4];
                qed by ASM_REWRITE_TAC [absolutely_integrable_on; NORM_0; LIFT_NUM; INTEGRABLE_0], hyp, fact, fact2, case_hyp4;
              end;
            end;
            forall x.
                (\y.
                     if x IN interval [vec 0,vec 1]
                     then u y / (y - g x) * vector_derivative g (at x)
                     else vec 0) absolutely_integrable_on
                (:real^2) [sufficient63] by X_GEN_TAC `t:real^1`, hyp, fact, fact2, sufficient64;
          qed by REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY], sufficient63;
          (negligible :(real^1->bool)->bool) {} [second8] by REWRITE_TAC [NEGLIGIBLE_EMPTY];
        qed by SUBGOAL_THEN
          `{x:real^1 | ~((\y:complex.
                    if x IN interval[vec 0,vec 1]
                    then u y / (y - g x) * vector_derivative g (at x)
                    else vec 0)
                    absolutely_integrable_on (:complex))} = {}`
          SUBST1_TAC, hyp, fact, fact2, first8, second8;
        thus (\x.
             integral (:real^2)
             (\y.
                  lift
                  (norm
                  (if x IN interval [vec 0,vec 1]
                   then u y / (y - g x) * vector_derivative g (at x)
                   else vec 0)))) integrable_on
        (:real^1)
        proof
          (\x.
               integral (:real^2)
               (\y.
                    lift
                    (norm
                    (if x IN interval [vec 0,vec 1]
                     then u y / (y - g x) * vector_derivative g (at x)
                     else vec 0)))) =
          (\x.
               if x IN interval [vec 0,vec 1]
               then norm (vector_derivative g (at x)) %
                    integral (:real^2) (\y. lift (norm (u y / (y - g x))))
               else vec 0) [first5]
          proof
            forall x.
                integral (:real^2)
                (\y.
                     lift
                     (norm
                     (if x IN interval [vec 0,vec 1]
                      then u y / (y - g x) * vector_derivative g (at x)
                      else vec 0))) =
                (if x IN interval [vec 0,vec 1]
                 then norm (vector_derivative g (at x)) %
                      integral (:real^2) (\y. lift (norm (u y / (y - g x))))
                 else vec 0) [sufficient30]
            proof
              let x be real^1;
              cases;
              suppose (x IN interval [vec 0,vec 1]) [case_hyp];
                (\y. lift (norm (u y / (y - g x) * vector_derivative g (at x)))) =
                (\y. norm (vector_derivative g (at x)) % lift (norm (u y / (y - g x)))) [first6]
                proof
                  now [sufficient33]
                    let x' be real^2;
                    thus lift (norm (u x' / (x' - g x) * vector_derivative g (at x))) =
                    norm (vector_derivative g (at x)) % lift (norm (u x' / (x' - g x)))
                    proof
                      lift (norm (u x' / (x' - g x)) * norm (vector_derivative g (at x))) =
                      norm (vector_derivative g (at x)) % lift (norm (u x' / (x' - g x))) [sufficient34] by (ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN REWRITE_TAC [LIFT_CMUL]), hyp, fact, fact2, case_hyp;
                    qed by REWRITE_TAC [COMPLEX_NORM_MUL], sufficient34;
                  end;
                  forall x'.
                      lift (norm (u x' / (x' - g x) * vector_derivative g (at x))) =
                      norm (vector_derivative g (at x)) % lift (norm (u x' / (x' - g x))) [sufficient32] by GEN_TAC, hyp, fact, fact2, case_hyp, sufficient33;
                qed by REWRITE_TAC [FUN_EQ_THM], sufficient32;
                integral (:real^2)
                (\y. norm (vector_derivative g (at x)) % lift (norm (u y / (y - g x)))) =
                norm (vector_derivative g (at x)) %
                integral (:real^2) (\y. lift (norm (u y / (y - g x)))) [second5]
                proof
                  u continuous_on (:real^2) /\ bounded (support (+) u (:real^2)) [sufficient38] by ASM_REWRITE_TAC [], hyp, fact, fact2, case_hyp;
                  (\y. u y / (y - g x)) absolutely_integrable_on (:real^2) [sufficient37] by MATCH_MP_TAC CAUCHY_KERNEL_ABSOLUTELY_INTEGRABLE, sufficient38;
                  (\y. lift (norm (u y / (y - g x)))) absolutely_integrable_on (:real^2) [sufficient36] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM, sufficient37;
                  (\y. lift (norm (u y / (y - g x)))) integrable_on (:real^2) [sufficient35] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, sufficient36;
                qed by MATCH_MP_TAC INTEGRAL_CMUL, sufficient35;
                integral (:real^2)
                (\y. lift (norm (u y / (y - g x) * vector_derivative g (at x)))) =
                norm (vector_derivative g (at x)) %
                integral (:real^2) (\y. lift (norm (u y / (y - g x)))) [sufficient31] by SUBGOAL_THEN
                  `(\y:complex. lift(norm(u y / (y - g(x:real^1)) *
                              vector_derivative g (at x)))) =
                            (\y. norm(vector_derivative g (at x)) %
                                 lift(norm(u y / (y - g x))))`
                  SUBST1_TAC, hyp, fact, fact2, case_hyp, first6, second5;
                integral (:real^2)
                (\y.
                     lift
                     (norm
                     (if true
                      then u y / (y - g x) * vector_derivative g (at x)
                      else vec 0))) =
                norm (vector_derivative g (at x)) %
                integral (:real^2) (\y. lift (norm (u y / (y - g x)))) [reduced] by ASM_REWRITE_TAC [], hyp, fact, fact2, case_hyp, sufficient31;
              qed by REWRITE_TAC, case_hyp, reduced;
              suppose ~(x IN interval [vec 0,vec 1]) [case_hyp2];
              qed by ASM_REWRITE_TAC [NORM_0; LIFT_NUM; INTEGRAL_0], hyp, fact, fact2, case_hyp2;
            end;
          qed by REWRITE_TAC [FUN_EQ_THM], sufficient30;
          (\x.
               if x IN interval [vec 0,vec 1]
               then norm (vector_derivative g (at x)) %
                    integral (:real^2) (\y. lift (norm (u y / (y - g x))))
               else vec 0) integrable_on
          (:real^1) [second6]
          proof
            u continuous_on (:real^2) /\
            bounded (support (+) u (:real^2)) /\
            compact (path_image g) [first7]
            proof
              path g [sufficient42] by ASM_MESON_TAC [ABSOLUTELY_CONTINUOUS_IMP_PATH], hyp, fact, fact2;
              compact (path_image g) [sufficient41] by MATCH_MP_TAC COMPACT_PATH_IMAGE, sufficient42;
            qed by ASM_REWRITE_TAC [], hyp, fact, fact2, sufficient41;
            ((exists C.
                 &0 <= C /\
                 (forall w.
                      w IN path_image g
                      ==> drop
                          (integral (:real^2) (\y. lift (norm (u y / (y - w))))) <=
                          C))
            ==> (\x.
                     norm (vector_derivative g (at x)) %
                     integral (:real^2) (\y. lift (norm (u y / (y - g x))))) integrable_on
                interval [vec 0,vec 1]) [second7]
            proof
              now [sufficient43]
                let C be real;
                assume &0 <= C [hyp6];
                assume forall w.
                    w IN path_image g
                    ==> drop (integral (:real^2) (\y. lift (norm (u y / (y - w))))) <=
                        C [hyp7];
                thus ((\x.
                     norm (vector_derivative g (at x)) %
                     integral (:real^2) (\y. lift (norm (u y / (y - g x))))) integrable_on
                interval [vec 0,vec 1])
                proof
                  exists g'.
                      (\x.
                           norm (vector_derivative g (at x)) %
                           integral (:real^2) (\y. lift (norm (u y / (y - g x))))) measurable_on
                      interval [vec 0,vec 1] /\
                      g' integrable_on interval [vec 0,vec 1] /\
                      (forall x.
                           x IN interval [vec 0,vec 1]
                           ==> norm
                               ((\x.
                                     norm (vector_derivative g (at x)) %
                                     integral (:real^2)
                                     (\y. lift (norm (u y / (y - g x)))))
                               x) <=
                               drop (g' x)) [sufficient44]
                  proof
                    take \x. C % lift (norm (vector_derivative g (at x)));
                    ((\x.
                         norm (vector_derivative g (at x)) %
                         integral (:real^2) (\y. lift (norm (u y / (y - g x))))) measurable_on
                    interval [vec 0,vec 1]) [branch]
                    proof
                      (u continuous_on (:real^2) /\
                      bounded (support (+) u (:real^2)) /\
                      g absolutely_continuous_on interval [vec 0,vec 1]) [sufficient45] by ASM_REWRITE_TAC [], hyp, fact, fact2, hyp6, hyp7;
                    qed by MATCH_MP_TAC CAUCHY_KERNEL_WEIGHTED_MEASURABLE, sufficient45;
                    ((\x. C % lift (norm (vector_derivative g (at x)))) integrable_on
                    interval [vec 0,vec 1]) [branch2]
                    proof
                      ((\t. vector_derivative g (at t)) absolutely_integrable_on
                      interval [vec 0,vec 1]
                      ==> (\x. lift (norm (vector_derivative g (at x)))) integrable_on
                          interval [vec 0,vec 1]) [sufficient48] by (REWRITE_TAC [absolutely_integrable_on] THEN STRIP_TAC), hyp, fact, fact2, hyp6, hyp7;
                      ((g absolutely_continuous_on interval [vec 0,vec 1]
                       ==> (\t. vector_derivative g (at t)) absolutely_integrable_on
                           interval [vec 0,vec 1])
                      ==> (\x. lift (norm (vector_derivative g (at x)))) integrable_on
                          interval [vec 0,vec 1]) [sufficient47] by ASM_REWRITE_TAC [], hyp, fact, fact2, hyp6, hyp7, sufficient48;
                      ((\x. lift (norm (vector_derivative g (at x)))) integrable_on
                      interval [vec 0,vec 1]) [sufficient46] by MP_TAC
                        (ISPEC `g:real^1->complex`
                           ABSOLUTELY_INTEGRABLE_VECTOR_DERIVATIVE_ABSOLUTELY_CONTINUOUS), hyp, fact, fact2, hyp6, hyp7, sufficient47;
                    qed by MATCH_MP_TAC INTEGRABLE_CMUL, sufficient46;
                    forall x.
                        x IN interval [vec 0,vec 1]
                        ==> norm
                            ((\x.
                                  norm (vector_derivative g (at x)) %
                                  integral (:real^2) (\y. lift (norm (u y / (y - g x)))))
                            x) <=
                            drop ((\x. C % lift (norm (vector_derivative g (at x)))) x) [branch3]
                    proof
                      forall x.
                          x IN interval [vec 0,vec 1]
                          ==> norm
                              (norm (vector_derivative g (at x)) %
                               integral (:real^2) (\y. lift (norm (u y / (y - g x))))) <=
                              drop (C % lift (norm (vector_derivative g (at x)))) [sufficient49]
                      proof
                        let x be real^1;
                        &0 <= drop x /\ drop x <= &1
                        ==> norm
                            (norm (vector_derivative g (at x)) %
                             integral (:real^2) (\y. lift (norm (u y / (y - g x))))) <=
                            drop (C % lift (norm (vector_derivative g (at x)))) [sufficient50]
                        proof
                          assume &0 <= drop x /\ drop x <= &1 [hyp8];
                          &0 <= norm (vector_derivative g (at x)) /\
                          norm (integral (:real^2) (\y. lift (norm (u y / (y - g x))))) <= C [sufficient54]
                          proof
                            thus &0 <= norm (vector_derivative g (at x)) by REWRITE_TAC [NORM_POS_LE];
                            thus norm (integral (:real^2) (\y. lift (norm (u y / (y - g x))))) <= C
                            proof
                              &0 <= drop (integral (:real^2) (\y. lift (norm (u y / (y - g x))))) /\
                              drop (integral (:real^2) (\y. lift (norm (u y / (y - g x))))) <= C [sufficient56]
                              proof
                                thus &0 <= drop (integral (:real^2) (\y. lift (norm (u y / (y - g x)))))
                                proof
                                  (\y. lift (norm (u y / (y - g x)))) integrable_on (:real^2) /\
                                  (forall x'.
                                       x' IN (:real^2)
                                       ==> &0 <= drop ((\y. lift (norm (u y / (y - g x)))) x')) [sufficient59]
                                  proof
                                    thus (\y. lift (norm (u y / (y - g x)))) integrable_on (:real^2)
                                    proof
                                      u continuous_on (:real^2) /\ bounded (support (+) u (:real^2)) [sufficient62] by ASM_REWRITE_TAC [], hyp, fact, fact2, hyp6, hyp7, hyp8;
                                      (\y. u y / (y - g x)) absolutely_integrable_on (:real^2) [sufficient61] by MATCH_MP_TAC CAUCHY_KERNEL_ABSOLUTELY_INTEGRABLE, sufficient62;
                                      (\y. lift (norm (u y / (y - g x)))) absolutely_integrable_on (:real^2) [sufficient60] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM, sufficient61;
                                    qed by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, sufficient60;
                                    thus forall x'.
                                        x' IN (:real^2)
                                        ==> &0 <= drop ((\y. lift (norm (u y / (y - g x)))) x') by REWRITE_TAC [LIFT_DROP; NORM_POS_LE];
                                  end;
                                qed by MATCH_MP_TAC INTEGRAL_DROP_POS, sufficient59;
                                thus drop (integral (:real^2) (\y. lift (norm (u y / (y - g x))))) <= C
                                proof
                                  (exists x'. g x = g x' /\ x' IN interval [vec 0,vec 1]) [sufficient58]
                                  proof
                                    take x;
                                  qed by ASM_REWRITE_TAC [IN_INTERVAL_1; DROP_VEC], hyp, fact, fact2, hyp6, hyp8;
                                  g x IN path_image g [sufficient57] by REWRITE_TAC [path_image; IN_IMAGE], sufficient58;
                                qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, fact, fact2, hyp6, hyp7, hyp8, sufficient57;
                              end;
                              abs (drop (integral (:real^2) (\y. lift (norm (u y / (y - g x)))))) <=
                              C [sufficient55] by MATCH_MP_TAC (REAL_ARITH `&0 <= x /\ x <= C ==> abs(x) <= C`), sufficient56;
                            qed by REWRITE_TAC [NORM_REAL; GSYM drop], sufficient55;
                          end;
                          norm (vector_derivative g (at x)) *
                          norm (integral (:real^2) (\y. lift (norm (u y / (y - g x))))) <=
                          norm (vector_derivative g (at x)) * C [sufficient53] by MATCH_MP_TAC REAL_LE_LMUL, sufficient54;
                          norm (vector_derivative g (at x)) *
                          norm (integral (:real^2) (\y. lift (norm (u y / (y - g x))))) <=
                          C * norm (vector_derivative g (at x)) [sufficient52] by GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM], hyp, fact, fact2, hyp6, hyp7, hyp8, sufficient53;
                          norm (vector_derivative g (at x)) *
                          norm (integral (:real^2) (\y. lift (norm (u y / (y - g x))))) <=
                          drop (C % lift (norm (vector_derivative g (at x)))) [sufficient51] by REWRITE_TAC [DROP_CMUL; LIFT_DROP], sufficient52;
                        qed by REWRITE_TAC [NORM_MUL; real_abs; NORM_POS_LE], sufficient51;
                      qed by REWRITE_TAC [IN_INTERVAL_1; DROP_VEC], sufficient50;
                    qed by BETA_TAC, hyp, fact, fact2, hyp6, hyp7, sufficient49;
                  qed by REPEAT CONJ_TAC, hyp, fact, fact2, hyp6, hyp7, branch, branch2, branch3;
                qed by MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, sufficient44;
              end;
            qed by DISCH_THEN (X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC), hyp, fact, fact2, sufficient43;
            ((u continuous_on (:real^2) /\
             bounded (support (+) u (:real^2)) /\
             compact (path_image g)
             ==> (exists C.
                      &0 <= C /\
                      (forall w.
                           w IN path_image g
                           ==> drop
                               (integral (:real^2)
                               (\y. lift (norm (u y / (y - w))))) <=
                               C)))
            ==> (\x.
                     norm (vector_derivative g (at x)) %
                     integral (:real^2) (\y. lift (norm (u y / (y - g x))))) integrable_on
                interval [vec 0,vec 1]) [sufficient40] by ANTS_TAC, hyp, fact, fact2, first7, second7;
            ((\x.
                 norm (vector_derivative g (at x)) %
                 integral (:real^2) (\y. lift (norm (u y / (y - g x))))) integrable_on
            interval [vec 0,vec 1]) [sufficient39] by MP_TAC
              (ISPECL
                 [`u:complex->complex`;
                 `path_image(g:real^1->complex)`]
                 CAUCHY_KERNEL_NORM_UNIFORM_BOUND), hyp, fact, fact2, sufficient40;
          qed by REWRITE_TAC [INTEGRABLE_RESTRICT_UNIV], sufficient39;
        qed by SUBGOAL_THEN
          `(\x:real^1. integral (:complex)
                   (\y. lift(norm(if x IN interval[vec 0,vec 1]
                          then u y / (y - g x) * vector_derivative g (at x)
                          else vec 0)))) =
                 (\x. if x IN interval[vec 0,vec 1]
                      then norm(vector_derivative g (at x)) %
                           integral (:complex)
                             (\y. lift(norm(u y / (y - (g:real^1->complex) x))))
                      else vec 0)`
          SUBST1_TAC, hyp, fact, fact2, first5, second6;
      end;
      negligible
      {x | ~((\y.
                  if fstcart (pastecart x y) IN interval [vec 0,vec 1]
                  then u (sndcart (pastecart x y)) /
                       (sndcart (pastecart x y) -
                        g (fstcart (pastecart x y))) *
                       vector_derivative g (at (fstcart (pastecart x y)))
                  else vec 0) absolutely_integrable_on
             (:real^2))} /\
      (\x.
           integral (:real^2)
           (\y.
                lift
                (norm
                (if fstcart (pastecart x y) IN interval [vec 0,vec 1]
                 then u (sndcart (pastecart x y)) /
                      (sndcart (pastecart x y) - g (fstcart (pastecart x y))) *
                      vector_derivative g (at (fstcart (pastecart x y)))
                 else vec 0)))) integrable_on
      (:real^1) [sufficient28] by REWRITE_TAC [FSTCART_PASTECART; SNDCART_PASTECART], sufficient29;
      ((\p.
            if fstcart p IN interval [vec 0,vec 1]
            then u (sndcart p) / (sndcart p - g (fstcart p)) *
                 vector_derivative g (at (fstcart p))
            else vec 0) absolutely_integrable_on
       (:real^(1,2)finite_sum) <=>
       negligible
       {x | ~((\y.
                   (\p.
                        if fstcart p IN interval [vec 0,vec 1]
                        then u (sndcart p) / (sndcart p - g (fstcart p)) *
                             vector_derivative g (at (fstcart p))
                        else vec 0)
                   (pastecart x y)) absolutely_integrable_on
              (:real^2))} /\
       (\x.
            integral (:real^2)
            (\y.
                 lift
                 (norm
                 ((\p.
                       if fstcart p IN interval [vec 0,vec 1]
                       then u (sndcart p) / (sndcart p - g (fstcart p)) *
                            vector_derivative g (at (fstcart p))
                       else vec 0)
                 (pastecart x y))))) integrable_on
       (:real^1))
      ==> (\p.
               if fstcart p IN interval [vec 0,vec 1]
               then u (sndcart p) / (sndcart p - g (fstcart p)) *
                    vector_derivative g (at (fstcart p))
               else vec 0) absolutely_integrable_on
          (:real^(1,2)finite_sum) [sufficient27] by DISCH_THEN (fun th -> REWRITE_TAC [th]), hyp, fact, fact2, sufficient28;
    qed by DISCH_THEN ((o) MP_TAC (MATCH_MP FUBINI_TONELLI)), hyp, fact, fact2, sufficient27;
  qed by SUBGOAL_THEN
    `(\p:real^(1,2)finite_sum.
            if fstcart p IN interval[vec 0,vec 1]
            then u(sndcart p:complex) / (sndcart p - g(fstcart p)) *
                 vector_derivative g (at (fstcart p))
            else vec 0)
         measurable_on (:real^(1,2)finite_sum)`
    MP_TAC, hyp, fact, fact2, first4, second4;
  integral (:real^1)
  (\x.
       integral (:real^2)
       (\y.
            (\p.
                 if fstcart p IN interval [vec 0,vec 1]
                 then u (sndcart p) / (sndcart p - g (fstcart p)) *
                      vector_derivative g (at (fstcart p))
                 else vec 0)
            (pastecart x y))) =
  integral (:real^2)
  (\y.
       integral (:real^1)
       (\x.
            (\p.
                 if fstcart p IN interval [vec 0,vec 1]
                 then u (sndcart p) / (sndcart p - g (fstcart p)) *
                      vector_derivative g (at (fstcart p))
                 else vec 0)
            (pastecart x y))) [fact4] by MATCH_MP FUBINI_INTEGRAL_SWAP, fact3;
  integral (interval [vec 0,vec 1])
  (\x.
       integral (:real^2)
       (\y. u y / (y - g x) * vector_derivative g (at x))) =
  integral (:real^2)
  (\y.
       integral (interval [vec 0,vec 1])
       (\x. u y / (y - g x) * vector_derivative g (at x)))
  ==> integral (interval [vec 0,vec 1])
      (\x.
           integral (:real^2) (\z. u z / (z - g x)) *
           vector_derivative g (at x)) =
      integral (:real^2)
      (\z.
           u z *
           integral (interval [vec 0,vec 1])
           (\x. Cx (&1) / (z - g x) * vector_derivative g (at x))) [sufficient4]
  proof
    assume integral (interval [vec 0,vec 1])
    (\x.
         integral (:real^2)
         (\y. u y / (y - g x) * vector_derivative g (at x))) =
    integral (:real^2)
    (\y.
         integral (interval [vec 0,vec 1])
         (\x. u y / (y - g x) * vector_derivative g (at x))) [hyp2];
    forall x.
        integral (:real^2) (\z. u z / (z - g x)) *
        vector_derivative g (at x) =
        integral (:real^2)
        (\z. u z / (z - g x) * vector_derivative g (at x)) [first]
    proof
      let x be real^1;
      (\z. u z / (z - g x)) integrable_on (:real^2) [sufficient6] by ASM_REWRITE_TAC [], hyp, fact, fact2, hyp2;
      integral (:real^2) (\z. u z / (z - g x) * vector_derivative g (at x)) =
      integral (:real^2) (\z. u z / (z - g x)) * vector_derivative g (at x) [sufficient5] by MATCH_MP_TAC INTEGRAL_COMPLEX_RMUL, sufficient6;
    qed by CONV_TAC SYM_CONV, hyp, fact, fact2, hyp2, sufficient5;
    integral (interval [vec 0,vec 1])
    (\x.
         integral (:real^2)
         (\z. u z / (z - g x) * vector_derivative g (at x))) =
    integral (:real^2)
    (\z.
         u z *
         integral (interval [vec 0,vec 1])
         (\x. Cx (&1) / (z - g x) * vector_derivative g (at x))) [second]
    proof
      exists s.
          negligible s /\
          (forall x.
               x IN (:real^2) DIFF s
               ==> (\z.
                        u z *
                        integral (interval [vec 0,vec 1])
                        (\x.
                             Cx (&1) / (z - g x) * vector_derivative g (at x)))
                   x =
                   (\z.
                        integral (interval [vec 0,vec 1])
                        (\x. u z / (z - g x) * vector_derivative g (at x)))
                   x) [sufficient8]
      proof
        take path_image g;
        thus negligible (path_image g) by MATCH_MP_TAC NEGLIGIBLE_ABSOLUTELY_CONTINUOUS_PATH_IMAGE, hyp;
        thus forall x.
            x IN (:real^2) DIFF path_image g
            ==> (\z.
                     u z *
                     integral (interval [vec 0,vec 1])
                     (\x. Cx (&1) / (z - g x) * vector_derivative g (at x)))
                x =
                (\z.
                     integral (interval [vec 0,vec 1])
                     (\x. u z / (z - g x) * vector_derivative g (at x)))
                x
        proof
          now [sufficient9]
            let z be real^2;
            thus z IN (:real^2) DIFF path_image g
            ==> (\z.
                     u z *
                     integral (interval [vec 0,vec 1])
                     (\x. Cx (&1) / (z - g x) * vector_derivative g (at x)))
                z =
                (\z.
                     integral (interval [vec 0,vec 1])
                     (\x. u z / (z - g x) * vector_derivative g (at x)))
                z
            proof
              ~(z IN path_image g)
              ==> u z *
                  integral (interval [vec 0,vec 1])
                  (\x. Cx (&1) / (z - g x) * vector_derivative g (at x)) =
                  integral (interval [vec 0,vec 1])
                  (\x. u z / (z - g x) * vector_derivative g (at x)) [sufficient10]
              proof
                assume ~(z IN path_image g) [hyp3];
                forall x.
                    u z / (z - g x) * vector_derivative g (at x) =
                    u z * Cx (&1) / (z - g x) * vector_derivative g (at x) [first2]
                proof
                  let x be real^1;
                qed by REWRITE_TAC [complex_div; COMPLEX_MUL_LID; COMPLEX_MUL_ASSOC];
                u z *
                integral (interval [vec 0,vec 1])
                (\x. Cx (&1) / (z - g x) * vector_derivative g (at x)) =
                integral (interval [vec 0,vec 1])
                (\x. u z * Cx (&1) / (z - g x) * vector_derivative g (at x)) [second2]
                proof
                  ((\t. Cx (&1) / (g t - z) * vector_derivative g (at t)) integrable_on
                  interval [vec 0,vec 1]) [fact5]
                  proof
                    ((((/\) :bool->bool->bool)
                      ((((continuous_on) :(real^2->real^2)->(real^2->bool)->bool)
                        (\(_4319242 :real^2).
                         (((vector_sub :real^2->real^2->real^2) (_4319242 :real^2))
                          (z :real^2))))
                       ((path_image :(real^1->real^2)->real^2->bool) (g :real^1->real^2))))
                     (((!) :(real^2->bool)->bool)
                      (\(_4319242 :real^2).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :real^2->(real^2->bool)->bool) (_4319242 :real^2))
                          ((path_image :(real^1->real^2)->real^2->bool)
                           (g :real^1->real^2))))
                        (((~) :bool->bool)
                         ((((=) :real^2->real^2->bool)
                           (((vector_sub :real^2->real^2->real^2) (_4319242 :real^2))
                            (z :real^2)))
                          ((Cx :real->real^2)
                           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))))) [sufficient20]
                    proof
                      thus ((((continuous_on) :(real^2->real^2)->(real^2->bool)->bool)
                        (\(_4319242 :real^2).
                         (((vector_sub :real^2->real^2->real^2) (_4319242 :real^2))
                          (z :real^2))))
                       ((path_image :(real^1->real^2)->real^2->bool) (g :real^1->real^2)))
                      proof
                        ((((/\) :bool->bool->bool)
                          ((((continuous_on) :(real^2->real^2)->(real^2->bool)->bool)
                            (\(_4319242 :real^2). (_4319242 :real^2)))
                           ((path_image :(real^1->real^2)->real^2->bool) (g :real^1->real^2))))
                         ((((continuous_on) :(real^2->real^2)->(real^2->bool)->bool)
                           (\(_4319242 :real^2). (z :real^2)))
                          ((path_image :(real^1->real^2)->real^2->bool) (g :real^1->real^2)))) [sufficient25] by REWRITE_TAC [CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
                      qed by MATCH_MP_TAC CONTINUOUS_ON_SUB, sufficient25;
                      thus forall _4319242. _4319242 IN path_image g ==> ~(_4319242 - z = Cx (&0))
                      proof
                        now [sufficient22]
                          let w be real^2;
                          thus w IN path_image g ==> ~(w = z)
                          proof
                            assume w IN path_image g [hyp4];
                            now [sufficient23]
                              assume w = z [hyp5];
                              thus false
                              proof
                                ~(z IN path_image g) ==> false [sufficient24] by (REWRITE_TAC [] THEN ASM_MESON_TAC []), hyp, fact, fact2, hyp4, hyp5;
                              qed by MATCH_MP_TAC, sufficient24, hyp3;
                            end;
                          qed by DISCH_TAC, hyp, fact, fact2, hyp3, hyp4, sufficient23;
                        end;
                        forall _4319242. _4319242 IN path_image g ==> ~(_4319242 = z) [sufficient21] by X_GEN_TAC `w:complex`, hyp, fact, fact2, hyp3, sufficient22;
                      qed by REWRITE_TAC [COMPLEX_SUB_0], sufficient21;
                    end;
                    ((((/\) :bool->bool->bool)
                      ((((continuous_on) :(real^2->real^2)->(real^2->bool)->bool)
                        (\(_4319242 :real^2).
                         ((Cx :real->real^2)
                          ((real_of_num :num->real)
                           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                       ((path_image :(real^1->real^2)->real^2->bool) (g :real^1->real^2))))
                     ((((/\) :bool->bool->bool)
                       ((((continuous_on) :(real^2->real^2)->(real^2->bool)->bool)
                         (\(_4319242 :real^2).
                          (((vector_sub :real^2->real^2->real^2) (_4319242 :real^2))
                           (z :real^2))))
                        ((path_image :(real^1->real^2)->real^2->bool) (g :real^1->real^2))))
                      (((!) :(real^2->bool)->bool)
                       (\(_4319242 :real^2).
                        ((((==>) :bool->bool->bool)
                          ((((IN) :real^2->(real^2->bool)->bool) (_4319242 :real^2))
                           ((path_image :(real^1->real^2)->real^2->bool)
                            (g :real^1->real^2))))
                         (((~) :bool->bool)
                          ((((=) :real^2->real^2->bool)
                            (((vector_sub :real^2->real^2->real^2) (_4319242 :real^2))
                             (z :real^2)))
                           ((Cx :real->real^2)
                            ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))))))) [sufficient19] by REWRITE_TAC [CONTINUOUS_ON_CONST], sufficient20;
                    ((((continuous_on) :(real^2->real^2)->(real^2->bool)->bool)
                      (\(_4319242 :real^2).
                       (((complex_div :real^2->real^2->real^2)
                         ((Cx :real->real^2)
                          ((real_of_num :num->real)
                           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                        (((vector_sub :real^2->real^2->real^2) (_4319242 :real^2))
                         (z :real^2)))))
                     ((path_image :(real^1->real^2)->real^2->bool) (g :real^1->real^2))) [sufficient18] by MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV, sufficient19;
                    ((((/\) :bool->bool->bool)
                      ((((continuous_on) :(real^2->real^2)->(real^2->bool)->bool)
                        (\(_4319242 :real^2).
                         (((complex_div :real^2->real^2->real^2)
                           ((Cx :real->real^2)
                            ((real_of_num :num->real)
                             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                          (((vector_sub :real^2->real^2->real^2) (_4319242 :real^2))
                           (z :real^2)))))
                       ((path_image :(real^1->real^2)->real^2->bool) (g :real^1->real^2))))
                     ((((absolutely_continuous_on) :(real^1->real^2)->(real^1->bool)->bool)
                       (g :real^1->real^2))
                      ((closed_interval :(real^1#real^1)list->real^1->bool)
                       (((CONS :real^1#real^1->(real^1#real^1)list->(real^1#real^1)list)
                         ((((,) :real^1->real^1->real^1#real^1)
                           ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
                          ((vec :num->real^1)
                           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                        (NIL :(real^1#real^1)list))))) [sufficient17] by ASM_REWRITE_TAC [], hyp, fact, fact2, hyp3, sufficient18;
                    ((((path_integrable_on) :(real^2->real^2)->(real^1->real^2)->bool)
                      (\(_4319242 :real^2).
                       (((complex_div :real^2->real^2->real^2)
                         ((Cx :real->real^2)
                          ((real_of_num :num->real)
                           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                        (((vector_sub :real^2->real^2->real^2) (_4319242 :real^2))
                         (z :real^2))))) (g :real^1->real^2)) [sufficient16] by MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_ABSOLUTELY_CONTINUOUS, sufficient17;
                  qed by REWRITE_TAC [GSYM PATH_INTEGRABLE_ON], sufficient16;
                  (\t. Cx (&1) / (z - g t) * vector_derivative g (at t)) =
                  (\t. --(Cx (&1) / (g t - z) * vector_derivative g (at t))) [first3]
                  proof
                    now [sufficient14]
                      let t be real^1;
                      thus (Cx (&1) * inv (z - g t)) * vector_derivative g (at t) =
                      --((Cx (&1) * inv (g t - z)) * vector_derivative g (at t))
                      proof
                        (Cx (&1) * inv (--(g t - z))) * vector_derivative g (at t) =
                        --((Cx (&1) * inv (g t - z)) * vector_derivative g (at t)) [sufficient15] by REWRITE_TAC [COMPLEX_INV_NEG; COMPLEX_MUL_RNEG; COMPLEX_MUL_LNEG];
                      qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [GSYM COMPLEX_NEG_SUB], hyp, fact, fact2, hyp3, fact5, sufficient15;
                    end;
                    forall x.
                        (Cx (&1) * inv (z - g x)) * vector_derivative g (at x) =
                        --((Cx (&1) * inv (g x - z)) * vector_derivative g (at x)) [sufficient13] by X_GEN_TAC `t:real^1`, hyp, fact, fact2, hyp3, fact5, sufficient14;
                  qed by REWRITE_TAC [FUN_EQ_THM; complex_div], sufficient13;
                  ((\t. --(Cx (&1) / (g t - z) * vector_derivative g (at t))) integrable_on
                  interval [vec 0,vec 1]) [second3] by MATCH_MP_TAC INTEGRABLE_NEG, fact5;
                  ((\x. Cx (&1) / (z - g x) * vector_derivative g (at x)) integrable_on
                  interval [vec 0,vec 1]) [sufficient12] by SUBGOAL_THEN
                    `(\t:real^1. Cx(&1) / (z - (g:real^1->complex) t) *
                                   vector_derivative g (at t)) =
                       (\t. --(Cx(&1) / (g t - z) * vector_derivative g (at t)))`
                    SUBST1_TAC, hyp, fact, fact2, hyp3, fact5, first3, second3;
                  integral (interval [vec 0,vec 1])
                  (\x. u z * Cx (&1) / (z - g x) * vector_derivative g (at x)) =
                  u z *
                  integral (interval [vec 0,vec 1])
                  (\x. Cx (&1) / (z - g x) * vector_derivative g (at x)) [sufficient11] by MATCH_MP_TAC INTEGRAL_COMPLEX_LMUL, sufficient12;
                qed by CONV_TAC SYM_CONV, hyp, fact, fact2, hyp3, sufficient11;
              qed by SUBGOAL_THEN
                `!x:real^1. u(z:complex) / (z - (g:real^1->complex) x) *
                              vector_derivative g (at x) =
                              u z * (Cx(&1) / (z - g x) * vector_derivative g (at x))`
                (fun th -> REWRITE_TAC [th]), hyp, fact, fact2, hyp3, first2, second2;
            qed by REWRITE_TAC [IN_DIFF; IN_UNIV], sufficient10;
          end;
        qed by X_GEN_TAC `z:complex`, hyp, fact, fact2, sufficient9;
      end;
      integral (:real^2)
      (\z.
           integral (interval [vec 0,vec 1])
           (\x. u z / (z - g x) * vector_derivative g (at x))) =
      integral (:real^2)
      (\z.
           u z *
           integral (interval [vec 0,vec 1])
           (\x. Cx (&1) / (z - g x) * vector_derivative g (at x))) [sufficient7] by MATCH_MP_TAC INTEGRAL_SPIKE, sufficient8;
    qed by FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC LAND_CONV [th]), hyp, fact, fact2, hyp2, sufficient7;
  qed by SUBGOAL_THEN
    `!x:real^1.
         integral (:complex) (\z:complex. u z / (z - g x)) *
         vector_derivative g (at x) =
         integral (:complex)
         (\z. u z / (z - g x) * vector_derivative g (at x))`
    (fun th -> REWRITE_TAC [th]), hyp, fact, fact2, hyp2, first, second;
  integral (:real^1)
  (\x.
       integral (:real^2)
       (\y.
            if x IN interval [vec 0,vec 1]
            then u y / (y - g x) * vector_derivative g (at x)
            else vec 0)) =
  integral (:real^2)
  (\y.
       integral (:real^1)
       (\x.
            if x IN interval [vec 0,vec 1]
            then u y / (y - g x) * vector_derivative g (at x)
            else vec 0))
  ==> integral (interval [vec 0,vec 1])
      (\x.
           integral (:real^2) (\z. u z / (z - g x)) *
           vector_derivative g (at x)) =
      integral (:real^2)
      (\z.
           u z *
           integral (interval [vec 0,vec 1])
           (\x. Cx (&1) / (z - g x) * vector_derivative g (at x))) [sufficient3] by REWRITE_TAC [INTEGRAL_IF_CONST; INTEGRAL_RESTRICT_UNIV], sufficient4;
  integral (:real^1)
  (\x.
       integral (:real^2)
       (\y.
            (\p.
                 if fstcart p IN interval [vec 0,vec 1]
                 then u (sndcart p) / (sndcart p - g (fstcart p)) *
                      vector_derivative g (at (fstcart p))
                 else vec 0)
            (pastecart x y))) =
  integral (:real^2)
  (\y.
       integral (:real^1)
       (\x.
            (\p.
                 if fstcart p IN interval [vec 0,vec 1]
                 then u (sndcart p) / (sndcart p - g (fstcart p)) *
                      vector_derivative g (at (fstcart p))
                 else vec 0)
            (pastecart x y)))
  ==> integral (interval [vec 0,vec 1])
      (\x.
           integral (:real^2) (\z. u z / (z - g x)) *
           vector_derivative g (at x)) =
      integral (:real^2)
      (\z.
           u z *
           integral (interval [vec 0,vec 1])
           (\x. Cx (&1) / (z - g x) * vector_derivative g (at x))) [sufficient2] by REWRITE_TAC [FSTCART_PASTECART; SNDCART_PASTECART], sufficient3;
  integral (interval [vec 0,vec 1])
  (\x.
       integral (:real^2) (\z. u z / (z - g x)) *
       vector_derivative g (at x)) =
  integral (:real^2)
  (\z.
       u z *
       integral (interval [vec 0,vec 1])
       (\x. Cx (&1) / (z - g x) * vector_derivative g (at x))) [sufficient] by MATCH_MP_TAC, sufficient2, fact4;
qed by REWRITE_TAC [PATH_INTEGRAL_INTEGRAL], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Absolute integrability of the translated dbar kernel.                     *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTELY_INTEGRABLE_DBAR_KERNEL = Miz3_inline.prove
 (`!f:complex->complex w.
        (\z. wirtinger_dbar f z) continuous_on (:complex) /\
        bounded (support (+) (wirtinger_dbar f) (:complex))
        ==> (\z. wirtinger_dbar f (w + z) / z) absolutely_integrable_on
            (:complex)`,
  ("@binding:100/green.ml:1476:4:ABSOLUTELY_INTEGRABLE_DBAR_KERNEL:0", {miz|!f w. ((\z. wirtinger_dbar f z) continuous_on (:real^2) /\
bounded (support (+) (wirtinger_dbar f) (:real^2))
==> (\z. wirtinger_dbar f (w + z) / z) absolutely_integrable_on
    (:real^2))
proof
  let f be real^2->real^2;
  let w be real^2;
  assume (\z. wirtinger_dbar f z) continuous_on (:real^2) /\
  bounded (support (+) (wirtinger_dbar f) (:real^2)) [hyp];
  (\z. wirtinger_dbar f (w + z) / z) =
  (\z. wirtinger_dbar f (w + z) / (z - Cx (&0))) [first] by REWRITE_TAC [FUN_EQ_THM; COMPLEX_SUB_RZERO];
  (\z. wirtinger_dbar f (w + z) / (z - Cx (&0))) absolutely_integrable_on
  (:real^2) [second]
  proof
    (\z. wirtinger_dbar f (w + z)) continuous_on (:real^2) /\
    bounded (support (+) (\z. wirtinger_dbar f (w + z)) (:real^2)) [sufficient]
    proof
      thus (\z. wirtinger_dbar f (w + z)) continuous_on (:real^2)
      proof
        now [sufficient3]
          assume wirtinger_dbar f continuous_on (:real^2) [hyp2];
          thus wirtinger_dbar f continuous_on (:real^2) by ASM_REWRITE_TAC [], hyp2;
        end;
        wirtinger_dbar f continuous_on (:real^2) [sufficient2] by RULE_ASSUM_TAC (REWRITE_RULE [ETA_AX]), hyp, sufficient3;
      qed by MATCH_MP_TAC CONTINUOUS_ON_TRANSLATE_UNIV, sufficient2;
      thus bounded (support (+) (\z. wirtinger_dbar f (w + z)) (:real^2)) by MATCH_MP_TAC BOUNDED_SUPPORT_TRANSLATE, hyp;
    end;
  qed by MATCH_MP_TAC CAUCHY_KERNEL_ABSOLUTELY_INTEGRABLE, sufficient;
qed by SUBGOAL_THEN
  `(\z:complex. wirtinger_dbar (f:complex->complex) (w + z) / z) =
     (\z. wirtinger_dbar f (w + z) / (z - Cx(&0)))`
  SUBST1_TAC, hyp, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Angular / polar path lemmas for polar coordinates proof.                  *)
(* ------------------------------------------------------------------------- *)

(* Derivative chain: t -> Cx(drop t)                                         *)
let HAS_DERIVATIVE_CX_DROP = Miz3_inline.prove
 (`!t:real^1. ((\t. Cx(drop t)) has_derivative (\h. Cx(drop h))) (at t)`,
  ("@binding:100/green.ml:1497:4:HAS_DERIVATIVE_CX_DROP:0", {miz|forall t. ((\t. Cx (drop t)) has_derivative (\h. Cx (drop h))) (at t)
proof
  let t be real^1;
  linear (\t. Cx (drop t)) [sufficient] by REWRITE_TAC [linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL];
qed by MATCH_MP_TAC HAS_DERIVATIVE_LINEAR, sufficient;
|miz}));;

(* Derivative chain: t -> ii * Cx(drop t)                                    *)
let HAS_DERIVATIVE_II_CX_DROP = Miz3_inline.prove
 (`!t:real^1. ((\t. ii * Cx(drop t)) has_derivative (\h. ii * Cx(drop h)))
              (at t)`,
  ("@binding:100/green.ml:1503:4:HAS_DERIVATIVE_II_CX_DROP:0", {miz|!t. (((\t. ii * Cx (drop t)) has_derivative (\h. ii * Cx (drop h))) (at t))
proof
  let t be real^1;
  (\t. ii * Cx (drop t)) = (\z. ii * z) o (\t. Cx (drop t)) [first] by REWRITE_TAC [o_DEF];
  ((\z. ii * z) o (\t. Cx (drop t)) has_derivative
   (\z. ii * z) o (\t. Cx (drop t)))
  (at t) [second]
  proof
    (\h. ii * Cx (drop h)) = (\z. ii * z) o (\h. Cx (drop h)) [first2] by REWRITE_TAC [o_DEF];
    ((\z. ii * z) o (\t. Cx (drop t)) has_derivative
     (\z. ii * z) o (\t. Cx (drop t)))
    (at t) [second2]
    proof
      ((\t. Cx (drop t)) has_derivative (\t. Cx (drop t))) (at t) /\
      ((\z. ii * z) has_derivative (\z. ii * z)) (at ((\t. Cx (drop t)) t)) [sufficient]
      proof
        thus ((\t. Cx (drop t)) has_derivative (\t. Cx (drop t))) (at t) by MESON_TAC [HAS_DERIVATIVE_CX_DROP];
        thus ((\z. ii * z) has_derivative (\z. ii * z)) (at ((\t. Cx (drop t)) t))
        proof
          linear (\z. ii * z) [sufficient2] by MATCH_ACCEPT_TAC LINEAR_COMPLEX_MUL;
        qed by MATCH_MP_TAC HAS_DERIVATIVE_LINEAR, sufficient2;
      end;
    qed by MATCH_MP_TAC DIFF_CHAIN_AT, sufficient;
  qed by SUBGOAL_THEN
    `(\h:real^1. ii * Cx(drop h)) =
       ((\z:complex. ii * z) o (\h:real^1. Cx(drop h)))`
    SUBST1_TAC, first2, second2;
qed by SUBGOAL_THEN
  `(\t:real^1. ii * Cx(drop t)) =
     ((\z:complex. ii * z) o (\t:real^1. Cx(drop t)))`
  SUBST1_TAC, first, second;
|miz}));;

(* Derivative chain: t -> cexp(ii * Cx(drop t))                              *)
let HAS_DERIVATIVE_CEXP_POLAR = Miz3_inline.prove
 (`!t:real^1. ((\t. cexp(ii * Cx(drop t))) has_derivative
      (\h. cexp(ii * Cx(drop t)) * (ii * Cx(drop h)))) (at t)`,
  ("@binding:100/green.ml:1519:4:HAS_DERIVATIVE_CEXP_POLAR:0", {miz|!t. (((\t. cexp (ii * Cx (drop t))) has_derivative
 (\h. cexp (ii * Cx (drop t)) * ii * Cx (drop h)))
(at t))
proof
  let t be real^1;
  (\t. cexp (ii * Cx (drop t))) = cexp o (\t. ii * Cx (drop t)) [first] by REWRITE_TAC [o_DEF];
  (cexp o (\t. ii * Cx (drop t)) has_derivative
   (\h. cexp (ii * Cx (drop t)) * ii * Cx (drop h)))
  (at t) [second]
  proof
    (\h. cexp (ii * Cx (drop t)) * ii * Cx (drop h)) =
    (\x. cexp (ii * Cx (drop t)) * x) o (\h. ii * Cx (drop h)) [first2] by REWRITE_TAC [o_DEF];
    (cexp o (\t. ii * Cx (drop t)) has_derivative
     (\x. cexp (ii * Cx (drop t)) * x) o (\h. ii * Cx (drop h)))
    (at t) [second2]
    proof
      ((\t. ii * Cx (drop t)) has_derivative (\h. ii * Cx (drop h))) (at t) /\
      (cexp has_derivative (\x. cexp (ii * Cx (drop t)) * x))
      (at ((\t. ii * Cx (drop t)) t)) [sufficient]
      proof
        thus ((\t. ii * Cx (drop t)) has_derivative (\h. ii * Cx (drop h))) (at t) by MESON_TAC [HAS_DERIVATIVE_II_CX_DROP];
        thus (cexp has_derivative (\x. cexp (ii * Cx (drop t)) * x))
        (at ((\t. ii * Cx (drop t)) t)) by (MP_TAC
          (SPEC `ii * Cx(drop(t:real^1))` HAS_COMPLEX_DERIVATIVE_CEXP) THEN REWRITE_TAC [has_complex_derivative]);
      end;
    qed by MATCH_MP_TAC DIFF_CHAIN_AT, sufficient;
  qed by SUBGOAL_THEN
    `(\h:real^1. cexp(ii * Cx(drop t)) * (ii * Cx(drop h))) =
       ((\x:complex. cexp(ii * Cx(drop t)) * x) o (\h:real^1. ii * Cx(drop h)))`
    SUBST1_TAC, first2, second2;
qed by SUBGOAL_THEN
  `(\t:real^1. cexp(ii * Cx(drop t))) =
     (cexp o (\t:real^1. ii * Cx(drop t)))`
  SUBST1_TAC, first, second;
|miz}));;

(* Affine map z -> w + c*z has derivative h -> c*h                           *)
let HAS_DERIVATIVE_AFFINE_MUL = Miz3_inline.prove
 (`!c:complex w:complex a:complex.
     ((\z. w + c * z) has_derivative (\h. c * h)) (at a)`,
  ("@binding:100/green.ml:1536:4:HAS_DERIVATIVE_AFFINE_MUL:0", {miz|forall c w a. ((\z. w + c * z) has_derivative (\h. c * h)) (at a)
proof
  let c w a be real^2;
  ((\z. w) has_derivative (\h. vec 0)) (at a) /\
  ((\z. c * z) has_derivative (\h. c * h)) (at a) [first]
  proof
    thus ((\z. w) has_derivative (\h. vec 0)) (at a) by REWRITE_TAC [HAS_DERIVATIVE_CONST];
    thus ((\z. c * z) has_derivative (\h. c * h)) (at a)
    proof
      linear (\z. c * z) [sufficient] by MATCH_ACCEPT_TAC LINEAR_COMPLEX_MUL;
    qed by MATCH_MP_TAC HAS_DERIVATIVE_LINEAR, sufficient;
  end;
  ((\z. w) has_derivative (\h. vec 0)) (at a) /\
  ((\z. c * z) has_derivative (\h. c * h)) (at a)
  ==> ((\z. w + c * z) has_derivative (\h. c * h)) (at a) [second] by DISCH_THEN
    ((o) ((o) ACCEPT_TAC (REWRITE_RULE [VECTOR_ADD_LID]))
       (MATCH_MP HAS_DERIVATIVE_ADD));
qed by SUBGOAL_THEN
  `((\z:complex. w) has_derivative (\h:complex. vec 0:complex)) (at a) /\
     ((\z:complex. c * z) has_derivative (\h:complex. c * h)) (at a)`
  MP_TAC, first, second;
|miz}));;

(* Derivative of full polar path t -> w + Cx(r) * cexp(ii * Cx(drop t))      *)
let HAS_DERIVATIVE_POLAR_PATH = Miz3_inline.prove
 (`!w:complex r t:real^1.
     ((\t. w + Cx r * cexp(ii * Cx(drop t))) has_derivative
      (\h. Cx r * (cexp(ii * Cx(drop t)) * (ii * Cx(drop h))))) (at t)`,
  ("@binding:100/green.ml:1551:4:HAS_DERIVATIVE_POLAR_PATH:0", {miz|forall w r t.
    ((\t. w + Cx r * cexp (ii * Cx (drop t))) has_derivative
     (\h. Cx r * cexp (ii * Cx (drop t)) * ii * Cx (drop h)))
    (at t)
proof
  let w be real^2;
  let r be real;
  let t be real^1;
  (\t. w + Cx r * cexp (ii * Cx (drop t))) =
  (\z. w + Cx r * z) o (\t. cexp (ii * Cx (drop t))) [first] by REWRITE_TAC [o_DEF];
  ((\z. w + Cx r * z) o (\t. cexp (ii * Cx (drop t))) has_derivative
   (\h. Cx r * cexp (ii * Cx (drop t)) * ii * Cx (drop h)))
  (at t) [second]
  proof
    (\h. Cx r * cexp (ii * Cx (drop t)) * ii * Cx (drop h)) =
    (\h. Cx r * h) o (\h. cexp (ii * Cx (drop t)) * ii * Cx (drop h)) [first2] by REWRITE_TAC [o_DEF];
    ((\z. w + Cx r * z) o (\t. cexp (ii * Cx (drop t))) has_derivative
     (\h. Cx r * h) o (\h. cexp (ii * Cx (drop t)) * ii * Cx (drop h)))
    (at t) [second2]
    proof
      ((\t. cexp (ii * Cx (drop t))) has_derivative
       (\h. cexp (ii * Cx (drop t)) * ii * Cx (drop h)))
      (at t) /\
      ((\z. w + Cx r * z) has_derivative (\h. Cx r * h))
      (at ((\t. cexp (ii * Cx (drop t))) t)) [sufficient]
      proof
        thus ((\t. cexp (ii * Cx (drop t))) has_derivative
         (\h. cexp (ii * Cx (drop t)) * ii * Cx (drop h)))
        (at t) by MESON_TAC [HAS_DERIVATIVE_CEXP_POLAR];
        thus ((\z. w + Cx r * z) has_derivative (\h. Cx r * h))
        (at ((\t. cexp (ii * Cx (drop t))) t)) by REWRITE_TAC [HAS_DERIVATIVE_AFFINE_MUL];
      end;
    qed by MATCH_MP_TAC DIFF_CHAIN_AT, sufficient;
  qed by SUBGOAL_THEN
    `(\h:real^1. Cx r * (cexp(ii * Cx(drop(t:real^1))) * (ii * Cx(drop h)))) =
       ((\h:complex. Cx r * h) o
        (\h:real^1. cexp(ii * Cx(drop t)) * (ii * Cx(drop h))))`
    SUBST1_TAC, first2, second2;
qed by SUBGOAL_THEN
  `(\t:real^1. w + Cx r * cexp(ii * Cx(drop t))) =
     ((\z:complex. w + Cx r * z) o (\t:real^1. cexp(ii * Cx(drop t))))`
  SUBST1_TAC, first, second;
|miz}));;


(* Continuity helper: (\z. c * z) continuous on (:complex)                   *)
let CONTINUOUS_ON_COMPLEX_LMUL_FN = Miz3_inline.prove
 (`!c:complex. (\z:complex. c * z) continuous_on (:complex)`,
  ("@binding:100/green.ml:1570:4:CONTINUOUS_ON_COMPLEX_LMUL_FN:0", {miz|!c. ((\z. c * z) continuous_on (:real^2))
proof
  let c be real^2;
  linear (\z. c * z) [sufficient] by MATCH_ACCEPT_TAC LINEAR_COMPLEX_MUL;
qed by MATCH_MP_TAC LINEAR_CONTINUOUS_ON, sufficient;
|miz}));;

(* Continuity: t -> ii * Cx(drop t) on (:real^1)                             *)
let CONT_II_CX_DROP = Miz3_inline.prove
 (`(\t:real^1. ii * Cx(drop t)) continuous_on (:real^1)`,
  ("@binding:100/green.ml:1576:4:CONT_II_CX_DROP:0", {miz|(\t. ii * Cx (drop t)) continuous_on (:real^1)
proof
  (\t. Cx (drop t)) continuous_on (:real^1) /\
  (\z. ii * z) continuous_on IMAGE (\t. Cx (drop t)) (:real^1) [sufficient2]
  proof
    thus (\t. Cx (drop t)) continuous_on (:real^1)
    proof
      (\t. t) continuous_on (:real^1) [sufficient4] by REWRITE_TAC [CONTINUOUS_ON_ID];
    qed by MATCH_MP_TAC CONTINUOUS_ON_CX_DROP, sufficient4;
    thus (\z. ii * z) continuous_on IMAGE (\t. Cx (drop t)) (:real^1)
    proof
      exists s.
          (\z. ii * z) continuous_on s /\
          IMAGE (\t. Cx (drop t)) (:real^1) SUBSET s [sufficient3]
      proof
        take (:real^2);
      qed by REWRITE_TAC [SUBSET_UNIV; CONTINUOUS_ON_COMPLEX_LMUL_FN];
    qed by MATCH_MP_TAC CONTINUOUS_ON_SUBSET, sufficient3;
  end;
  (\z. ii * z) o (\t. Cx (drop t)) continuous_on (:real^1) [sufficient] by MATCH_MP_TAC CONTINUOUS_ON_COMPOSE, sufficient2;
qed by SUBGOAL_THEN
  `((\z:complex. ii * z) o (\t:real^1. Cx(drop t))) continuous_on (:real^1)`
  (fun th -> ACCEPT_TAC (REWRITE_RULE [o_DEF] th)), sufficient;
|miz}));;

(* Continuity: t -> cexp(ii * Cx(drop t)) on (:real^1)                       *)
let CONT_CEXP_POLAR = Miz3_inline.prove
 (`(\t:real^1. cexp(ii * Cx(drop t))) continuous_on (:real^1)`,
  ("@binding:100/green.ml:1588:4:CONT_CEXP_POLAR:0", {miz|(\t. cexp (ii * Cx (drop t))) continuous_on (:real^1)
proof
  (\t. ii * Cx (drop t)) continuous_on (:real^1) /\
  cexp continuous_on IMAGE (\t. ii * Cx (drop t)) (:real^1) [sufficient2]
  proof
    thus (\t. ii * Cx (drop t)) continuous_on (:real^1) by REWRITE_TAC [CONT_II_CX_DROP];
    thus cexp continuous_on IMAGE (\t. ii * Cx (drop t)) (:real^1)
    proof
      exists s.
          cexp continuous_on s /\
          IMAGE (\t. ii * Cx (drop t)) (:real^1) SUBSET s [sufficient3]
      proof
        take (:real^2);
      qed by REWRITE_TAC [SUBSET_UNIV; CONTINUOUS_ON_CEXP];
    qed by MATCH_MP_TAC CONTINUOUS_ON_SUBSET, sufficient3;
  end;
  cexp o (\t. ii * Cx (drop t)) continuous_on (:real^1) [sufficient] by MATCH_MP_TAC CONTINUOUS_ON_COMPOSE, sufficient2;
qed by SUBGOAL_THEN
  `(cexp o (\t:real^1. ii * Cx(drop t))) continuous_on (:real^1)`
  (fun th -> ACCEPT_TAC (REWRITE_RULE [o_DEF] th)), sufficient;
|miz}));;

(* Continuity: full polar path on (:real^1)                                  *)
let CONTINUOUS_ON_POLAR_PATH = Miz3_inline.prove
 (`!w:complex r.
     (\t. w + Cx r * cexp(ii * Cx(drop t))) continuous_on (:real^1)`,
  ("@binding:100/green.ml:1600:4:CONTINUOUS_ON_POLAR_PATH:0", {miz|!w r. ((\t. w + Cx r * cexp (ii * Cx (drop t))) continuous_on (:real^1))
proof
  let w be real^2;
  let r be real;
  (\t. cexp (ii * Cx (drop t))) continuous_on (:real^1) /\
  (\z. w + Cx r * z) continuous_on
  IMAGE (\t. cexp (ii * Cx (drop t))) (:real^1) [sufficient2]
  proof
    thus (\t. cexp (ii * Cx (drop t))) continuous_on (:real^1) by REWRITE_TAC [CONT_CEXP_POLAR];
    thus (\z. w + Cx r * z) continuous_on
    IMAGE (\t. cexp (ii * Cx (drop t))) (:real^1)
    proof
      exists s.
          (\z. w + Cx r * z) continuous_on s /\
          IMAGE (\t. cexp (ii * Cx (drop t))) (:real^1) SUBSET s [sufficient3]
      proof
        take (:real^2);
        (\z. Cx r * z) continuous_on (:real^2) /\
        (\z. w + z) continuous_on IMAGE (\z. Cx r * z) (:real^2) [sufficient6]
        proof
          thus (\z. Cx r * z) continuous_on (:real^2) by REWRITE_TAC [CONTINUOUS_ON_COMPLEX_LMUL_FN];
          thus (\z. w + z) continuous_on IMAGE (\z. Cx r * z) (:real^2)
          proof
            exists s.
                (\z. w + z) continuous_on s /\
                IMAGE (\z. Cx r * z) (:real^2) SUBSET s [sufficient7]
            proof
              take (:real^2);
              (\z. w) continuous_on (:real^2) /\ (\z. z) continuous_on (:real^2) [sufficient9] by REWRITE_TAC [CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
              (\z. w + z) continuous_on (:real^2) [sufficient8] by MATCH_MP_TAC CONTINUOUS_ON_ADD, sufficient9;
            qed by REWRITE_TAC [SUBSET_UNIV], sufficient8;
          qed by MATCH_MP_TAC CONTINUOUS_ON_SUBSET, sufficient7;
        end;
        (\z. w + z) o (\z. Cx r * z) continuous_on (:real^2) [sufficient5] by MATCH_MP_TAC CONTINUOUS_ON_COMPOSE, sufficient6;
        (\z. w + Cx r * z) continuous_on (:real^2) [sufficient4] by SUBGOAL_THEN
          `((\z:complex. w + z) o (\z:complex. Cx r * z)) continuous_on (:complex)`
          (fun th -> ACCEPT_TAC (REWRITE_RULE [o_DEF] th)), sufficient5;
      qed by REWRITE_TAC [SUBSET_UNIV], sufficient4;
    qed by MATCH_MP_TAC CONTINUOUS_ON_SUBSET, sufficient3;
  end;
  (\z. w + Cx r * z) o (\t. cexp (ii * Cx (drop t))) continuous_on
  (:real^1) [sufficient] by MATCH_MP_TAC CONTINUOUS_ON_COMPOSE, sufficient2;
qed by SUBGOAL_THEN
  `((\z:complex. w + Cx r * z) o (\t:real^1. cexp(ii * Cx(drop t))))
     continuous_on (:real^1)`
  (fun th -> ACCEPT_TAC (REWRITE_RULE [o_DEF] th)), sufficient;
|miz}));;

(* Continuity on the interval [0, 2*pi]                                      *)
let CONTINUOUS_ON_POLAR_PATH_INTERVAL = Miz3_inline.prove
 (`!w:complex r.
     (\t. w + Cx r * cexp(ii * Cx(drop t))) continuous_on
     interval[vec 0:real^1, lift(&2 * pi)]`,
  ("@binding:100/green.ml:1623:4:CONTINUOUS_ON_POLAR_PATH_INTERVAL:0", {miz|(forall w r.
    (\t. w + Cx r * cexp (ii * Cx (drop t))) continuous_on
    interval [vec 0,lift (&2 * pi)])
proof
  let w be real^2;
  let r be real;
  exists s.
      (\t. w + Cx r * cexp (ii * Cx (drop t))) continuous_on s /\
      interval [vec 0,lift (&2 * pi)] SUBSET s [sufficient]
  proof
    take (:real^1);
  qed by REWRITE_TAC [SUBSET_UNIV; CONTINUOUS_ON_POLAR_PATH];
qed by MATCH_MP_TAC CONTINUOUS_ON_SUBSET, sufficient;
|miz}));;

(* f composed with polar path continuous                                     *)
let CONTINUOUS_ON_F_POLAR = Miz3_inline.prove
 (`!f:complex->complex w r.
     f continuous_on (:complex)
     ==> (\t. f(w + Cx r * cexp(ii * Cx(drop t)))) continuous_on
         interval[vec 0:real^1, lift(&2 * pi)]`,
  ("@binding:100/green.ml:1632:4:CONTINUOUS_ON_F_POLAR:0", {miz|!(f:real^2->real^2) w r. (f continuous_on (:real^2)
==> (\t. f (w + Cx r * cexp (ii * Cx (drop t)))) continuous_on
    interval [vec 0,lift (&2 * pi)])
proof
  let f be real^2->real^2;
  let w be real^2;
  let r be real;
  assume f continuous_on (:real^2) [hyp];
  (\t. w + Cx r * cexp (ii * Cx (drop t))) continuous_on
  interval [vec 0,lift (&2 * pi)] /\
  f continuous_on
  IMAGE (\t. w + Cx r * cexp (ii * Cx (drop t)))
  (interval [vec 0,lift (&2 * pi)]) [sufficient2]
  proof
    thus ((\t. w + Cx r * cexp (ii * Cx (drop t))) continuous_on
    interval [vec 0,lift (&2 * pi)]) by REWRITE_TAC [CONTINUOUS_ON_POLAR_PATH_INTERVAL];
    thus f continuous_on
    IMAGE (\t. w + Cx r * cexp (ii * Cx (drop t)))
    (interval [vec 0,lift (&2 * pi)])
    proof
      exists s.
          f continuous_on s /\
          IMAGE (\t. w + Cx r * cexp (ii * Cx (drop t)))
          (interval [vec 0,lift (&2 * pi)]) SUBSET
          s [sufficient3]
      proof
        take (:real^2);
      qed by ASM_REWRITE_TAC [SUBSET_UNIV], hyp;
    qed by MATCH_MP_TAC CONTINUOUS_ON_SUBSET, sufficient3;
  end;
  (f o (\t. w + Cx r * cexp (ii * Cx (drop t))) continuous_on
  interval [vec 0,lift (&2 * pi)]) [sufficient] by MATCH_MP_TAC CONTINUOUS_ON_COMPOSE, sufficient2;
qed by SUBGOAL_THEN
  `((f:complex->complex) o
     (\t:real^1. w + Cx r * cexp(ii * Cx(drop t)))) continuous_on
     interval[vec 0:real^1, lift(&2 * pi)]`
  (fun th -> ACCEPT_TAC (REWRITE_RULE [o_DEF] th)), hyp, sufficient;
|miz}));;

(* Vector derivative of f composed with polar path                           *)
let HAS_VECTOR_DERIVATIVE_F_POLAR = Miz3_inline.prove
 (`!f:complex->complex w r t.
     f differentiable at (w + Cx r * cexp(ii * Cx(drop t)))
     ==> ((\t. f(w + Cx r * cexp(ii * Cx(drop t))))
          has_vector_derivative
          (frechet_derivative f (at (w + Cx r * cexp(ii * Cx(drop t))))
            (Cx r * cexp(ii * Cx(drop t)) * ii)))
         (at t)`,
  ("@binding:100/green.ml:1649:4:HAS_VECTOR_DERIVATIVE_F_POLAR:0", {miz|!(f:real^2->real^2) w r t. (f differentiable at (w + Cx r * cexp (ii * Cx (drop t)))
==> ((\t. f (w + Cx r * cexp (ii * Cx (drop t)))) has_vector_derivative
     frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
     (Cx r * cexp (ii * Cx (drop t)) * ii))
    (at t))
proof
  let f be real^2->real^2;
  let w be real^2;
  let r be real;
  let t be real^1;
  assume f differentiable at (w + Cx r * cexp (ii * Cx (drop t))) [hyp];
  ((\t. f (w + Cx r * cexp (ii * Cx (drop t)))) has_derivative
   (\h.
        frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
        (Cx r * cexp (ii * Cx (drop t)) * ii * Cx (drop h))))
  (at t) [fact]
  proof
    (\t. f (w + Cx r * cexp (ii * Cx (drop t)))) =
    f o (\t. w + Cx r * cexp (ii * Cx (drop t))) [first3] by REWRITE_TAC [o_DEF];
    (f o (\t. w + Cx r * cexp (ii * Cx (drop t))) has_derivative
     (\h.
          frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
          (Cx r * cexp (ii * Cx (drop t)) * ii * Cx (drop h))))
    (at t) [second2]
    proof
      (\h.
           frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
           (Cx r * cexp (ii * Cx (drop t)) * ii * Cx (drop h))) =
      frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t)))) o
      (\h. Cx r * cexp (ii * Cx (drop t)) * ii * Cx (drop h)) [first4] by REWRITE_TAC [o_DEF];
      (f o (\t. w + Cx r * cexp (ii * Cx (drop t))) has_derivative
       frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t)))) o
       (\h. Cx r * cexp (ii * Cx (drop t)) * ii * Cx (drop h)))
      (at t) [second3]
      proof
        ((\t. w + Cx r * cexp (ii * Cx (drop t))) has_derivative
         (\h. Cx r * cexp (ii * Cx (drop t)) * ii * Cx (drop h)))
        (at t) /\
        (f has_derivative
         frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t)))))
        (at ((\t. w + Cx r * cexp (ii * Cx (drop t))) t)) [sufficient6]
        proof
          thus ((\t. w + Cx r * cexp (ii * Cx (drop t))) has_derivative
           (\h. Cx r * cexp (ii * Cx (drop t)) * ii * Cx (drop h)))
          (at t) by REWRITE_TAC [HAS_DERIVATIVE_POLAR_PATH];
          thus (f has_derivative
           frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t)))))
          (at ((\t. w + Cx r * cexp (ii * Cx (drop t))) t))
          proof
            (f has_derivative
             frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t)))))
            (at (w + Cx r * cexp (ii * Cx (drop t))))
            ==> (f has_derivative
                 frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t)))))
                (at ((\t. w + Cx r * cexp (ii * Cx (drop t))) t)) [sufficient7] by REWRITE_TAC [];
          qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [FRECHET_DERIVATIVE_WORKS])), hyp, sufficient7;
        end;
      qed by MATCH_MP_TAC DIFF_CHAIN_AT, sufficient6;
    qed by SUBGOAL_THEN
      `(\h:real^1. frechet_derivative (f:complex->complex)
                        (at (w + Cx r * cexp(ii * Cx(drop(t:real^1)))))
                        (Cx r * (cexp(ii * Cx(drop t)) * (ii * Cx(drop h))))) =
           (frechet_derivative f (at (w + Cx r * cexp(ii * Cx(drop t)))) o
            (\h:real^1. Cx r * (cexp(ii * Cx(drop t)) * (ii * Cx(drop h)))))`
      SUBST1_TAC, hyp, first4, second3;
  qed by SUBGOAL_THEN
    `(\t:real^1. (f:complex->complex)(w + Cx r * cexp(ii * Cx(drop t)))) =
         (f o (\t:real^1. w + Cx r * cexp(ii * Cx(drop t))))`
    SUBST1_TAC, hyp, first3, second2;
  (\h.
       drop h %
       frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
       (Cx r * cexp (ii * Cx (drop t)) * ii)) =
  (\h.
       frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
       (Cx r * cexp (ii * Cx (drop t)) * ii * Cx (drop h))) [first]
  proof
    now [sufficient3]
      let h be real^1;
      thus drop h %
      frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
      (Cx r * cexp (ii * Cx (drop t)) * ii) =
      frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
      (Cx r * cexp (ii * Cx (drop t)) * ii * Cx (drop h))
      proof
        Cx r * cexp (ii * Cx (drop t)) * ii * Cx (drop h) =
        drop h % (Cx r * cexp (ii * Cx (drop t)) * ii) [first2]
        proof
          complex
          (r *
           (Re (cexp (complex (Re ii * drop t,Im ii * drop t))) * Re ii * drop h -
            Im (cexp (complex (Re ii * drop t,Im ii * drop t))) * Im ii * drop h) -
           &0 *
           (Re (cexp (complex (Re ii * drop t,Im ii * drop t))) * Im ii * drop h +
            Im (cexp (complex (Re ii * drop t,Im ii * drop t))) * Re ii * drop h),
           r *
           (Re (cexp (complex (Re ii * drop t,Im ii * drop t))) * Im ii * drop h +
            Im (cexp (complex (Re ii * drop t,Im ii * drop t))) * Re ii * drop h) +
           &0 *
           (Re (cexp (complex (Re ii * drop t,Im ii * drop t))) * Re ii * drop h -
            Im (cexp (complex (Re ii * drop t,Im ii * drop t))) * Im ii * drop h)) =
          complex
          (drop h *
           (r *
            (Re (cexp (complex (Re ii * drop t,Im ii * drop t))) * Re ii -
             Im (cexp (complex (Re ii * drop t,Im ii * drop t))) * Im ii) -
            &0 *
            (Re (cexp (complex (Re ii * drop t,Im ii * drop t))) * Im ii +
             Im (cexp (complex (Re ii * drop t,Im ii * drop t))) * Re ii)) -
           &0 *
           (r *
            (Re (cexp (complex (Re ii * drop t,Im ii * drop t))) * Im ii +
             Im (cexp (complex (Re ii * drop t,Im ii * drop t))) * Re ii) +
            &0 *
            (Re (cexp (complex (Re ii * drop t,Im ii * drop t))) * Re ii -
             Im (cexp (complex (Re ii * drop t,Im ii * drop t))) * Im ii)),
           drop h *
           (r *
            (Re (cexp (complex (Re ii * drop t,Im ii * drop t))) * Im ii +
             Im (cexp (complex (Re ii * drop t,Im ii * drop t))) * Re ii) +
            &0 *
            (Re (cexp (complex (Re ii * drop t,Im ii * drop t))) * Re ii -
             Im (cexp (complex (Re ii * drop t,Im ii * drop t))) * Im ii)) +
           &0 *
           (r *
            (Re (cexp (complex (Re ii * drop t,Im ii * drop t))) * Re ii -
             Im (cexp (complex (Re ii * drop t,Im ii * drop t))) * Im ii) -
            &0 *
            (Re (cexp (complex (Re ii * drop t,Im ii * drop t))) * Im ii +
             Im (cexp (complex (Re ii * drop t,Im ii * drop t))) * Re ii))) [sufficient4] by (REWRITE_TAC [COMPLEX_EQ; RE; IM] THEN REAL_ARITH_TAC), hyp, fact;
        qed by REWRITE_TAC
          [COMPLEX_CMUL;
          CX_DEF;
          complex_mul;
          RE;
          IM;
          REAL_MUL_RZERO;
          REAL_SUB_RZERO;
          REAL_ADD_LID], sufficient4;
        drop h %
        frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
        (Cx r * cexp (ii * Cx (drop t)) * ii) =
        frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
        (drop h % (Cx r * cexp (ii * Cx (drop t)) * ii)) [second]
        proof
          linear (frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))) [sufficient5] by MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE, hyp;
        qed by SUBGOAL_THEN
          `linear (frechet_derivative (f:complex->complex)
                          (at (w + Cx r * cexp(ii * Cx(drop(t:real^1))))))`
          (fun th -> REWRITE_TAC [MATCH_MP LINEAR_CMUL th]), hyp, fact, sufficient5;
      qed by SUBGOAL_THEN
        `Cx r * (cexp(ii * Cx(drop t)) * (ii * Cx(drop(h:real^1)))) =
               drop h % (Cx r * cexp(ii * Cx(drop t)) * ii)`
        SUBST1_TAC, hyp, fact, first2, second;
    end;
    forall x.
        drop x %
        frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
        (Cx r * cexp (ii * Cx (drop t)) * ii) =
        frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
        (Cx r * cexp (ii * Cx (drop t)) * ii * Cx (drop x)) [sufficient2] by X_GEN_TAC `h:real^1`, hyp, fact, sufficient3;
  qed by REWRITE_TAC [FUN_EQ_THM], sufficient2;
  ((\t. f (w + Cx r * cexp (ii * Cx (drop t)))) has_derivative
   (\x.
        drop x %
        frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
        (Cx r * cexp (ii * Cx (drop t)) * ii)))
  (at t) [sufficient] by SUBGOAL_THEN
    `(\h:real^1. drop h % frechet_derivative (f:complex->complex)
                      (at (w + Cx r * cexp(ii * Cx(drop(t:real^1)))))
                      (Cx r * cexp(ii * Cx(drop t)) * ii)) =
         (\h:real^1. frechet_derivative f
                      (at (w + Cx r * cexp(ii * Cx(drop t))))
                      (Cx r * (cexp(ii * Cx(drop t)) * (ii * Cx(drop h)))))`
    SUBST1_TAC, hyp, fact, first, fact;
qed by REWRITE_TAC [has_vector_derivative], sufficient;
|miz}));;

(* Angular FTC: integral of derivative along polar path                      *)
let ANGULAR_FTC = Miz3_inline.prove
 (`!f:complex->complex w r.
     f continuous_on (:complex) /\
     f differentiable_on (:complex)
     ==> ((\t. frechet_derivative f (at (w + Cx r * cexp(ii * Cx(drop t))))
                (Cx r * cexp(ii * Cx(drop t)) * ii))
          has_integral
          (f(w + Cx r * cexp(ii * Cx(drop(lift(&2 * pi))))) -
           f(w + Cx r * cexp(ii * Cx(drop(vec 0))))))
         (interval[vec 0, lift(&2 * pi)])`,
  ("@binding:100/green.ml:1706:4:ANGULAR_FTC:0", {miz|!f w r. (f continuous_on (:real^2) /\ f differentiable_on (:real^2)
==> ((\t.
          frechet_derivative f
          (at (w + Cx r * cexp (ii * Cx (drop t))))
          (Cx r * cexp (ii * Cx (drop t)) * ii)) has_integral
     f (w + Cx r * cexp (ii * Cx (drop (lift (&2 * pi))))) -
     f (w + Cx r * cexp (ii * Cx (drop (vec 0)))))
    (interval [vec 0,lift (&2 * pi)]))
proof
  let f be real^2->real^2;
  let w be real^2;
  let r be real;
  assume f continuous_on (:real^2) /\ f differentiable_on (:real^2) [hyp];
  ((((/\) :bool->bool->bool)
    (((real_le :real->real->bool)
      ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
     (((real_mul :real->real->real)
       ((real_of_num :num->real)
        ((NUMERAL :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))) (pi :real))))
   ((((/\) :bool->bool->bool)
     ((((continuous_on) :(real^1->real^2)->(real^1->bool)->bool)
       (\(_4319136 :real^1).
        ((f :real^2->real^2)
         (((vector_add :real^2->real^2->real^2) (w :real^2))
          (((complex_mul :real^2->real^2->real^2)
            ((Cx :real->real^2) (r :real)))
           ((cexp :real^2->real^2)
            (((complex_mul :real^2->real^2->real^2) (ii :real^2))
             ((Cx :real->real^2)
              ((drop :real^1->real) (_4319136 :real^1))))))))))
      ((closed_interval :(real^1#real^1)list->real^1->bool)
       (((CONS :real^1#real^1->(real^1#real^1)list->(real^1#real^1)list)
         ((((,) :real^1->real^1->real^1#real^1)
           ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
          ((lift :real->real^1)
           (((real_mul :real->real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
            (pi :real))))) (NIL :(real^1#real^1)list)))))
    (((!) :(real^1->bool)->bool)
     (\(x :real^1).
      ((((==>) :bool->bool->bool)
        ((((IN) :real^1->(real^1->bool)->bool) (x :real^1))
         ((open_interval :real^1#real^1->real^1->bool)
          ((((,) :real^1->real^1->real^1#real^1)
            ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
           ((lift :real->real^1)
            (((real_mul :real->real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
             (pi :real)))))))
       (((((has_vector_derivative) :(real^1->real^2)->real^2->(real^1)net->bool)
          (\(_4319136 :real^1).
           ((f :real^2->real^2)
            (((vector_add :real^2->real^2->real^2) (w :real^2))
             (((complex_mul :real^2->real^2->real^2)
               ((Cx :real->real^2) (r :real)))
              ((cexp :real^2->real^2)
               (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                ((Cx :real->real^2)
                 ((drop :real^1->real) (_4319136 :real^1))))))))))
         ((((frechet_derivative :(real^2->real^2)->(real^2)net->real^2->real^2)
            (f :real^2->real^2))
           ((at :real^2->(real^2)net)
            (((vector_add :real^2->real^2->real^2) (w :real^2))
             (((complex_mul :real^2->real^2->real^2)
               ((Cx :real->real^2) (r :real)))
              ((cexp :real^2->real^2)
               (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                ((Cx :real->real^2) ((drop :real^1->real) (x :real^1)))))))))
          (((complex_mul :real^2->real^2->real^2)
            ((Cx :real->real^2) (r :real)))
           (((complex_mul :real^2->real^2->real^2)
             ((cexp :real^2->real^2)
              (((complex_mul :real^2->real^2->real^2) (ii :real^2))
               ((Cx :real->real^2) ((drop :real^1->real) (x :real^1))))))
            (ii :real^2))))) ((at :real^1->(real^1)net) (x :real^1)))))))) [sufficient2]
  proof
    thus &0 <= &2 * pi by (MP_TAC PI_POS THEN REAL_ARITH_TAC), hyp;
    thus ((((/\) :bool->bool->bool)
      ((((continuous_on) :(real^1->real^2)->(real^1->bool)->bool)
        (\(_4319136 :real^1).
         ((f :real^2->real^2)
          (((vector_add :real^2->real^2->real^2) (w :real^2))
           (((complex_mul :real^2->real^2->real^2)
             ((Cx :real->real^2) (r :real)))
            ((cexp :real^2->real^2)
             (((complex_mul :real^2->real^2->real^2) (ii :real^2))
              ((Cx :real->real^2)
               ((drop :real^1->real) (_4319136 :real^1))))))))))
       ((closed_interval :(real^1#real^1)list->real^1->bool)
        (((CONS :real^1#real^1->(real^1#real^1)list->(real^1#real^1)list)
          ((((,) :real^1->real^1->real^1#real^1)
            ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
           ((lift :real->real^1)
            (((real_mul :real->real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
             (pi :real))))) (NIL :(real^1#real^1)list)))))
     (((!) :(real^1->bool)->bool)
      (\(x :real^1).
       ((((==>) :bool->bool->bool)
         ((((IN) :real^1->(real^1->bool)->bool) (x :real^1))
          ((open_interval :real^1#real^1->real^1->bool)
           ((((,) :real^1->real^1->real^1#real^1)
             ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
            ((lift :real->real^1)
             (((real_mul :real->real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
              (pi :real)))))))
        (((((has_vector_derivative) :(real^1->real^2)->real^2->(real^1)net->bool)
           (\(_4319136 :real^1).
            ((f :real^2->real^2)
             (((vector_add :real^2->real^2->real^2) (w :real^2))
              (((complex_mul :real^2->real^2->real^2)
                ((Cx :real->real^2) (r :real)))
               ((cexp :real^2->real^2)
                (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                 ((Cx :real->real^2)
                  ((drop :real^1->real) (_4319136 :real^1))))))))))
          ((((frechet_derivative :(real^2->real^2)->(real^2)net->real^2->real^2)
             (f :real^2->real^2))
            ((at :real^2->(real^2)net)
             (((vector_add :real^2->real^2->real^2) (w :real^2))
              (((complex_mul :real^2->real^2->real^2)
                ((Cx :real->real^2) (r :real)))
               ((cexp :real^2->real^2)
                (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                 ((Cx :real->real^2) ((drop :real^1->real) (x :real^1)))))))))
           (((complex_mul :real^2->real^2->real^2)
             ((Cx :real->real^2) (r :real)))
            (((complex_mul :real^2->real^2->real^2)
              ((cexp :real^2->real^2)
               (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                ((Cx :real->real^2) ((drop :real^1->real) (x :real^1))))))
             (ii :real^2))))) ((at :real^1->(real^1)net) (x :real^1)))))))
    proof
      thus ((((continuous_on) :(real^1->real^2)->(real^1->bool)->bool)
        (\(_4319136 :real^1).
         ((f :real^2->real^2)
          (((vector_add :real^2->real^2->real^2) (w :real^2))
           (((complex_mul :real^2->real^2->real^2)
             ((Cx :real->real^2) (r :real)))
            ((cexp :real^2->real^2)
             (((complex_mul :real^2->real^2->real^2) (ii :real^2))
              ((Cx :real->real^2) ((drop :real^1->real) (_4319136 :real^1))))))))))
       ((closed_interval :(real^1#real^1)list->real^1->bool)
        (((CONS :real^1#real^1->(real^1#real^1)list->(real^1#real^1)list)
          ((((,) :real^1->real^1->real^1#real^1)
            ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
           ((lift :real->real^1)
            (((real_mul :real->real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
             (pi :real))))) (NIL :(real^1#real^1)list)))) by MATCH_MP_TAC CONTINUOUS_ON_F_POLAR, hyp;
      thus (((!) :(real^1->bool)->bool)
       (\(x :real^1).
        ((((==>) :bool->bool->bool)
          ((((IN) :real^1->(real^1->bool)->bool) (x :real^1))
           ((open_interval :real^1#real^1->real^1->bool)
            ((((,) :real^1->real^1->real^1#real^1)
              ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
             ((lift :real->real^1)
              (((real_mul :real->real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (pi :real)))))))
         (((((has_vector_derivative) :(real^1->real^2)->real^2->(real^1)net->bool)
            (\(_4319136 :real^1).
             ((f :real^2->real^2)
              (((vector_add :real^2->real^2->real^2) (w :real^2))
               (((complex_mul :real^2->real^2->real^2)
                 ((Cx :real->real^2) (r :real)))
                ((cexp :real^2->real^2)
                 (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                  ((Cx :real->real^2)
                   ((drop :real^1->real) (_4319136 :real^1))))))))))
           ((((frechet_derivative :(real^2->real^2)->(real^2)net->real^2->real^2)
              (f :real^2->real^2))
             ((at :real^2->(real^2)net)
              (((vector_add :real^2->real^2->real^2) (w :real^2))
               (((complex_mul :real^2->real^2->real^2)
                 ((Cx :real->real^2) (r :real)))
                ((cexp :real^2->real^2)
                 (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                  ((Cx :real->real^2) ((drop :real^1->real) (x :real^1)))))))))
            (((complex_mul :real^2->real^2->real^2)
              ((Cx :real->real^2) (r :real)))
             (((complex_mul :real^2->real^2->real^2)
               ((cexp :real^2->real^2)
                (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                 ((Cx :real->real^2) ((drop :real^1->real) (x :real^1))))))
              (ii :real^2))))) ((at :real^1->(real^1)net) (x :real^1))))))
      proof
        now [sufficient3]
          let t be real^1;
          thus ((((==>) :bool->bool->bool)
            ((((IN) :real^1->(real^1->bool)->bool) (t :real^1))
             ((open_interval :real^1#real^1->real^1->bool)
              ((((,) :real^1->real^1->real^1#real^1)
                ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
               ((lift :real->real^1)
                (((real_mul :real->real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (pi :real)))))))
           (((((has_vector_derivative) :(real^1->real^2)->real^2->(real^1)net->bool)
              (\(_4319136 :real^1).
               ((f :real^2->real^2)
                (((vector_add :real^2->real^2->real^2) (w :real^2))
                 (((complex_mul :real^2->real^2->real^2)
                   ((Cx :real->real^2) (r :real)))
                  ((cexp :real^2->real^2)
                   (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                    ((Cx :real->real^2)
                     ((drop :real^1->real) (_4319136 :real^1))))))))))
             ((((frechet_derivative :(real^2->real^2)->(real^2)net->real^2->real^2)
                (f :real^2->real^2))
               ((at :real^2->(real^2)net)
                (((vector_add :real^2->real^2->real^2) (w :real^2))
                 (((complex_mul :real^2->real^2->real^2)
                   ((Cx :real->real^2) (r :real)))
                  ((cexp :real^2->real^2)
                   (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                    ((Cx :real->real^2) ((drop :real^1->real) (t :real^1)))))))))
              (((complex_mul :real^2->real^2->real^2)
                ((Cx :real->real^2) (r :real)))
               (((complex_mul :real^2->real^2->real^2)
                 ((cexp :real^2->real^2)
                  (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                   ((Cx :real->real^2) ((drop :real^1->real) (t :real^1))))))
                (ii :real^2))))) ((at :real^1->(real^1)net) (t :real^1))))
          proof
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((real_lt :real->real->bool)
                  ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
                 ((drop :real^1->real) (t :real^1))))
               (((real_lt :real->real->bool) ((drop :real^1->real) (t :real^1)))
                (((real_mul :real->real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))) (pi :real)))))
             (((((has_vector_derivative) :(real^1->real^2)->real^2->(real^1)net->bool)
                (\(_4319136 :real^1).
                 ((f :real^2->real^2)
                  (((vector_add :real^2->real^2->real^2) (w :real^2))
                   (((complex_mul :real^2->real^2->real^2)
                     ((Cx :real->real^2) (r :real)))
                    ((cexp :real^2->real^2)
                     (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                      ((Cx :real->real^2)
                       ((drop :real^1->real) (_4319136 :real^1))))))))))
               ((((frechet_derivative :(real^2->real^2)->(real^2)net->real^2->real^2)
                  (f :real^2->real^2))
                 ((at :real^2->(real^2)net)
                  (((vector_add :real^2->real^2->real^2) (w :real^2))
                   (((complex_mul :real^2->real^2->real^2)
                     ((Cx :real->real^2) (r :real)))
                    ((cexp :real^2->real^2)
                     (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                      ((Cx :real->real^2) ((drop :real^1->real) (t :real^1)))))))))
                (((complex_mul :real^2->real^2->real^2)
                  ((Cx :real->real^2) (r :real)))
                 (((complex_mul :real^2->real^2->real^2)
                   ((cexp :real^2->real^2)
                    (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                     ((Cx :real->real^2) ((drop :real^1->real) (t :real^1))))))
                  (ii :real^2))))) ((at :real^1->(real^1)net) (t :real^1)))) [sufficient4]
            proof
              assume &0 < drop t /\ drop t < &2 * pi [hyp2];
              f differentiable at (w + Cx r * cexp (ii * Cx (drop t))) [sufficient5] by ASM_MESON_TAC [DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV], hyp, hyp2;
            qed by MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_F_POLAR, sufficient5;
          qed by REWRITE_TAC [IN_INTERVAL_1; DROP_VEC; LIFT_DROP], sufficient4;
        end;
      qed by X_GEN_TAC `t:real^1`, hyp, sufficient3;
    end;
  end;
  ((((/\) :bool->bool->bool)
    (((real_le :real->real->bool)
      ((drop :real^1->real)
       ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num)))))
     ((drop :real^1->real)
      ((lift :real->real^1)
       (((real_mul :real->real->real)
         ((real_of_num :num->real)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))) (pi :real))))))
   ((((/\) :bool->bool->bool)
     ((((continuous_on) :(real^1->real^2)->(real^1->bool)->bool)
       (\(_4319136 :real^1).
        ((f :real^2->real^2)
         (((vector_add :real^2->real^2->real^2) (w :real^2))
          (((complex_mul :real^2->real^2->real^2)
            ((Cx :real->real^2) (r :real)))
           ((cexp :real^2->real^2)
            (((complex_mul :real^2->real^2->real^2) (ii :real^2))
             ((Cx :real->real^2)
              ((drop :real^1->real) (_4319136 :real^1))))))))))
      ((closed_interval :(real^1#real^1)list->real^1->bool)
       (((CONS :real^1#real^1->(real^1#real^1)list->(real^1#real^1)list)
         ((((,) :real^1->real^1->real^1#real^1)
           ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
          ((lift :real->real^1)
           (((real_mul :real->real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
            (pi :real))))) (NIL :(real^1#real^1)list)))))
    (((!) :(real^1->bool)->bool)
     (\(x :real^1).
      ((((==>) :bool->bool->bool)
        ((((IN) :real^1->(real^1->bool)->bool) (x :real^1))
         ((open_interval :real^1#real^1->real^1->bool)
          ((((,) :real^1->real^1->real^1#real^1)
            ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
           ((lift :real->real^1)
            (((real_mul :real->real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
             (pi :real)))))))
       (((((has_vector_derivative) :(real^1->real^2)->real^2->(real^1)net->bool)
          (\(_4319136 :real^1).
           ((f :real^2->real^2)
            (((vector_add :real^2->real^2->real^2) (w :real^2))
             (((complex_mul :real^2->real^2->real^2)
               ((Cx :real->real^2) (r :real)))
              ((cexp :real^2->real^2)
               (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                ((Cx :real->real^2)
                 ((drop :real^1->real) (_4319136 :real^1))))))))))
         ((\(t :real^1).
           ((((frechet_derivative :(real^2->real^2)->(real^2)net->real^2->real^2)
              (f :real^2->real^2))
             ((at :real^2->(real^2)net)
              (((vector_add :real^2->real^2->real^2) (w :real^2))
               (((complex_mul :real^2->real^2->real^2)
                 ((Cx :real->real^2) (r :real)))
                ((cexp :real^2->real^2)
                 (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                  ((Cx :real->real^2) ((drop :real^1->real) (t :real^1)))))))))
            (((complex_mul :real^2->real^2->real^2)
              ((Cx :real->real^2) (r :real)))
             (((complex_mul :real^2->real^2->real^2)
               ((cexp :real^2->real^2)
                (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                 ((Cx :real->real^2) ((drop :real^1->real) (t :real^1))))))
              (ii :real^2))))) (x :real^1)))
        ((at :real^1->(real^1)net) (x :real^1)))))))) [sufficient] by REWRITE_TAC [DROP_VEC; LIFT_DROP], sufficient2;
qed by MATCH_MP_TAC FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR, sufficient;
|miz}));;

(* The angular integral is zero by 2*pi-periodicity of exp                   *)
let ANGULAR_INTEGRAL_ZERO = Miz3_inline.prove
 (`!f:complex->complex w r.
     f continuous_on (:complex) /\
     f differentiable_on (:complex)
     ==> integral (interval[vec 0, lift(&2 * pi)])
           (\t. frechet_derivative f (at (w + Cx r * cexp(ii * Cx(drop t))))
                  (Cx r * cexp(ii * Cx(drop t)) * ii)) = vec 0`,
  ("@binding:100/green.ml:1731:4:ANGULAR_INTEGRAL_ZERO:0", {miz|!(f:real^2->real^2) w r. (f continuous_on (:real^2) /\ f differentiable_on (:real^2)
==> integral (interval [vec 0,lift (&2 * pi)])
    (\t.
         frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
         (Cx r * cexp (ii * Cx (drop t)) * ii)) =
    vec 0)
proof
  let f be real^2->real^2;
  let w be real^2;
  let r be real;
  assume f continuous_on (:real^2) /\ f differentiable_on (:real^2) [hyp];
  ((\t.
        frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
        (Cx r * cexp (ii * Cx (drop t)) * ii)) has_integral
   f (w + Cx r * cexp (ii * Cx (&2 * pi))) -
   f (w + Cx r * cexp (ii * Cx (&0))))
  (interval [vec 0,lift (&2 * pi)])
  ==> ((\t.
            frechet_derivative f
            (at (w + Cx r * cexp (ii * Cx (drop t))))
            (Cx r * cexp (ii * Cx (drop t)) * ii)) has_integral
       vec 0)
      (interval [vec 0,lift (&2 * pi)]) [sufficient4] by REWRITE_TAC [CEXP_2PII; CEXP_0II; COMPLEX_MUL_RID; VECTOR_SUB_REFL];
  ((\t.
        frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
        (Cx r * cexp (ii * Cx (drop t)) * ii)) has_integral
   f (w + Cx r * cexp (ii * Cx (drop (lift (&2 * pi))))) -
   f (w + Cx r * cexp (ii * Cx (drop (vec 0)))))
  (interval [vec 0,lift (&2 * pi)])
  ==> ((\t.
            frechet_derivative f
            (at (w + Cx r * cexp (ii * Cx (drop t))))
            (Cx r * cexp (ii * Cx (drop t)) * ii)) has_integral
       vec 0)
      (interval [vec 0,lift (&2 * pi)]) [sufficient3] by REWRITE_TAC [LIFT_DROP; DROP_VEC], sufficient4;
  (f continuous_on (:real^2) /\ f differentiable_on (:real^2)
   ==> ((\t.
             frechet_derivative f
             (at (w + Cx r * cexp (ii * Cx (drop t))))
             (Cx r * cexp (ii * Cx (drop t)) * ii)) has_integral
        f (w + Cx r * cexp (ii * Cx (drop (lift (&2 * pi))))) -
        f (w + Cx r * cexp (ii * Cx (drop (vec 0)))))
       (interval [vec 0,lift (&2 * pi)]))
  ==> ((\t.
            frechet_derivative f
            (at (w + Cx r * cexp (ii * Cx (drop t))))
            (Cx r * cexp (ii * Cx (drop t)) * ii)) has_integral
       vec 0)
      (interval [vec 0,lift (&2 * pi)]) [sufficient2] by ASM_REWRITE_TAC [], hyp, sufficient3;
  ((\t.
        frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
        (Cx r * cexp (ii * Cx (drop t)) * ii)) has_integral
   vec 0)
  (interval [vec 0,lift (&2 * pi)]) [sufficient] by MP_TAC
    (SPECL
       [`f:complex->complex`;
       `w:complex`;
       `r:real`] ANGULAR_FTC), hyp, sufficient2;
qed by MATCH_MP_TAC INTEGRAL_UNIQUE, sufficient;
|miz}));;

(* ========================================================================= *)
(* Frechet derivative commutes with real scalar multiplication               *)
(* ========================================================================= *)

let FRECHET_DERIVATIVE_CX_LMUL = Miz3_inline.prove
 (`!f:complex->complex z c x.
     f differentiable at z
     ==> frechet_derivative f (at z) (Cx c * x) =
         Cx c * frechet_derivative f (at z) x`,
  ("@binding:100/green.ml:1751:4:FRECHET_DERIVATIVE_CX_LMUL:0", {miz|forall f z c x.
    f differentiable at z
    ==> frechet_derivative f (at z) (Cx c * x) =
        Cx c * frechet_derivative f (at z) x
proof
  let f be real^2->real^2;
  let z be real^2;
  let c be real;
  let x be real^2;
  assume f differentiable at z [hyp];
  linear (frechet_derivative f (at z)) [first] by MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE, hyp;
  linear (frechet_derivative f (at z))
  ==> frechet_derivative f (at z) (Cx c * x) =
      Cx c * frechet_derivative f (at z) x [second]
  proof
    assume linear (frechet_derivative f (at z)) [hyp2];
    Cx c * x = c % x [first2] by REWRITE_TAC [COMPLEX_CMUL];
    frechet_derivative f (at z) (c % x) =
    Cx c * frechet_derivative f (at z) x [second2]
    proof
      Cx c * frechet_derivative f (at z) x =
      c % frechet_derivative f (at z) x [first3] by REWRITE_TAC [COMPLEX_CMUL];
      frechet_derivative f (at z) (c % x) = c % frechet_derivative f (at z) x [second3] by ASM_MESON_TAC [LINEAR_CMUL], hyp, hyp2;
    qed by SUBGOAL_THEN
      `Cx c * frechet_derivative (f:complex->complex) (at z) x =
                    c % frechet_derivative f (at z) x`
      SUBST1_TAC, hyp, hyp2, first3, second3;
  qed by SUBGOAL_THEN `Cx c * (x:complex) = c % x` SUBST1_TAC, hyp, hyp2, first2, second2;
qed by SUBGOAL_THEN
  `linear(frechet_derivative (f:complex->complex) (at z))`
  MP_TAC, hyp, first, second;
|miz}));;

(* For r != 0, the angular integral of f'(z)(ii * exp(it)) is zero           *)
let ANGULAR_INTEGRAL_II_ZERO = Miz3_inline.prove
 (`!f:complex->complex w r.
     f continuous_on (:complex) /\
     f differentiable_on (:complex) /\
     ~(r = &0)
     ==> integral (interval[vec 0, lift(&2 * pi)])
           (\t. frechet_derivative f
                  (at (w + Cx r * cexp(ii * Cx(drop t))))
                  (ii * cexp(ii * Cx(drop t)))) = vec 0`,
  ("@binding:100/green.ml:1769:4:ANGULAR_INTEGRAL_II_ZERO:0", {miz|!(f:real^2->real^2) w r. (f continuous_on (:real^2) /\ f differentiable_on (:real^2) /\ ~(r = &0)
==> integral (interval [vec 0,lift (&2 * pi)])
    (\t.
         frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
         (ii * cexp (ii * Cx (drop t)))) =
    vec 0)
proof
  let f be real^2->real^2;
  let w be real^2;
  let r be real;
  assume f continuous_on (:real^2) /\ f differentiable_on (:real^2) /\ ~(r = &0) [hyp];
  integral (interval [vec 0,lift (&2 * pi)])
  (\t.
       frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
       (Cx r * cexp (ii * Cx (drop t)) * ii)) =
  vec 0
  ==> integral (interval [vec 0,lift (&2 * pi)])
      (\t.
           frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
           (ii * cexp (ii * Cx (drop t)))) =
      vec 0 [sufficient2]
  proof
    assume integral (interval [vec 0,lift (&2 * pi)])
    (\t.
         frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
         (Cx r * cexp (ii * Cx (drop t)) * ii)) =
    vec 0 [hyp2];
    forall t.
        frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
        (Cx r * cexp (ii * Cx (drop t)) * ii) =
        Cx r *
        frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
        (ii * cexp (ii * Cx (drop t))) [first]
    proof
      let t be real^1;
      Cx r * cexp (ii * Cx (drop t)) * ii =
      Cx r * ii * cexp (ii * Cx (drop t)) [first2] by SIMPLE_COMPLEX_ARITH_TAC, hyp, hyp2;
      frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
      (Cx r * ii * cexp (ii * Cx (drop t))) =
      Cx r *
      frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
      (ii * cexp (ii * Cx (drop t))) [second]
      proof
        f differentiable at (w + Cx r * cexp (ii * Cx (drop t))) [sufficient3] by ASM_MESON_TAC [DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV], hyp, hyp2;
      qed by MATCH_MP_TAC FRECHET_DERIVATIVE_CX_LMUL, sufficient3;
    qed by SUBGOAL_THEN
      `Cx r * cexp(ii * Cx(drop t)) * ii =
           Cx r * (ii * cexp(ii * Cx(drop(t:real^1))))`
      SUBST1_TAC, hyp, hyp2, first2, second;
    now [second2]
      assume integral (interval [vec 0,lift (&2 * pi)])
      (\t.
           Cx r *
           frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
           (ii * cexp (ii * Cx (drop t)))) =
      vec 0 [hyp3];
      thus integral (interval [vec 0,lift (&2 * pi)])
      (\t.
           frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
           (ii * cexp (ii * Cx (drop t)))) =
      vec 0
      proof
        ((\t.
             frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
             (ii * cexp (ii * Cx (drop t)))) integrable_on
        interval [vec 0,lift (&2 * pi)]) [fact]
        proof
          (((\t.
                frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
                (Cx r * cexp (ii * Cx (drop t)) * ii)) has_integral
           f (w + Cx r * cexp (ii * Cx (drop (lift (&2 * pi))))) -
           f (w + Cx r * cexp (ii * Cx (drop (vec 0)))))
          (interval [vec 0,lift (&2 * pi)])
          ==> (\t.
                   frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
                   (ii * cexp (ii * Cx (drop t)))) integrable_on
              interval [vec 0,lift (&2 * pi)]) [sufficient7]
          proof
            assume ((\t.
                  frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
                  (Cx r * cexp (ii * Cx (drop t)) * ii)) has_integral
             f (w + Cx r * cexp (ii * Cx (drop (lift (&2 * pi))))) -
             f (w + Cx r * cexp (ii * Cx (drop (vec 0)))))
            (interval [vec 0,lift (&2 * pi)]) [hyp6];
            forall t.
                frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
                (Cx r * cexp (ii * Cx (drop t)) * ii) =
                Cx r *
                frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
                (ii * cexp (ii * Cx (drop t))) [first5]
            proof
              let t be real^1;
              Cx r * cexp (ii * Cx (drop t)) * ii =
              Cx r * ii * cexp (ii * Cx (drop t)) [first6] by SIMPLE_COMPLEX_ARITH_TAC, hyp, hyp3, hyp6;
              frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
              (Cx r * ii * cexp (ii * Cx (drop t))) =
              Cx r *
              frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
              (ii * cexp (ii * Cx (drop t))) [second5]
              proof
                f differentiable at (w + Cx r * cexp (ii * Cx (drop t))) [sufficient8] by ASM_MESON_TAC [DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV], hyp, hyp3, hyp6;
              qed by MATCH_MP_TAC FRECHET_DERIVATIVE_CX_LMUL, sufficient8;
            qed by SUBGOAL_THEN
              `Cx r * cexp(ii * Cx(drop t)) * ii =
                                  Cx r * (ii * cexp(ii * Cx(drop(t:real^1))))`
              SUBST1_TAC, hyp, hyp3, hyp6, first6, second5;
            now [second6]
              assume ((\t.
                    Cx r *
                    frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
                    (ii * cexp (ii * Cx (drop t)))) has_integral
               f (w + Cx r * cexp (ii * Cx (drop (lift (&2 * pi))))) -
               f (w + Cx r * cexp (ii * Cx (drop (vec 0)))))
              (interval [vec 0,lift (&2 * pi)]) [hyp7];
              thus ((\t.
                   frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
                   (ii * cexp (ii * Cx (drop t)))) integrable_on
              interval [vec 0,lift (&2 * pi)])
              proof
                ((\t.
                     Cx r *
                     frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
                     (ii * cexp (ii * Cx (drop t)))) integrable_on
                interval [vec 0,lift (&2 * pi)]) [fact2] by MATCH_MP HAS_INTEGRAL_INTEGRABLE, hyp7;
                ((\t.
                     Cx r *
                     frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
                     (ii * cexp (ii * Cx (drop t)))) integrable_on
                interval [vec 0,lift (&2 * pi)]
                ==> (\t.
                         frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
                         (ii * cexp (ii * Cx (drop t)))) integrable_on
                    interval [vec 0,lift (&2 * pi)]) [sufficient9] by (REWRITE_TAC [GSYM COMPLEX_CMUL; INTEGRABLE_CMUL_EQ] THEN ASM_MESON_TAC []), hyp, hyp3;
              qed by MATCH_MP_TAC, sufficient9, fact2;
            end;
          qed by SUBGOAL_THEN
            `!t:real^1.
                  frechet_derivative (f:complex->complex)
                    (at (w + Cx r * cexp(ii * Cx(drop t))))
                    (Cx r * cexp(ii * Cx(drop t)) * ii) =
                  Cx r * frechet_derivative f
                    (at (w + Cx r * cexp(ii * Cx(drop t))))
                    (ii * cexp(ii * Cx(drop t)))`
            (fun th -> RULE_ASSUM_TAC (REWRITE_RULE [th])), hyp, hyp3, hyp6, first5, second6;
          ((f continuous_on (:real^2) /\ f differentiable_on (:real^2)
           ==> ((\t.
                     frechet_derivative f
                     (at (w + Cx r * cexp (ii * Cx (drop t))))
                     (Cx r * cexp (ii * Cx (drop t)) * ii)) has_integral
                f (w + Cx r * cexp (ii * Cx (drop (lift (&2 * pi))))) -
                f (w + Cx r * cexp (ii * Cx (drop (vec 0)))))
               (interval [vec 0,lift (&2 * pi)]))
          ==> (\t.
                   frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
                   (ii * cexp (ii * Cx (drop t)))) integrable_on
              interval [vec 0,lift (&2 * pi)]) [sufficient6] by ASM_REWRITE_TAC [], hyp, hyp3, sufficient7;
        qed by MP_TAC
          (SPECL
             [`f:complex->complex`;
             `w:complex`;
             `r:real`] ANGULAR_FTC), hyp, hyp3, sufficient6;
        Cx r *
        integral (interval [vec 0,lift (&2 * pi)])
        (\t.
             frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
             (ii * cexp (ii * Cx (drop t)))) =
        vec 0 [first3] by ASM_SIMP_TAC [GSYM INTEGRAL_COMPLEX_LMUL], hyp3, fact;
        Cx r *
        integral (interval [vec 0,lift (&2 * pi)])
        (\t.
             frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
             (ii * cexp (ii * Cx (drop t)))) =
        vec 0
        ==> integral (interval [vec 0,lift (&2 * pi)])
            (\t.
                 frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
                 (ii * cexp (ii * Cx (drop t)))) =
            vec 0 [second3]
        proof
          now [first4]
            assume r = &0 [hyp4];
            thus integral (interval [vec 0,lift (&2 * pi)])
            (\t.
                 frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
                 (ii * cexp (ii * Cx (drop t)))) =
            Cx (&0)
            proof
              ~(r = &0)
              ==> integral (interval [vec 0,lift (&2 * pi)])
                  (\t.
                       frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
                       (ii * cexp (ii * Cx (drop t)))) =
                  Cx (&0) [sufficient5] by ASM_REWRITE_TAC [], hyp4;
            qed by MATCH_MP_TAC, sufficient5, hyp;
          end;
          now [second4]
            assume integral (interval [vec 0,lift (&2 * pi)])
            (\t.
                 frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
                 (ii * cexp (ii * Cx (drop t)))) =
            Cx (&0) [hyp5];
            thus integral (interval [vec 0,lift (&2 * pi)])
            (\t.
                 frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
                 (ii * cexp (ii * Cx (drop t)))) =
            Cx (&0) by ASM_REWRITE_TAC [GSYM COMPLEX_VEC_0], hyp, hyp3, fact, hyp5;
          end;
          r = &0 \/
          integral (interval [vec 0,lift (&2 * pi)])
          (\t.
               frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
               (ii * cexp (ii * Cx (drop t)))) =
          Cx (&0)
          ==> integral (interval [vec 0,lift (&2 * pi)])
              (\t.
                   frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
                   (ii * cexp (ii * Cx (drop t)))) =
              Cx (&0) [sufficient4] by DISCH_THEN DISJ_CASES_TAC, hyp, hyp3, fact, first4, second4;
        qed by REWRITE_TAC [COMPLEX_VEC_0; COMPLEX_ENTIRE; CX_INJ], sufficient4;
      qed by SUBGOAL_THEN
        `Cx r * integral (interval[vec 0, lift(&2 * pi)])
              (\t. frechet_derivative (f:complex->complex)
                     (at (w + Cx r * cexp(ii * Cx(drop t))))
                     (ii * cexp(ii * Cx(drop t)))) = vec 0`
        MP_TAC, hyp, hyp3, fact, first3, second3;
    end;
  qed by SUBGOAL_THEN
    `!t:real^1. frechet_derivative (f:complex->complex)
                    (at (w + Cx r * cexp(ii * Cx(drop t))))
                    (Cx r * cexp(ii * Cx(drop t)) * ii) =
                  Cx r * frechet_derivative f
                    (at (w + Cx r * cexp(ii * Cx(drop t))))
                    (ii * cexp(ii * Cx(drop t)))`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE [th])), hyp, hyp2, first, second2;
  (f continuous_on (:real^2) /\ f differentiable_on (:real^2)
   ==> integral (interval [vec 0,lift (&2 * pi)])
       (\t.
            frechet_derivative f
            (at (w + Cx r * cexp (ii * Cx (drop t))))
            (Cx r * cexp (ii * Cx (drop t)) * ii)) =
       vec 0)
  ==> integral (interval [vec 0,lift (&2 * pi)])
      (\t.
           frechet_derivative f (at (w + Cx r * cexp (ii * Cx (drop t))))
           (ii * cexp (ii * Cx (drop t)))) =
      vec 0 [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC
  (SPECL
     [`f:complex->complex`;
     `w:complex`;
     `r:real`] ANGULAR_INTEGRAL_ZERO), hyp, sufficient;
|miz}));;

(* ========================================================================= *)
(* Radial path lemmas for polar coordinates proof                            *)
(* ========================================================================= *)

(* Radial path: r -> w + Cx(drop r) * cexp(ii * Cx t0)  for fixed t0         *)

let HAS_DERIVATIVE_RADIAL_PATH = Miz3_inline.prove
 (`!w:complex t0:real r:real^1.
     ((\r. w + Cx(drop r) * cexp(ii * Cx t0)) has_derivative
      (\h. Cx(drop h) * cexp(ii * Cx t0))) (at r)`,
  ("@binding:100/green.ml:1847:4:HAS_DERIVATIVE_RADIAL_PATH:0", {miz|forall w t0 r.
    ((\r. w + Cx (drop r) * cexp (ii * Cx t0)) has_derivative
     (\h. Cx (drop h) * cexp (ii * Cx t0)))
    (at r)
proof
  let w be real^2;
  let t0 be real;
  let r be real^1;
  ((\r. w) has_derivative (\h. vec 0)) (at r) /\
  ((\r. Cx (drop r) * cexp (ii * Cx t0)) has_derivative
   (\h. Cx (drop h) * cexp (ii * Cx t0)))
  (at r) [first]
  proof
    thus ((\r. w) has_derivative (\h. vec 0)) (at r) by REWRITE_TAC [HAS_DERIVATIVE_CONST];
    thus ((\r. Cx (drop r) * cexp (ii * Cx t0)) has_derivative
     (\h. Cx (drop h) * cexp (ii * Cx t0)))
    (at r)
    proof
      (\r. Cx (drop r) * cexp (ii * Cx t0)) =
      (\z. cexp (ii * Cx t0) * z) o (\r. Cx (drop r)) [first2] by REWRITE_TAC [o_DEF; COMPLEX_MUL_SYM];
      ((\z. cexp (ii * Cx t0) * z) o (\r. Cx (drop r)) has_derivative
       (\z. cexp (ii * Cx t0) * z) o (\r. Cx (drop r)))
      (at r) [second]
      proof
        (\h. Cx (drop h) * cexp (ii * Cx t0)) =
        (\z. cexp (ii * Cx t0) * z) o (\h. Cx (drop h)) [first3] by REWRITE_TAC [o_DEF; COMPLEX_MUL_SYM];
        ((\z. cexp (ii * Cx t0) * z) o (\r. Cx (drop r)) has_derivative
         (\z. cexp (ii * Cx t0) * z) o (\r. Cx (drop r)))
        (at r) [second2]
        proof
          ((\r. Cx (drop r)) has_derivative (\r. Cx (drop r))) (at r) /\
          ((\z. cexp (ii * Cx t0) * z) has_derivative
           (\z. cexp (ii * Cx t0) * z))
          (at ((\r. Cx (drop r)) r)) [sufficient]
          proof
            thus ((\r. Cx (drop r)) has_derivative (\r. Cx (drop r))) (at r) by MESON_TAC [HAS_DERIVATIVE_CX_DROP];
            thus ((\z. cexp (ii * Cx t0) * z) has_derivative
             (\z. cexp (ii * Cx t0) * z))
            (at ((\r. Cx (drop r)) r))
            proof
              linear (\z. cexp (ii * Cx t0) * z) [sufficient2] by MATCH_ACCEPT_TAC LINEAR_COMPLEX_MUL;
            qed by MATCH_MP_TAC HAS_DERIVATIVE_LINEAR, sufficient2;
          end;
        qed by MATCH_MP_TAC DIFF_CHAIN_AT, sufficient;
      qed by SUBGOAL_THEN
        `(\h:real^1. Cx(drop h) * cexp(ii * Cx t0)) =
               ((\z:complex. cexp(ii * Cx t0) * z) o (\h:real^1. Cx(drop h)))`
        SUBST1_TAC, first3, second2;
    qed by SUBGOAL_THEN
      `(\r:real^1. Cx(drop r) * cexp(ii * Cx t0)) =
             ((\z:complex. cexp(ii * Cx t0) * z) o (\r:real^1. Cx(drop r)))`
      SUBST1_TAC, first2, second;
  end;
  ((\r. w) has_derivative (\h. vec 0)) (at r) /\
  ((\r. Cx (drop r) * cexp (ii * Cx t0)) has_derivative
   (\h. Cx (drop h) * cexp (ii * Cx t0)))
  (at r)
  ==> ((\r. w + Cx (drop r) * cexp (ii * Cx t0)) has_derivative
       (\h. Cx (drop h) * cexp (ii * Cx t0)))
      (at r) [second3] by DISCH_THEN
    ((o) ((o) ACCEPT_TAC (REWRITE_RULE [VECTOR_ADD_LID]))
       (MATCH_MP HAS_DERIVATIVE_ADD));
qed by SUBGOAL_THEN
  `((\r:real^1. w) has_derivative (\h:real^1. vec 0:complex)) (at r) /\
     ((\r:real^1. Cx(drop r) * cexp(ii * Cx t0)) has_derivative
      (\h:real^1. Cx(drop h) * cexp(ii * Cx t0))) (at r)`
  MP_TAC, first, second3;
|miz}));;


let HAS_VECTOR_DERIVATIVE_F_RADIAL = Miz3_inline.prove
 (`!f:complex->complex w t0 r.
     f differentiable at (w + Cx(drop r) * cexp(ii * Cx t0))
     ==> ((\r. f(w + Cx(drop r) * cexp(ii * Cx t0)))
          has_vector_derivative
          (frechet_derivative f (at (w + Cx(drop r) * cexp(ii * Cx t0)))
            (cexp(ii * Cx t0))))
         (at r)`,
  ("@binding:100/green.ml:1877:4:HAS_VECTOR_DERIVATIVE_F_RADIAL:0", {miz|!(f:real^2->real^2) w t0 r. (f differentiable at (w + Cx (drop r) * cexp (ii * Cx t0))
==> ((\r. f (w + Cx (drop r) * cexp (ii * Cx t0))) has_vector_derivative
     frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0)))
     (cexp (ii * Cx t0)))
    (at r))
proof
  let f be real^2->real^2;
  let w be real^2;
  let t0 be real;
  let r be real^1;
  assume f differentiable at (w + Cx (drop r) * cexp (ii * Cx t0)) [hyp];
  ((\r. f (w + Cx (drop r) * cexp (ii * Cx t0))) has_derivative
   (\h.
        frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0)))
        (Cx (drop h) * cexp (ii * Cx t0))))
  (at r) [fact]
  proof
    (\r. f (w + Cx (drop r) * cexp (ii * Cx t0))) =
    f o (\r. w + Cx (drop r) * cexp (ii * Cx t0)) [first2] by REWRITE_TAC [o_DEF];
    (f o (\r. w + Cx (drop r) * cexp (ii * Cx t0)) has_derivative
     (\h.
          frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0)))
          (Cx (drop h) * cexp (ii * Cx t0))))
    (at r) [second]
    proof
      (\h.
           frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0)))
           (Cx (drop h) * cexp (ii * Cx t0))) =
      frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0))) o
      (\h. Cx (drop h) * cexp (ii * Cx t0)) [first3] by REWRITE_TAC [o_DEF];
      (f o (\r. w + Cx (drop r) * cexp (ii * Cx t0)) has_derivative
       frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0))) o
       (\h. Cx (drop h) * cexp (ii * Cx t0)))
      (at r) [second2]
      proof
        ((\r. w + Cx (drop r) * cexp (ii * Cx t0)) has_derivative
         (\h. Cx (drop h) * cexp (ii * Cx t0)))
        (at r) /\
        (f has_derivative
         frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0))))
        (at ((\r. w + Cx (drop r) * cexp (ii * Cx t0)) r)) [sufficient5]
        proof
          thus ((\r. w + Cx (drop r) * cexp (ii * Cx t0)) has_derivative
           (\h. Cx (drop h) * cexp (ii * Cx t0)))
          (at r) by REWRITE_TAC [HAS_DERIVATIVE_RADIAL_PATH];
          thus (f has_derivative
           frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0))))
          (at ((\r. w + Cx (drop r) * cexp (ii * Cx t0)) r))
          proof
            (f has_derivative
             frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0))))
            (at (w + Cx (drop r) * cexp (ii * Cx t0)))
            ==> (f has_derivative
                 frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0))))
                (at ((\r. w + Cx (drop r) * cexp (ii * Cx t0)) r)) [sufficient6] by REWRITE_TAC [];
          qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [FRECHET_DERIVATIVE_WORKS])), hyp, sufficient6;
        end;
      qed by MATCH_MP_TAC DIFF_CHAIN_AT, sufficient5;
    qed by SUBGOAL_THEN
      `(\h:real^1. frechet_derivative (f:complex->complex)
                        (at (w + Cx(drop(r:real^1)) * cexp(ii * Cx t0)))
                        (Cx(drop h) * cexp(ii * Cx t0))) =
           (frechet_derivative f (at (w + Cx(drop r) * cexp(ii * Cx t0))) o
            (\h:real^1. Cx(drop h) * cexp(ii * Cx t0)))`
      SUBST1_TAC, hyp, first3, second2;
  qed by SUBGOAL_THEN
    `(\r:real^1. (f:complex->complex)(w + Cx(drop r) * cexp(ii * Cx t0))) =
         (f o (\r:real^1. w + Cx(drop r) * cexp(ii * Cx t0)))`
    SUBST1_TAC, hyp, first2, second;
  (\h.
       drop h %
       frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0)))
       (cexp (ii * Cx t0))) =
  (\h.
       frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0)))
       (Cx (drop h) * cexp (ii * Cx t0))) [first]
  proof
    now [sufficient3]
      let h be real^1;
      thus drop h %
      frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0)))
      (cexp (ii * Cx t0)) =
      frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0)))
      (Cx (drop h) * cexp (ii * Cx t0))
      proof
        linear
        (frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0)))) [sufficient4] by MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE, hyp;
      qed by SUBGOAL_THEN
        `linear (frechet_derivative (f:complex->complex)
                      (at (w + Cx(drop(r:real^1)) * cexp(ii * Cx t0))))`
        (fun th ->
           then_ (REWRITE_TAC [GSYM (MATCH_MP LINEAR_CMUL th)])
             (REWRITE_TAC [COMPLEX_CMUL])), hyp, fact, sufficient4;
    end;
    forall x.
        drop x %
        frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0)))
        (cexp (ii * Cx t0)) =
        frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0)))
        (Cx (drop x) * cexp (ii * Cx t0)) [sufficient2] by X_GEN_TAC `h:real^1`, hyp, fact, sufficient3;
  qed by REWRITE_TAC [FUN_EQ_THM], sufficient2;
  ((\r. f (w + Cx (drop r) * cexp (ii * Cx t0))) has_derivative
   (\x.
        drop x %
        frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0)))
        (cexp (ii * Cx t0))))
  (at r) [sufficient] by SUBGOAL_THEN
    `(\h:real^1. drop h % frechet_derivative (f:complex->complex)
                      (at (w + Cx(drop(r:real^1)) * cexp(ii * Cx t0)))
                      (cexp(ii * Cx t0))) =
         (\h:real^1. frechet_derivative f
                      (at (w + Cx(drop r) * cexp(ii * Cx t0)))
                      (Cx(drop h) * cexp(ii * Cx t0)))`
    SUBST1_TAC, hyp, fact, first, fact;
qed by REWRITE_TAC [has_vector_derivative], sufficient;
|miz}));;

(* The radial path is continuous                                             *)
let CONTINUOUS_ON_RADIAL_PATH = Miz3_inline.prove
 (`!w:complex t0. (\r:real^1. w + Cx(drop r) * cexp(ii * Cx t0))
                  continuous_on (:real^1)`,
  ("@binding:100/green.ml:1929:4:CONTINUOUS_ON_RADIAL_PATH:0", {miz|!w t0. ((\r. w + Cx (drop r) * cexp (ii * Cx t0)) continuous_on (:real^1))
proof
  let w be real^2;
  let t0 be real;
  (\r. Cx (drop r)) continuous_on (:real^1) /\
  (\z. z * cexp (ii * Cx t0)) continuous_on
  IMAGE (\r. Cx (drop r)) (:real^1) [sufficient4]
  proof
    thus (\r. Cx (drop r)) continuous_on (:real^1)
    proof
      (\r. r) continuous_on (:real^1) [sufficient8] by REWRITE_TAC [CONTINUOUS_ON_ID];
    qed by MATCH_MP_TAC CONTINUOUS_ON_CX_DROP, sufficient8;
    thus (\z. z * cexp (ii * Cx t0)) continuous_on
    IMAGE (\r. Cx (drop r)) (:real^1)
    proof
      exists s.
          (\z. z * cexp (ii * Cx t0)) continuous_on s /\
          IMAGE (\r. Cx (drop r)) (:real^1) SUBSET s [sufficient5]
      proof
        take (:real^2);
        (\z. z * cexp (ii * Cx t0)) = (\z. cexp (ii * Cx t0) * z) [sufficient7] by REWRITE_TAC [FUN_EQ_THM; COMPLEX_MUL_SYM];
        (\z. z * cexp (ii * Cx t0)) continuous_on (:real^2) [sufficient6] by SUBGOAL_THEN
          `(\z:complex. z * cexp(ii * Cx t0)) =
                          (\z. cexp(ii * Cx t0) * z)`
          (fun th -> REWRITE_TAC [th; CONTINUOUS_ON_COMPLEX_LMUL_FN]), sufficient7;
      qed by REWRITE_TAC [SUBSET_UNIV], sufficient6;
    qed by MATCH_MP_TAC CONTINUOUS_ON_SUBSET, sufficient5;
  end;
  (\z. z * cexp (ii * Cx t0)) o (\r. Cx (drop r)) continuous_on (:real^1) [sufficient3] by MATCH_MP_TAC CONTINUOUS_ON_COMPOSE, sufficient4;
  (\r. Cx (drop r) * cexp (ii * Cx t0)) continuous_on (:real^1) [sufficient2] by SUBGOAL_THEN
    `((\z:complex. z * cexp(ii * Cx t0)) o (\r:real^1. Cx(drop r)))
       continuous_on (:real^1)`
    (fun th -> ACCEPT_TAC (REWRITE_RULE [o_DEF] th)), sufficient3;
  (\r. w) continuous_on (:real^1) /\
  (\r. Cx (drop r) * cexp (ii * Cx t0)) continuous_on (:real^1) [sufficient] by REWRITE_TAC [CONTINUOUS_ON_CONST], sufficient2;
qed by MATCH_MP_TAC CONTINUOUS_ON_ADD, sufficient;
|miz}));;

(* Continuity of f composed with radial path                                 *)
let CONTINUOUS_ON_F_RADIAL = Miz3_inline.prove
 (`!f:complex->complex w t0.
     f continuous_on (:complex)
     ==> (\r. f(w + Cx(drop r) * cexp(ii * Cx t0))) continuous_on
         {r:real^1 | &0 <= drop r}`,
  ("@binding:100/green.ml:1949:4:CONTINUOUS_ON_F_RADIAL:0", {miz|!(f:real^2->real^2) w t0. (f continuous_on (:real^2)
==> (\r. f (w + Cx (drop r) * cexp (ii * Cx t0))) continuous_on
    {r | &0 <= drop r})
proof
  let f be real^2->real^2;
  let w be real^2;
  let t0 be real;
  assume f continuous_on (:real^2) [hyp];
  (\r. w + Cx (drop r) * cexp (ii * Cx t0)) continuous_on
  {r | &0 <= drop r} /\
  f continuous_on
  IMAGE (\r. w + Cx (drop r) * cexp (ii * Cx t0)) {r | &0 <= drop r} [sufficient2]
  proof
    thus (\r. w + Cx (drop r) * cexp (ii * Cx t0)) continuous_on
    {r | &0 <= drop r}
    proof
      exists s.
          (\r. w + Cx (drop r) * cexp (ii * Cx t0)) continuous_on s /\
          {r | &0 <= drop r} SUBSET s [sufficient4]
      proof
        take (:real^1);
      qed by REWRITE_TAC [SUBSET_UNIV; CONTINUOUS_ON_RADIAL_PATH];
    qed by MATCH_MP_TAC CONTINUOUS_ON_SUBSET, sufficient4;
    thus f continuous_on
    IMAGE (\r. w + Cx (drop r) * cexp (ii * Cx t0)) {r | &0 <= drop r}
    proof
      exists s.
          f continuous_on s /\
          IMAGE (\r. w + Cx (drop r) * cexp (ii * Cx t0)) {r | &0 <= drop r} SUBSET
          s [sufficient3]
      proof
        take (:real^2);
      qed by ASM_REWRITE_TAC [SUBSET_UNIV], hyp;
    qed by MATCH_MP_TAC CONTINUOUS_ON_SUBSET, sufficient3;
  end;
  f o (\r. w + Cx (drop r) * cexp (ii * Cx t0)) continuous_on
  {r | &0 <= drop r} [sufficient] by MATCH_MP_TAC CONTINUOUS_ON_COMPOSE, sufficient2;
qed by SUBGOAL_THEN
  `((f:complex->complex) o
     (\r:real^1. w + Cx(drop r) * cexp(ii * Cx t0))) continuous_on
     {r:real^1 | &0 <= drop r}`
  (fun th -> ACCEPT_TAC (REWRITE_RULE [o_DEF] th)), hyp, sufficient;
|miz}));;

(* Radial FTC for f on [0, R]                                                *)
let RADIAL_FTC = Miz3_inline.prove
 (`!f:complex->complex w t0 R.
     f continuous_on (:complex) /\
     f differentiable_on (:complex) /\
     &0 < R
     ==> ((\r. frechet_derivative f
                (at (w + Cx(drop r) * cexp(ii * Cx t0)))
                (cexp(ii * Cx t0)))
          has_integral
          (f(w + Cx R * cexp(ii * Cx t0)) - f(w)))
         (interval[vec 0, lift R])`,
  ("@binding:100/green.ml:1968:4:RADIAL_FTC:0", {miz|!f w t0 R. (f continuous_on (:real^2) /\ f differentiable_on (:real^2) /\ &0 < R
==> ((\r.
          frechet_derivative f
          (at (w + Cx (drop r) * cexp (ii * Cx t0)))
          (cexp (ii * Cx t0))) has_integral
     f (w + Cx R * cexp (ii * Cx t0)) - f w)
    (interval [vec 0,lift R]))
proof
  let f be real^2->real^2;
  let w be real^2;
  let t0 R be real;
  assume f continuous_on (:real^2) /\ f differentiable_on (:real^2) /\ &0 < R [hyp];
  ((\r.
        frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0)))
        (cexp (ii * Cx t0))) has_integral
   f (w + Cx (drop (lift R)) * cexp (ii * Cx t0)) -
   f (w + Cx (drop (vec 0)) * cexp (ii * Cx t0)))
  (interval [vec 0,lift R]) [first]
  proof
    ((((/\) :bool->bool->bool)
      (((real_le :real->real->bool)
        ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
       (R :real)))
     ((((/\) :bool->bool->bool)
       ((((continuous_on) :(real^1->real^2)->(real^1->bool)->bool)
         (\(_4319136 :real^1).
          ((f :real^2->real^2)
           (((vector_add :real^2->real^2->real^2) (w :real^2))
            (((complex_mul :real^2->real^2->real^2)
              ((Cx :real->real^2)
               ((drop :real^1->real) (_4319136 :real^1))))
             ((cexp :real^2->real^2)
              (((complex_mul :real^2->real^2->real^2) (ii :real^2))
               ((Cx :real->real^2) (t0 :real)))))))))
        ((closed_interval :(real^1#real^1)list->real^1->bool)
         (((CONS :real^1#real^1->(real^1#real^1)list->(real^1#real^1)list)
           ((((,) :real^1->real^1->real^1#real^1)
             ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
            ((lift :real->real^1) (R :real)))) (NIL :(real^1#real^1)list)))))
      (((!) :(real^1->bool)->bool)
       (\(x :real^1).
        ((((==>) :bool->bool->bool)
          ((((IN) :real^1->(real^1->bool)->bool) (x :real^1))
           ((open_interval :real^1#real^1->real^1->bool)
            ((((,) :real^1->real^1->real^1#real^1)
              ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
             ((lift :real->real^1) (R :real))))))
         (((((has_vector_derivative) :(real^1->real^2)->real^2->(real^1)net->bool)
            (\(_4319136 :real^1).
             ((f :real^2->real^2)
              (((vector_add :real^2->real^2->real^2) (w :real^2))
               (((complex_mul :real^2->real^2->real^2)
                 ((Cx :real->real^2)
                  ((drop :real^1->real) (_4319136 :real^1))))
                ((cexp :real^2->real^2)
                 (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                  ((Cx :real->real^2) (t0 :real)))))))))
           ((((frechet_derivative :(real^2->real^2)->(real^2)net->real^2->real^2)
              (f :real^2->real^2))
             ((at :real^2->(real^2)net)
              (((vector_add :real^2->real^2->real^2) (w :real^2))
               (((complex_mul :real^2->real^2->real^2)
                 ((Cx :real->real^2) ((drop :real^1->real) (x :real^1))))
                ((cexp :real^2->real^2)
                 (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                  ((Cx :real->real^2) (t0 :real))))))))
            ((cexp :real^2->real^2)
             (((complex_mul :real^2->real^2->real^2) (ii :real^2))
              ((Cx :real->real^2) (t0 :real))))))
          ((at :real^1->(real^1)net) (x :real^1)))))))) [sufficient2]
    proof
      thus &0 <= R by ASM_REAL_ARITH_TAC, hyp;
      thus ((((/\) :bool->bool->bool)
        ((((continuous_on) :(real^1->real^2)->(real^1->bool)->bool)
          (\(_4319136 :real^1).
           ((f :real^2->real^2)
            (((vector_add :real^2->real^2->real^2) (w :real^2))
             (((complex_mul :real^2->real^2->real^2)
               ((Cx :real->real^2) ((drop :real^1->real) (_4319136 :real^1))))
              ((cexp :real^2->real^2)
               (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                ((Cx :real->real^2) (t0 :real)))))))))
         ((closed_interval :(real^1#real^1)list->real^1->bool)
          (((CONS :real^1#real^1->(real^1#real^1)list->(real^1#real^1)list)
            ((((,) :real^1->real^1->real^1#real^1)
              ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
             ((lift :real->real^1) (R :real)))) (NIL :(real^1#real^1)list)))))
       (((!) :(real^1->bool)->bool)
        (\(x :real^1).
         ((((==>) :bool->bool->bool)
           ((((IN) :real^1->(real^1->bool)->bool) (x :real^1))
            ((open_interval :real^1#real^1->real^1->bool)
             ((((,) :real^1->real^1->real^1#real^1)
               ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
              ((lift :real->real^1) (R :real))))))
          (((((has_vector_derivative) :(real^1->real^2)->real^2->(real^1)net->bool)
             (\(_4319136 :real^1).
              ((f :real^2->real^2)
               (((vector_add :real^2->real^2->real^2) (w :real^2))
                (((complex_mul :real^2->real^2->real^2)
                  ((Cx :real->real^2)
                   ((drop :real^1->real) (_4319136 :real^1))))
                 ((cexp :real^2->real^2)
                  (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                   ((Cx :real->real^2) (t0 :real)))))))))
            ((((frechet_derivative :(real^2->real^2)->(real^2)net->real^2->real^2)
               (f :real^2->real^2))
              ((at :real^2->(real^2)net)
               (((vector_add :real^2->real^2->real^2) (w :real^2))
                (((complex_mul :real^2->real^2->real^2)
                  ((Cx :real->real^2) ((drop :real^1->real) (x :real^1))))
                 ((cexp :real^2->real^2)
                  (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                   ((Cx :real->real^2) (t0 :real))))))))
             ((cexp :real^2->real^2)
              (((complex_mul :real^2->real^2->real^2) (ii :real^2))
               ((Cx :real->real^2) (t0 :real))))))
           ((at :real^1->(real^1)net) (x :real^1)))))))
      proof
        thus ((((continuous_on) :(real^1->real^2)->(real^1->bool)->bool)
          (\(_4319136 :real^1).
           ((f :real^2->real^2)
            (((vector_add :real^2->real^2->real^2) (w :real^2))
             (((complex_mul :real^2->real^2->real^2)
               ((Cx :real->real^2) ((drop :real^1->real) (_4319136 :real^1))))
              ((cexp :real^2->real^2)
               (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                ((Cx :real->real^2) (t0 :real)))))))))
         ((closed_interval :(real^1#real^1)list->real^1->bool)
          (((CONS :real^1#real^1->(real^1#real^1)list->(real^1#real^1)list)
            ((((,) :real^1->real^1->real^1#real^1)
              ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
             ((lift :real->real^1) (R :real)))) (NIL :(real^1#real^1)list))))
        proof
          (((?) :((real^1->bool)->bool)->bool)
           (\(s :real^1->bool).
            ((((/\) :bool->bool->bool)
              ((((continuous_on) :(real^1->real^2)->(real^1->bool)->bool)
                (\(_4319136 :real^1).
                 ((f :real^2->real^2)
                  (((vector_add :real^2->real^2->real^2) (w :real^2))
                   (((complex_mul :real^2->real^2->real^2)
                     ((Cx :real->real^2)
                      ((drop :real^1->real) (_4319136 :real^1))))
                    ((cexp :real^2->real^2)
                     (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                      ((Cx :real->real^2) (t0 :real))))))))) (s :real^1->bool)))
             ((((SUBSET) :(real^1->bool)->(real^1->bool)->bool)
               ((closed_interval :(real^1#real^1)list->real^1->bool)
                (((CONS :real^1#real^1->(real^1#real^1)list->(real^1#real^1)list)
                  ((((,) :real^1->real^1->real^1#real^1)
                    ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
                   ((lift :real->real^1) (R :real)))) (NIL :(real^1#real^1)list))))
              (s :real^1->bool))))) [sufficient6]
          proof
            take {r | &0 <= drop r};
            thus ((((continuous_on) :(real^1->real^2)->(real^1->bool)->bool)
              (\(_4319136 :real^1).
               ((f :real^2->real^2)
                (((vector_add :real^2->real^2->real^2) (w :real^2))
                 (((complex_mul :real^2->real^2->real^2)
                   ((Cx :real->real^2) ((drop :real^1->real) (_4319136 :real^1))))
                  ((cexp :real^2->real^2)
                   (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                    ((Cx :real->real^2) (t0 :real)))))))))
             ((GSPEC :(real^1->bool)->real^1->bool)
              (\(v :real^1).
               (((?) :(real^1->bool)->bool)
                (\(r :real^1).
                 ((((SETSPEC :real^1->bool->real^1->bool) (v :real^1))
                   (((real_le :real->real->bool)
                     ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
                    ((drop :real^1->real) (r :real^1)))) (r :real^1))))))) by MATCH_MP_TAC CONTINUOUS_ON_F_RADIAL, hyp;
            thus interval [vec 0,lift R] SUBSET {r | &0 <= drop r} by (REWRITE_TAC [SUBSET; IN_INTERVAL_1; IN_ELIM_THM; DROP_VEC; LIFT_DROP] THEN REAL_ARITH_TAC), hyp;
          end;
        qed by MATCH_MP_TAC CONTINUOUS_ON_SUBSET, sufficient6;
        thus (((!) :(real^1->bool)->bool)
         (\(x :real^1).
          ((((==>) :bool->bool->bool)
            ((((IN) :real^1->(real^1->bool)->bool) (x :real^1))
             ((open_interval :real^1#real^1->real^1->bool)
              ((((,) :real^1->real^1->real^1#real^1)
                ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
               ((lift :real->real^1) (R :real))))))
           (((((has_vector_derivative) :(real^1->real^2)->real^2->(real^1)net->bool)
              (\(_4319136 :real^1).
               ((f :real^2->real^2)
                (((vector_add :real^2->real^2->real^2) (w :real^2))
                 (((complex_mul :real^2->real^2->real^2)
                   ((Cx :real->real^2)
                    ((drop :real^1->real) (_4319136 :real^1))))
                  ((cexp :real^2->real^2)
                   (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                    ((Cx :real->real^2) (t0 :real)))))))))
             ((((frechet_derivative :(real^2->real^2)->(real^2)net->real^2->real^2)
                (f :real^2->real^2))
               ((at :real^2->(real^2)net)
                (((vector_add :real^2->real^2->real^2) (w :real^2))
                 (((complex_mul :real^2->real^2->real^2)
                   ((Cx :real->real^2) ((drop :real^1->real) (x :real^1))))
                  ((cexp :real^2->real^2)
                   (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                    ((Cx :real->real^2) (t0 :real))))))))
              ((cexp :real^2->real^2)
               (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                ((Cx :real->real^2) (t0 :real))))))
            ((at :real^1->(real^1)net) (x :real^1))))))
        proof
          now [sufficient3]
            let r be real^1;
            thus ((((==>) :bool->bool->bool)
              ((((IN) :real^1->(real^1->bool)->bool) (r :real^1))
               ((open_interval :real^1#real^1->real^1->bool)
                ((((,) :real^1->real^1->real^1#real^1)
                  ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
                 ((lift :real->real^1) (R :real))))))
             (((((has_vector_derivative) :(real^1->real^2)->real^2->(real^1)net->bool)
                (\(_4319136 :real^1).
                 ((f :real^2->real^2)
                  (((vector_add :real^2->real^2->real^2) (w :real^2))
                   (((complex_mul :real^2->real^2->real^2)
                     ((Cx :real->real^2) ((drop :real^1->real) (_4319136 :real^1))))
                    ((cexp :real^2->real^2)
                     (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                      ((Cx :real->real^2) (t0 :real)))))))))
               ((((frechet_derivative :(real^2->real^2)->(real^2)net->real^2->real^2)
                  (f :real^2->real^2))
                 ((at :real^2->(real^2)net)
                  (((vector_add :real^2->real^2->real^2) (w :real^2))
                   (((complex_mul :real^2->real^2->real^2)
                     ((Cx :real->real^2) ((drop :real^1->real) (r :real^1))))
                    ((cexp :real^2->real^2)
                     (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                      ((Cx :real->real^2) (t0 :real))))))))
                ((cexp :real^2->real^2)
                 (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                  ((Cx :real->real^2) (t0 :real))))))
              ((at :real^1->(real^1)net) (r :real^1))))
            proof
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((real_lt :real->real->bool)
                    ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
                   ((drop :real^1->real) (r :real^1))))
                 (((real_lt :real->real->bool) ((drop :real^1->real) (r :real^1)))
                  (R :real))))
               (((((has_vector_derivative) :(real^1->real^2)->real^2->(real^1)net->bool)
                  (\(_4319136 :real^1).
                   ((f :real^2->real^2)
                    (((vector_add :real^2->real^2->real^2) (w :real^2))
                     (((complex_mul :real^2->real^2->real^2)
                       ((Cx :real->real^2) ((drop :real^1->real) (_4319136 :real^1))))
                      ((cexp :real^2->real^2)
                       (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                        ((Cx :real->real^2) (t0 :real)))))))))
                 ((((frechet_derivative :(real^2->real^2)->(real^2)net->real^2->real^2)
                    (f :real^2->real^2))
                   ((at :real^2->(real^2)net)
                    (((vector_add :real^2->real^2->real^2) (w :real^2))
                     (((complex_mul :real^2->real^2->real^2)
                       ((Cx :real->real^2) ((drop :real^1->real) (r :real^1))))
                      ((cexp :real^2->real^2)
                       (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                        ((Cx :real->real^2) (t0 :real))))))))
                  ((cexp :real^2->real^2)
                   (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                    ((Cx :real->real^2) (t0 :real))))))
                ((at :real^1->(real^1)net) (r :real^1)))) [sufficient4]
              proof
                assume &0 < drop r /\ drop r < R [hyp2];
                f differentiable at (w + Cx (drop r) * cexp (ii * Cx t0)) [sufficient5] by ASM_MESON_TAC [DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV], hyp, hyp2;
              qed by MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_F_RADIAL, sufficient5;
            qed by REWRITE_TAC [IN_INTERVAL_1; DROP_VEC; LIFT_DROP], sufficient4;
          end;
        qed by X_GEN_TAC `r:real^1`, hyp, sufficient3;
      end;
    end;
    ((((/\) :bool->bool->bool)
      (((real_le :real->real->bool)
        ((drop :real^1->real)
         ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num)))))
       ((drop :real^1->real) ((lift :real->real^1) (R :real)))))
     ((((/\) :bool->bool->bool)
       ((((continuous_on) :(real^1->real^2)->(real^1->bool)->bool)
         (\(_4319136 :real^1).
          ((f :real^2->real^2)
           (((vector_add :real^2->real^2->real^2) (w :real^2))
            (((complex_mul :real^2->real^2->real^2)
              ((Cx :real->real^2)
               ((drop :real^1->real) (_4319136 :real^1))))
             ((cexp :real^2->real^2)
              (((complex_mul :real^2->real^2->real^2) (ii :real^2))
               ((Cx :real->real^2) (t0 :real)))))))))
        ((closed_interval :(real^1#real^1)list->real^1->bool)
         (((CONS :real^1#real^1->(real^1#real^1)list->(real^1#real^1)list)
           ((((,) :real^1->real^1->real^1#real^1)
             ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
            ((lift :real->real^1) (R :real)))) (NIL :(real^1#real^1)list)))))
      (((!) :(real^1->bool)->bool)
       (\(x :real^1).
        ((((==>) :bool->bool->bool)
          ((((IN) :real^1->(real^1->bool)->bool) (x :real^1))
           ((open_interval :real^1#real^1->real^1->bool)
            ((((,) :real^1->real^1->real^1#real^1)
              ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
             ((lift :real->real^1) (R :real))))))
         (((((has_vector_derivative) :(real^1->real^2)->real^2->(real^1)net->bool)
            (\(_4319136 :real^1).
             ((f :real^2->real^2)
              (((vector_add :real^2->real^2->real^2) (w :real^2))
               (((complex_mul :real^2->real^2->real^2)
                 ((Cx :real->real^2)
                  ((drop :real^1->real) (_4319136 :real^1))))
                ((cexp :real^2->real^2)
                 (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                  ((Cx :real->real^2) (t0 :real)))))))))
           ((\(r :real^1).
             ((((frechet_derivative :(real^2->real^2)->(real^2)net->real^2->real^2)
                (f :real^2->real^2))
               ((at :real^2->(real^2)net)
                (((vector_add :real^2->real^2->real^2) (w :real^2))
                 (((complex_mul :real^2->real^2->real^2)
                   ((Cx :real->real^2) ((drop :real^1->real) (r :real^1))))
                  ((cexp :real^2->real^2)
                   (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                    ((Cx :real->real^2) (t0 :real))))))))
              ((cexp :real^2->real^2)
               (((complex_mul :real^2->real^2->real^2) (ii :real^2))
                ((Cx :real->real^2) (t0 :real)))))) (x :real^1)))
          ((at :real^1->(real^1)net) (x :real^1)))))))) [sufficient] by REWRITE_TAC [DROP_VEC; LIFT_DROP], sufficient2;
  qed by MATCH_MP_TAC FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR, sufficient;
  ((\r.
        frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0)))
        (cexp (ii * Cx t0))) has_integral
   f (w + Cx (drop (lift R)) * cexp (ii * Cx t0)) -
   f (w + Cx (drop (vec 0)) * cexp (ii * Cx t0)))
  (interval [vec 0,lift R])
  ==> ((\r.
            frechet_derivative f
            (at (w + Cx (drop r) * cexp (ii * Cx t0)))
            (cexp (ii * Cx t0))) has_integral
       f (w + Cx R * cexp (ii * Cx t0)) - f w)
      (interval [vec 0,lift R]) [second] by REWRITE_TAC [DROP_VEC; LIFT_DROP; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID];
qed by SUBGOAL_THEN
  `((\r:real^1. frechet_derivative (f:complex->complex)
                   (at (w + Cx(drop r) * cexp(ii * Cx t0)))
                   (cexp(ii * Cx t0)))
      has_integral
      (f(w + Cx(drop(lift R)) * cexp(ii * Cx t0)) -
       f(w + Cx(drop(vec 0:real^1)) * cexp(ii * Cx t0))))
     (interval[vec 0, lift R])`
  MP_TAC, hyp, first, second;
|miz}));;


(* For r > 0, the inner polar integral simplifies:                           *)
(* drop r % (dbar f z / (Cx(drop r) * cexp)) =                               *)
(*   inv(Cx 2) * integral [0,2pi] f'(z)(cexp)                                *)
(* Uses: POLAR_CEXP_SIMPLIFY + WIRTINGER_DBAR_FRECHET_POLAR +                *)
(*       ANGULAR_INTEGRAL_II_ZERO                                            *)

let INNER_INTEGRAL_SIMPLIFY = Miz3_inline.prove
 (`!f:complex->complex w r.
     f continuous_on (:complex) /\
     f differentiable_on (:complex) /\
     (!h. (\z. frechet_derivative f (at z) h) continuous_on (:complex)) /\
     &0 < drop r
     ==> integral (interval[vec 0, lift(&2 * pi)])
           (\t. drop r %
                (wirtinger_dbar f (w + Cx(drop r) * cexp(ii * Cx(drop t))) /
                 (Cx(drop r) * cexp(ii * Cx(drop t))))) =
         inv(Cx(&2)) *
         integral (interval[vec 0, lift(&2 * pi)])
           (\t. frechet_derivative f
                  (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                  (cexp(ii * Cx(drop t))))`,
  ("@binding:100/green.ml:2013:4:INNER_INTEGRAL_SIMPLIFY:0", {miz|!f w r. (f continuous_on (:real^2) /\
f differentiable_on (:real^2) /\
(forall h. (\z. frechet_derivative f (at z) h) continuous_on (:real^2)) /\
&0 < drop r
==> integral (interval [vec 0,lift (&2 * pi)])
    (\t.
         drop r %
         wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
         (Cx (drop r) * cexp (ii * Cx (drop t)))) =
    inv (Cx (&2)) *
    integral (interval [vec 0,lift (&2 * pi)])
    (\t.
         frechet_derivative f
         (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
         (cexp (ii * Cx (drop t)))))
proof
  let f be real^2->real^2;
  let w be real^2;
  let r be real^1;
  assume f continuous_on (:real^2) /\
  f differentiable_on (:real^2) /\
  (forall h. (\z. frechet_derivative f (at z) h) continuous_on (:real^2)) /\
  &0 < drop r [hyp];
  forall t.
      drop r %
      wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
      (Cx (drop r) * cexp (ii * Cx (drop t))) =
      inv (Cx (&2)) *
      (frechet_derivative f
       (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
       (cexp (ii * Cx (drop t))) +
       ii *
       frechet_derivative f
       (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
       (ii * cexp (ii * Cx (drop t)))) [fact]
  proof
    let t be real^1;
    ~(Cx (&2) = Cx (&0)) /\
    frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
    (cexp (ii * Cx (drop t))) +
    ii *
    frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
    (ii * cexp (ii * Cx (drop t))) =
    Cx (&2) *
    wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) *
    cnj (cexp (ii * Cx (drop t))) [sufficient33]
    proof
      thus ~(Cx (&2) = Cx (&0)) by (REWRITE_TAC [CX_INJ] THEN REAL_ARITH_TAC), hyp;
      thus frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
      (cexp (ii * Cx (drop t))) +
      ii *
      frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
      (ii * cexp (ii * Cx (drop t))) =
      Cx (&2) *
      wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) *
      cnj (cexp (ii * Cx (drop t)))
      proof
        f differentiable at (w + Cx (drop r) * cexp (ii * Cx (drop t))) [sufficient34] by ASM_MESON_TAC [DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV], hyp;
      qed by MATCH_MP_TAC WIRTINGER_DBAR_FRECHET_POLAR, sufficient34;
    end;
    wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) *
    cnj (cexp (ii * Cx (drop t))) =
    inv (Cx (&2)) *
    (frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
     (cexp (ii * Cx (drop t))) +
     ii *
     frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
     (ii * cexp (ii * Cx (drop t)))) [sufficient32] by MATCH_MP_TAC
      (COMPLEX_FIELD
         `~(Cx(&2) = Cx(&0)) /\ f1 + ii * f2 = Cx(&2) * d * c
           ==> d * c = inv(Cx(&2)) * (f1 + ii * f2)`), sufficient33;
  qed by ASM_SIMP_TAC [POLAR_CEXP_SIMPLIFY], hyp, sufficient32;
  ((\t.
       frechet_derivative f
       (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
       (cexp (ii * Cx (drop t))) +
       ii *
       frechet_derivative f
       (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
       (ii * cexp (ii * Cx (drop t)))) integrable_on
  interval [vec 0,lift (&2 * pi)]) [fact2]
  proof
    (\t.
         frechet_derivative f
         (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
         (cexp (ii * Cx (drop t))) +
         ii *
         frechet_derivative f
         (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
         (ii * cexp (ii * Cx (drop t)))) =
    (\t.
         Cx (&2) *
         wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) *
         cnj (cexp (ii * Cx (drop t)))) [first10]
    proof
      now [sufficient22]
        let t be real^1;
        thus frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
        (cexp (ii * Cx (drop t))) +
        ii *
        frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
        (ii * cexp (ii * Cx (drop t))) =
        Cx (&2) *
        wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) *
        cnj (cexp (ii * Cx (drop t)))
        proof
          f differentiable at (w + Cx (drop r) * cexp (ii * Cx (drop t))) [sufficient23] by ASM_MESON_TAC [DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV], hyp, fact;
        qed by MATCH_MP_TAC WIRTINGER_DBAR_FRECHET_POLAR, sufficient23;
      end;
      forall x.
          frechet_derivative f
          (at (w + Cx (drop r) * cexp (ii * Cx (drop x))))
          (cexp (ii * Cx (drop x))) +
          ii *
          frechet_derivative f
          (at (w + Cx (drop r) * cexp (ii * Cx (drop x))))
          (ii * cexp (ii * Cx (drop x))) =
          Cx (&2) *
          wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop x))) *
          cnj (cexp (ii * Cx (drop x))) [sufficient21] by X_GEN_TAC `t:real^1`, hyp, fact, sufficient22;
    qed by REWRITE_TAC [FUN_EQ_THM], sufficient21;
    ((\t.
         Cx (&2) *
         wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) *
         cnj (cexp (ii * Cx (drop t)))) integrable_on
    interval [vec 0,lift (&2 * pi)]) [second10]
    proof
      ((\t. Cx (&2)) continuous_on interval [vec 0,lift (&2 * pi)] /\
      (\t.
           wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) *
           cnj (cexp (ii * Cx (drop t)))) continuous_on
      interval [vec 0,lift (&2 * pi)]) [sufficient25]
      proof
        thus ((\t. Cx (&2)) continuous_on interval [vec 0,lift (&2 * pi)]) by REWRITE_TAC [CONTINUOUS_ON_CONST];
        thus ((\t.
             wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) *
             cnj (cexp (ii * Cx (drop t)))) continuous_on
        interval [vec 0,lift (&2 * pi)])
        proof
          ((\t. wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t)))) continuous_on
          interval [vec 0,lift (&2 * pi)] /\
          (\t. cnj (cexp (ii * Cx (drop t)))) continuous_on
          interval [vec 0,lift (&2 * pi)]) [sufficient26]
          proof
            thus ((\t. wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t)))) continuous_on
            interval [vec 0,lift (&2 * pi)])
            proof
              (\t. wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t)))) =
              (\z. wirtinger_dbar f z) o
              (\t. w + Cx (drop r) * cexp (ii * Cx (drop t))) [first12] by REWRITE_TAC [o_DEF];
              ((\z. wirtinger_dbar f z) o
              (\t. w + Cx (drop r) * cexp (ii * Cx (drop t))) continuous_on
              interval [vec 0,lift (&2 * pi)]) [second12]
              proof
                (\t. w + Cx (drop r) * cexp (ii * Cx (drop t))) continuous_on
                interval [vec 0,lift (&2 * pi)] /\
                (\z. wirtinger_dbar f z) continuous_on
                IMAGE (\t. w + Cx (drop r) * cexp (ii * Cx (drop t)))
                (interval [vec 0,lift (&2 * pi)]) [sufficient29]
                proof
                  thus ((\t. w + Cx (drop r) * cexp (ii * Cx (drop t))) continuous_on
                  interval [vec 0,lift (&2 * pi)]) by REWRITE_TAC [CONTINUOUS_ON_POLAR_PATH_INTERVAL];
                  thus (\z. wirtinger_dbar f z) continuous_on
                  IMAGE (\t. w + Cx (drop r) * cexp (ii * Cx (drop t)))
                  (interval [vec 0,lift (&2 * pi)])
                  proof
                    exists s.
                        (\z. wirtinger_dbar f z) continuous_on s /\
                        IMAGE (\t. w + Cx (drop r) * cexp (ii * Cx (drop t)))
                        (interval [vec 0,lift (&2 * pi)]) SUBSET
                        s [sufficient30]
                    proof
                      take (:real^2);
                      (\z. wirtinger_dbar f z) continuous_on (:real^2) [sufficient31] by MATCH_MP_TAC WIRTINGER_DBAR_CONTINUOUS, hyp;
                    qed by REWRITE_TAC [SUBSET_UNIV], sufficient31;
                  qed by MATCH_MP_TAC CONTINUOUS_ON_SUBSET, sufficient30;
                end;
              qed by MATCH_MP_TAC CONTINUOUS_ON_COMPOSE, sufficient29;
            qed by SUBGOAL_THEN
              `(\t:real^1. wirtinger_dbar (f:complex->complex)
                           (w + Cx(drop r) * cexp(ii * Cx(drop t)))) =
                         ((\z. wirtinger_dbar f z) o
                          (\t. w + Cx(drop r) * cexp(ii * Cx(drop t))))`
              SUBST1_TAC, hyp, fact, first12, second12;
            thus ((\t. cnj (cexp (ii * Cx (drop t)))) continuous_on
            interval [vec 0,lift (&2 * pi)])
            proof
              (\t. cnj (cexp (ii * Cx (drop t)))) =
              cnj o (\t. cexp (ii * Cx (drop t))) [first11] by REWRITE_TAC [o_DEF];
              (cnj o (\t. cexp (ii * Cx (drop t))) continuous_on
              interval [vec 0,lift (&2 * pi)]) [second11]
              proof
                (\t. cexp (ii * Cx (drop t))) continuous_on
                interval [vec 0,lift (&2 * pi)] /\
                cnj continuous_on
                IMAGE (\t. cexp (ii * Cx (drop t))) (interval [vec 0,lift (&2 * pi)]) [sufficient27]
                proof
                  thus ((\t. cexp (ii * Cx (drop t))) continuous_on
                  interval [vec 0,lift (&2 * pi)])
                  proof
                    exists s.
                        (\t. cexp (ii * Cx (drop t))) continuous_on s /\
                        interval [vec 0,lift (&2 * pi)] SUBSET s [sufficient28]
                    proof
                      take (:real^1);
                    qed by REWRITE_TAC [SUBSET_UNIV; CONT_CEXP_POLAR];
                  qed by MATCH_MP_TAC CONTINUOUS_ON_SUBSET, sufficient28;
                  thus cnj continuous_on
                  IMAGE (\t. cexp (ii * Cx (drop t))) (interval [vec 0,lift (&2 * pi)]) by REWRITE_TAC [CONTINUOUS_ON_CNJ];
                end;
              qed by MATCH_MP_TAC CONTINUOUS_ON_COMPOSE, sufficient27;
            qed by SUBGOAL_THEN
              `(\t:real^1. cnj(cexp(ii * Cx(drop t)))) =
                         (cnj o (\t. cexp(ii * Cx(drop t))))`
              SUBST1_TAC, hyp, fact, first11, second11;
          end;
        qed by MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL, sufficient26;
      end;
      ((\t.
           Cx (&2) *
           wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) *
           cnj (cexp (ii * Cx (drop t)))) continuous_on
      interval [vec 0,lift (&2 * pi)]) [sufficient24] by MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL, sufficient25;
    qed by MATCH_MP_TAC INTEGRABLE_CONTINUOUS, sufficient24;
  qed by SUBGOAL_THEN
    `(\t:real^1. frechet_derivative (f:complex->complex)
             (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
             (cexp(ii * Cx(drop t))) +
           ii * frechet_derivative f
             (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
             (ii * cexp(ii * Cx(drop t)))) =
           (\t. Cx(&2) * wirtinger_dbar f
                  (w + Cx(drop r) * cexp(ii * Cx(drop t))) *
                cnj(cexp(ii * Cx(drop t))))`
    SUBST1_TAC, hyp, fact, first10, second10;
  integral (interval [vec 0,lift (&2 * pi)])
  (\t.
       inv (Cx (&2)) *
       (frechet_derivative f
        (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
        (cexp (ii * Cx (drop t))) +
        ii *
        frechet_derivative f
        (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
        (ii * cexp (ii * Cx (drop t))))) =
  inv (Cx (&2)) *
  integral (interval [vec 0,lift (&2 * pi)])
  (\t.
       frechet_derivative f
       (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
       (cexp (ii * Cx (drop t))) +
       ii *
       frechet_derivative f
       (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
       (ii * cexp (ii * Cx (drop t)))) [first] by MATCH_MP_TAC INTEGRAL_COMPLEX_LMUL, fact2;
  inv (Cx (&2)) *
  integral (interval [vec 0,lift (&2 * pi)])
  (\t.
       frechet_derivative f
       (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
       (cexp (ii * Cx (drop t))) +
       ii *
       frechet_derivative f
       (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
       (ii * cexp (ii * Cx (drop t)))) =
  inv (Cx (&2)) *
  integral (interval [vec 0,lift (&2 * pi)])
  (\t.
       frechet_derivative f
       (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
       (cexp (ii * Cx (drop t)))) [second]
  proof
    ((\t.
         frechet_derivative f
         (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
         (cexp (ii * Cx (drop t)))) integrable_on
    interval [vec 0,lift (&2 * pi)] /\
    (\t.
         ii *
         frechet_derivative f
         (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
         (ii * cexp (ii * Cx (drop t)))) integrable_on
    interval [vec 0,lift (&2 * pi)]) [first2]
    proof
      ((\t.
           frechet_derivative f
           (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
           (ii * cexp (ii * Cx (drop t)))) integrable_on
      interval [vec 0,lift (&2 * pi)]) [fact3]
      proof
        ~(drop r = &0) [fact5] by ASM_REAL_ARITH_TAC, hyp, fact, fact2;
        (((\t.
              frechet_derivative f
              (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
              (Cx (drop r) * cexp (ii * Cx (drop t)) * ii)) has_integral
         f (w + Cx (drop r) * cexp (ii * Cx (drop (lift (&2 * pi))))) -
         f (w + Cx (drop r) * cexp (ii * Cx (drop (vec 0)))))
        (interval [vec 0,lift (&2 * pi)])
        ==> (\t.
                 frechet_derivative f
                 (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                 (ii * cexp (ii * Cx (drop t)))) integrable_on
            interval [vec 0,lift (&2 * pi)]) [sufficient8]
        proof
          assume ((\t.
                frechet_derivative f
                (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                (Cx (drop r) * cexp (ii * Cx (drop t)) * ii)) has_integral
           f (w + Cx (drop r) * cexp (ii * Cx (drop (lift (&2 * pi))))) -
           f (w + Cx (drop r) * cexp (ii * Cx (drop (vec 0)))))
          (interval [vec 0,lift (&2 * pi)]) [hyp2];
          forall t.
              frechet_derivative f
              (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
              (Cx (drop r) * cexp (ii * Cx (drop t)) * ii) =
              Cx (drop r) *
              frechet_derivative f
              (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
              (ii * cexp (ii * Cx (drop t))) [first5]
          proof
            now [sufficient9]
              let t' be real^1;
              thus frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t'))))
              (Cx (drop r) * cexp (ii * Cx (drop t')) * ii) =
              Cx (drop r) *
              frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t'))))
              (ii * cexp (ii * Cx (drop t')))
              proof
                Cx (drop r) * cexp (ii * Cx (drop t')) * ii =
                Cx (drop r) * ii * cexp (ii * Cx (drop t')) [first6] by SIMPLE_COMPLEX_ARITH_TAC, hyp, fact, fact2, fact5, hyp2;
                frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t'))))
                (Cx (drop r) * ii * cexp (ii * Cx (drop t'))) =
                Cx (drop r) *
                frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t'))))
                (ii * cexp (ii * Cx (drop t'))) [second4]
                proof
                  f differentiable at (w + Cx (drop r) * cexp (ii * Cx (drop t'))) [sufficient10] by ASM_MESON_TAC [DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV], hyp, fact, fact2, fact5, hyp2;
                qed by MATCH_MP_TAC FRECHET_DERIVATIVE_CX_LMUL, sufficient10;
              qed by SUBGOAL_THEN
                `Cx(drop(r:real^1)) * cexp(ii * Cx(drop t')) * ii =
                           Cx(drop r) * (ii * cexp(ii * Cx(drop(t':real^1))))`
                SUBST1_TAC, hyp, fact, fact2, fact5, hyp2, first6, second4;
            end;
          qed by X_GEN_TAC `t':real^1`, hyp, fact, fact2, fact5, hyp2, sufficient9;
          now [second5]
            assume ((\t.
                  Cx (drop r) *
                  frechet_derivative f
                  (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                  (ii * cexp (ii * Cx (drop t)))) has_integral
             f (w + Cx (drop r) * cexp (ii * Cx (drop (lift (&2 * pi))))) -
             f (w + Cx (drop r) * cexp (ii * Cx (drop (vec 0)))))
            (interval [vec 0,lift (&2 * pi)]) [hyp3];
            thus ((\t.
                 frechet_derivative f
                 (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                 (ii * cexp (ii * Cx (drop t)))) integrable_on
            interval [vec 0,lift (&2 * pi)])
            proof
              ((\t.
                   Cx (drop r) *
                   frechet_derivative f
                   (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                   (ii * cexp (ii * Cx (drop t)))) integrable_on
              interval [vec 0,lift (&2 * pi)]) [fact6] by MATCH_MP HAS_INTEGRAL_INTEGRABLE, hyp3;
              ((\t.
                   Cx (drop r) *
                   frechet_derivative f
                   (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                   (ii * cexp (ii * Cx (drop t)))) integrable_on
              interval [vec 0,lift (&2 * pi)]
              ==> (\t.
                       frechet_derivative f
                       (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                       (ii * cexp (ii * Cx (drop t)))) integrable_on
                  interval [vec 0,lift (&2 * pi)]) [sufficient11] by (REWRITE_TAC [GSYM COMPLEX_CMUL; INTEGRABLE_CMUL_EQ] THEN ASM_MESON_TAC []), hyp, fact, fact2, fact5;
            qed by MATCH_MP_TAC, sufficient11, fact6;
          end;
        qed by SUBGOAL_THEN
          `!t:real^1.
                  frechet_derivative (f:complex->complex)
                    (at (w + Cx(drop(r:real^1)) * cexp(ii * Cx(drop t))))
                    (Cx(drop r) * cexp(ii * Cx(drop t)) * ii) =
                  Cx(drop r) * frechet_derivative f
                    (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                    (ii * cexp(ii * Cx(drop t)))`
          (fun th -> RULE_ASSUM_TAC (REWRITE_RULE [th])), hyp, fact, fact2, fact5, hyp2, first5, second5;
        ((f continuous_on (:real^2) /\ f differentiable_on (:real^2)
         ==> ((\t.
                   frechet_derivative f
                   (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                   (Cx (drop r) * cexp (ii * Cx (drop t)) * ii)) has_integral
              f (w + Cx (drop r) * cexp (ii * Cx (drop (lift (&2 * pi))))) -
              f (w + Cx (drop r) * cexp (ii * Cx (drop (vec 0)))))
             (interval [vec 0,lift (&2 * pi)]))
        ==> (\t.
                 frechet_derivative f
                 (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                 (ii * cexp (ii * Cx (drop t)))) integrable_on
            interval [vec 0,lift (&2 * pi)]) [sufficient7] by ASM_REWRITE_TAC [], hyp, fact, fact2, fact5, sufficient8;
      qed by MP_TAC
        (SPECL
           [`f:complex->complex`;
           `w:complex`;
           `drop(r:real^1)`] ANGULAR_FTC), hyp, fact, fact2, fact5, sufficient7;
      ((\t.
           ii *
           frechet_derivative f
           (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
           (ii * cexp (ii * Cx (drop t)))) integrable_on
      interval [vec 0,lift (&2 * pi)]) [fact4]
      proof
        (\t.
             ii *
             frechet_derivative f
             (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
             (ii * cexp (ii * Cx (drop t)))) =
        (\x. ii * x) o
        (\t.
             frechet_derivative f
             (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
             (ii * cexp (ii * Cx (drop t)))) [first4] by REWRITE_TAC [o_DEF];
        ((\x. ii * x) o
        (\t.
             frechet_derivative f
             (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
             (ii * cexp (ii * Cx (drop t)))) integrable_on
        interval [vec 0,lift (&2 * pi)]) [second3]
        proof
          (\t.
               frechet_derivative f
               (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
               (ii * cexp (ii * Cx (drop t)))) integrable_on
          interval [vec 0,lift (&2 * pi)] /\
          linear (\x. ii * x) [sufficient6] by ASM_REWRITE_TAC [LINEAR_COMPLEX_MUL], hyp, fact, fact2, fact3;
        qed by MATCH_MP_TAC INTEGRABLE_LINEAR, sufficient6;
      qed by SUBGOAL_THEN
        `(\t:real^1. ii * frechet_derivative (f:complex->complex)
                    (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                    (ii * cexp(ii * Cx(drop t)))) =
                 ((\x:complex. ii * x) o
                  (\t. frechet_derivative f
                    (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                    (ii * cexp(ii * Cx(drop t)))))`
        SUBST1_TAC, hyp, fact, fact2, fact3, first4, second3;
      thus ((\t.
           frechet_derivative f
           (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
           (cexp (ii * Cx (drop t)))) integrable_on
      interval [vec 0,lift (&2 * pi)])
      proof
        (\t.
             frechet_derivative f
             (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
             (cexp (ii * Cx (drop t)))) =
        (\t.
             (frechet_derivative f
              (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
              (cexp (ii * Cx (drop t))) +
              ii *
              frechet_derivative f
              (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
              (ii * cexp (ii * Cx (drop t)))) -
             ii *
             frechet_derivative f
             (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
             (ii * cexp (ii * Cx (drop t)))) [first3]
        proof
          now [sufficient4]
            let t' be real^1;
            thus frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t'))))
            (cexp (ii * Cx (drop t'))) =
            (frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t'))))
             (cexp (ii * Cx (drop t'))) +
             ii *
             frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t'))))
             (ii * cexp (ii * Cx (drop t')))) -
            ii *
            frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t'))))
            (ii * cexp (ii * Cx (drop t'))) by CONV_TAC COMPLEX_RING, hyp, fact, fact2, fact3, fact4;
          end;
          forall x.
              frechet_derivative f
              (at (w + Cx (drop r) * cexp (ii * Cx (drop x))))
              (cexp (ii * Cx (drop x))) =
              (frechet_derivative f
               (at (w + Cx (drop r) * cexp (ii * Cx (drop x))))
               (cexp (ii * Cx (drop x))) +
               ii *
               frechet_derivative f
               (at (w + Cx (drop r) * cexp (ii * Cx (drop x))))
               (ii * cexp (ii * Cx (drop x)))) -
              ii *
              frechet_derivative f
              (at (w + Cx (drop r) * cexp (ii * Cx (drop x))))
              (ii * cexp (ii * Cx (drop x))) [sufficient3] by X_GEN_TAC `t':real^1`, hyp, fact, fact2, fact3, fact4, sufficient4;
        qed by REWRITE_TAC [FUN_EQ_THM], sufficient3;
        ((\t.
             (frechet_derivative f
              (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
              (cexp (ii * Cx (drop t))) +
              ii *
              frechet_derivative f
              (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
              (ii * cexp (ii * Cx (drop t)))) -
             ii *
             frechet_derivative f
             (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
             (ii * cexp (ii * Cx (drop t)))) integrable_on
        interval [vec 0,lift (&2 * pi)]) [second2]
        proof
          ((\t.
               frechet_derivative f
               (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
               (cexp (ii * Cx (drop t))) +
               ii *
               frechet_derivative f
               (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
               (ii * cexp (ii * Cx (drop t)))) integrable_on
          interval [vec 0,lift (&2 * pi)] /\
          (\t.
               ii *
               frechet_derivative f
               (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
               (ii * cexp (ii * Cx (drop t)))) integrable_on
          interval [vec 0,lift (&2 * pi)]) [sufficient5] by ASM_REWRITE_TAC [], hyp, fact, fact2, fact3, fact4;
        qed by MATCH_MP_TAC INTEGRABLE_SUB, sufficient5;
      qed by SUBGOAL_THEN
        `(\t:real^1. frechet_derivative (f:complex->complex)
                    (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                    (cexp(ii * Cx(drop t)))) =
                 (\t. (frechet_derivative (f:complex->complex)
                    (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                    (cexp(ii * Cx(drop t))) +
                  ii * frechet_derivative f
                    (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                    (ii * cexp(ii * Cx(drop t)))) -
                  ii * frechet_derivative f
                    (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                    (ii * cexp(ii * Cx(drop t))))`
        SUBST1_TAC, hyp, fact, fact2, fact3, fact4, first3, second2;
      thus ((\t.
           ii *
           frechet_derivative f
           (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
           (ii * cexp (ii * Cx (drop t)))) integrable_on
      interval [vec 0,lift (&2 * pi)]) by ASM_REWRITE_TAC [], hyp, fact, fact2, fact3, fact4;
    end;
    now [second6]
      assume ((\t.
           frechet_derivative f
           (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
           (cexp (ii * Cx (drop t)))) integrable_on
      interval [vec 0,lift (&2 * pi)]) [hyp4];
      assume ((\t.
           ii *
           frechet_derivative f
           (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
           (ii * cexp (ii * Cx (drop t)))) integrable_on
      interval [vec 0,lift (&2 * pi)]) [hyp5];
      thus integral (interval [vec 0,lift (&2 * pi)])
      (\t.
           frechet_derivative f
           (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
           (cexp (ii * Cx (drop t))) +
           ii *
           frechet_derivative f
           (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
           (ii * cexp (ii * Cx (drop t)))) =
      integral (interval [vec 0,lift (&2 * pi)])
      (\t.
           frechet_derivative f
           (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
           (cexp (ii * Cx (drop t))))
      proof
        ~(drop r = &0) [fact7] by ASM_REAL_ARITH_TAC, hyp, fact, fact2, hyp4, hyp5;
        integral (interval [vec 0,lift (&2 * pi)])
        (\t.
             frechet_derivative f
             (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
             (ii * cexp (ii * Cx (drop t)))) =
        vec 0
        ==> integral (interval [vec 0,lift (&2 * pi)])
            (\t.
                 frechet_derivative f
                 (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                 (cexp (ii * Cx (drop t)))) +
            integral (interval [vec 0,lift (&2 * pi)])
            (\t.
                 ii *
                 frechet_derivative f
                 (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                 (ii * cexp (ii * Cx (drop t)))) =
            integral (interval [vec 0,lift (&2 * pi)])
            (\t.
                 frechet_derivative f
                 (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                 (cexp (ii * Cx (drop t)))) [sufficient14]
        proof
          assume integral (interval [vec 0,lift (&2 * pi)])
          (\t.
               frechet_derivative f
               (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
               (ii * cexp (ii * Cx (drop t)))) =
          vec 0 [hyp6];
          ((\t.
               frechet_derivative f
               (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
               (ii * cexp (ii * Cx (drop t)))) integrable_on
          interval [vec 0,lift (&2 * pi)]) [fact8]
          proof
            (((\t.
                  frechet_derivative f
                  (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                  (Cx (drop r) * cexp (ii * Cx (drop t)) * ii)) has_integral
             f (w + Cx (drop r) * cexp (ii * Cx (drop (lift (&2 * pi))))) -
             f (w + Cx (drop r) * cexp (ii * Cx (drop (vec 0)))))
            (interval [vec 0,lift (&2 * pi)])
            ==> (\t.
                     frechet_derivative f
                     (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                     (ii * cexp (ii * Cx (drop t)))) integrable_on
                interval [vec 0,lift (&2 * pi)]) [sufficient17]
            proof
              assume ((\t.
                    frechet_derivative f
                    (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                    (Cx (drop r) * cexp (ii * Cx (drop t)) * ii)) has_integral
               f (w + Cx (drop r) * cexp (ii * Cx (drop (lift (&2 * pi))))) -
               f (w + Cx (drop r) * cexp (ii * Cx (drop (vec 0)))))
              (interval [vec 0,lift (&2 * pi)]) [hyp7];
              forall t.
                  frechet_derivative f
                  (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                  (Cx (drop r) * cexp (ii * Cx (drop t)) * ii) =
                  Cx (drop r) *
                  frechet_derivative f
                  (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                  (ii * cexp (ii * Cx (drop t))) [first8]
              proof
                now [sufficient18]
                  let t' be real^1;
                  thus frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t'))))
                  (Cx (drop r) * cexp (ii * Cx (drop t')) * ii) =
                  Cx (drop r) *
                  frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t'))))
                  (ii * cexp (ii * Cx (drop t')))
                  proof
                    Cx (drop r) * cexp (ii * Cx (drop t')) * ii =
                    Cx (drop r) * ii * cexp (ii * Cx (drop t')) [first9] by SIMPLE_COMPLEX_ARITH_TAC, hyp, fact, fact2, hyp4, hyp5, fact7, hyp6, hyp7;
                    frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t'))))
                    (Cx (drop r) * ii * cexp (ii * Cx (drop t'))) =
                    Cx (drop r) *
                    frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t'))))
                    (ii * cexp (ii * Cx (drop t'))) [second8]
                    proof
                      f differentiable at (w + Cx (drop r) * cexp (ii * Cx (drop t'))) [sufficient19] by ASM_MESON_TAC [DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV], hyp, fact, fact2, hyp4, hyp5, fact7, hyp6, hyp7;
                    qed by MATCH_MP_TAC FRECHET_DERIVATIVE_CX_LMUL, sufficient19;
                  qed by SUBGOAL_THEN
                    `Cx(drop(r:real^1)) * cexp(ii * Cx(drop t')) * ii =
                                        Cx(drop r) * (ii * cexp(ii * Cx(drop(t':real^1))))`
                    SUBST1_TAC, hyp, fact, fact2, hyp4, hyp5, fact7, hyp6, hyp7, first9, second8;
                end;
              qed by X_GEN_TAC `t':real^1`, hyp, fact, fact2, hyp4, hyp5, fact7, hyp6, hyp7, sufficient18;
              now [second9]
                assume ((\t.
                      Cx (drop r) *
                      frechet_derivative f
                      (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                      (ii * cexp (ii * Cx (drop t)))) has_integral
                 f (w + Cx (drop r) * cexp (ii * Cx (drop (lift (&2 * pi))))) -
                 f (w + Cx (drop r) * cexp (ii * Cx (drop (vec 0)))))
                (interval [vec 0,lift (&2 * pi)]) [hyp8];
                thus ((\t.
                     frechet_derivative f
                     (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                     (ii * cexp (ii * Cx (drop t)))) integrable_on
                interval [vec 0,lift (&2 * pi)])
                proof
                  ((\t.
                       Cx (drop r) *
                       frechet_derivative f
                       (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                       (ii * cexp (ii * Cx (drop t)))) integrable_on
                  interval [vec 0,lift (&2 * pi)]) [fact9] by MATCH_MP HAS_INTEGRAL_INTEGRABLE, hyp8;
                  ((\t.
                       Cx (drop r) *
                       frechet_derivative f
                       (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                       (ii * cexp (ii * Cx (drop t)))) integrable_on
                  interval [vec 0,lift (&2 * pi)]
                  ==> (\t.
                           frechet_derivative f
                           (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                           (ii * cexp (ii * Cx (drop t)))) integrable_on
                      interval [vec 0,lift (&2 * pi)]) [sufficient20] by (REWRITE_TAC [GSYM COMPLEX_CMUL; INTEGRABLE_CMUL_EQ] THEN ASM_MESON_TAC []), hyp, fact, fact2, hyp4, hyp5, fact7, hyp6;
                qed by MATCH_MP_TAC, sufficient20, fact9;
              end;
            qed by SUBGOAL_THEN
              `!t:real^1.
                    frechet_derivative (f:complex->complex)
                      (at (w + Cx(drop(r:real^1)) * cexp(ii * Cx(drop t))))
                      (Cx(drop r) * cexp(ii * Cx(drop t)) * ii) =
                    Cx(drop r) * frechet_derivative f
                      (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                      (ii * cexp(ii * Cx(drop t)))`
              (fun th -> RULE_ASSUM_TAC (REWRITE_RULE [th])), hyp, fact, fact2, hyp4, hyp5, fact7, hyp6, hyp7, first8, second9;
            ((f continuous_on (:real^2) /\ f differentiable_on (:real^2)
             ==> ((\t.
                       frechet_derivative f
                       (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                       (Cx (drop r) * cexp (ii * Cx (drop t)) * ii)) has_integral
                  f (w + Cx (drop r) * cexp (ii * Cx (drop (lift (&2 * pi))))) -
                  f (w + Cx (drop r) * cexp (ii * Cx (drop (vec 0)))))
                 (interval [vec 0,lift (&2 * pi)]))
            ==> (\t.
                     frechet_derivative f
                     (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                     (ii * cexp (ii * Cx (drop t)))) integrable_on
                interval [vec 0,lift (&2 * pi)]) [sufficient16] by ASM_REWRITE_TAC [], hyp, fact, fact2, hyp4, hyp5, fact7, hyp6, sufficient17;
          qed by MP_TAC
            (SPECL
               [`f:complex->complex`;
               `w:complex`;
               `drop(r:real^1)`] ANGULAR_FTC), hyp, fact, fact2, hyp4, hyp5, fact7, hyp6, sufficient16;
          integral (interval [vec 0,lift (&2 * pi)])
          (\t.
               ii *
               frechet_derivative f
               (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
               (ii * cexp (ii * Cx (drop t)))) =
          ii *
          integral (interval [vec 0,lift (&2 * pi)])
          (\t.
               frechet_derivative f
               (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
               (ii * cexp (ii * Cx (drop t)))) [first7] by MATCH_MP_TAC INTEGRAL_COMPLEX_LMUL, fact8;
          ii *
          integral (interval [vec 0,lift (&2 * pi)])
          (\t.
               frechet_derivative f
               (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
               (ii * cexp (ii * Cx (drop t)))) =
          vec 0 [second7] by ASM_REWRITE_TAC [COMPLEX_VEC_0; COMPLEX_MUL_RZERO], hyp, fact, fact2, hyp4, hyp5, fact7, hyp6, fact8;
          integral (interval [vec 0,lift (&2 * pi)])
          (\t.
               ii *
               frechet_derivative f
               (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
               (ii * cexp (ii * Cx (drop t)))) =
          vec 0 [sufficient15] by SUBGOAL_THEN
            `integral (interval[vec 0, lift(&2 * pi)])
                  (\t:real^1. ii * frechet_derivative (f:complex->complex)
                    (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                    (ii * cexp(ii * Cx(drop t)))) =
                 ii * integral (interval[vec 0, lift(&2 * pi)])
                  (\t. frechet_derivative (f:complex->complex)
                    (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                    (ii * cexp(ii * Cx(drop t))))`
            SUBST1_TAC, hyp, fact, fact2, hyp4, hyp5, fact7, hyp6, fact8, first7, second7;
        qed by SUBGOAL_THEN
          `integral (interval[vec 0, lift(&2 * pi)])
                (\t:real^1. ii * frechet_derivative (f:complex->complex)
                  (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                  (ii * cexp(ii * Cx(drop t)))) = vec 0`
          (fun th -> REWRITE_TAC [th; VECTOR_ADD_RID]), hyp, fact, fact2, hyp4, hyp5, fact7, hyp6, fact8, sufficient15;
        (f continuous_on (:real^2) /\
         f differentiable_on (:real^2) /\
         ~(drop r = &0)
         ==> integral (interval [vec 0,lift (&2 * pi)])
             (\t.
                  frechet_derivative f
                  (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                  (ii * cexp (ii * Cx (drop t)))) =
             vec 0)
        ==> integral (interval [vec 0,lift (&2 * pi)])
            (\t.
                 frechet_derivative f
                 (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                 (cexp (ii * Cx (drop t)))) +
            integral (interval [vec 0,lift (&2 * pi)])
            (\t.
                 ii *
                 frechet_derivative f
                 (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                 (ii * cexp (ii * Cx (drop t)))) =
            integral (interval [vec 0,lift (&2 * pi)])
            (\t.
                 frechet_derivative f
                 (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                 (cexp (ii * Cx (drop t)))) [sufficient13] by ASM_REWRITE_TAC [], hyp, fact, fact2, hyp4, hyp5, fact7, sufficient14;
        integral (interval [vec 0,lift (&2 * pi)])
        (\t.
             frechet_derivative f
             (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
             (cexp (ii * Cx (drop t)))) +
        integral (interval [vec 0,lift (&2 * pi)])
        (\t.
             ii *
             frechet_derivative f
             (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
             (ii * cexp (ii * Cx (drop t)))) =
        integral (interval [vec 0,lift (&2 * pi)])
        (\t.
             frechet_derivative f
             (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
             (cexp (ii * Cx (drop t)))) [sufficient12] by MP_TAC
          (SPECL
             [`f:complex->complex`;
             `w:complex`;
             `drop(r:real^1)`] ANGULAR_INTEGRAL_II_ZERO), hyp, fact, fact2, hyp4, hyp5, fact7, sufficient13;
      qed by ASM_SIMP_TAC [INTEGRAL_ADD], hyp, fact, fact2, hyp4, hyp5, sufficient12;
    end;
    integral (interval [vec 0,lift (&2 * pi)])
    (\t.
         frechet_derivative f
         (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
         (cexp (ii * Cx (drop t))) +
         ii *
         frechet_derivative f
         (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
         (ii * cexp (ii * Cx (drop t)))) =
    integral (interval [vec 0,lift (&2 * pi)])
    (\t.
         frechet_derivative f
         (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
         (cexp (ii * Cx (drop t)))) [sufficient2] by SUBGOAL_THEN
      `((\t:real^1. frechet_derivative (f:complex->complex)
              (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
              (cexp(ii * Cx(drop t))))
           integrable_on (interval[vec 0, lift(&2 * pi)])) /\
           ((\t:real^1. ii * frechet_derivative (f:complex->complex)
              (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
              (ii * cexp(ii * Cx(drop t))))
           integrable_on (interval[vec 0, lift(&2 * pi)]))`
      STRIP_ASSUME_TAC, hyp, fact, fact2, first2, second6;
  qed by AP_TERM_TAC, sufficient2;
  integral (interval [vec 0,lift (&2 * pi)])
  (\t.
       inv (Cx (&2)) *
       (frechet_derivative f
        (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
        (cexp (ii * Cx (drop t))) +
        ii *
        frechet_derivative f
        (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
        (ii * cexp (ii * Cx (drop t))))) =
  inv (Cx (&2)) *
  integral (interval [vec 0,lift (&2 * pi)])
  (\t.
       frechet_derivative f
       (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
       (cexp (ii * Cx (drop t)))) [sufficient] by SUBGOAL_THEN
    `integral (interval[vec 0, lift(&2 * pi)])
          (\t:real^1. inv(Cx(&2)) *
            (frechet_derivative (f:complex->complex)
              (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
              (cexp(ii * Cx(drop t))) +
             ii * frechet_derivative f
              (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
              (ii * cexp(ii * Cx(drop t))))) =
         inv(Cx(&2)) *
         integral (interval[vec 0, lift(&2 * pi)])
          (\t:real^1. frechet_derivative (f:complex->complex)
              (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
              (cexp(ii * Cx(drop t))) +
             ii * frechet_derivative f
              (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
              (ii * cexp(ii * Cx(drop t))))`
    SUBST1_TAC, hyp, fact, fact2, first, second;
qed by ASM_REWRITE_TAC [], hyp, fact, sufficient;
|miz}));;

(* For each fixed angle t, the radial integral from 0 to infinity            *)
(* of the radial derivative equals -f(w) (by FTC + compact support).         *)

let RADIAL_INTEGRAL_NEG_FW = Miz3_inline.prove
 (`!f:complex->complex w t0.
     f continuous_on (:complex) /\
     f differentiable_on (:complex) /\
     bounded (support (+) f (:complex))
     ==> integral {r:real^1 | &0 <= drop r}
           (\r. frechet_derivative f
                  (at (w + Cx(drop r) * cexp(ii * Cx t0)))
                  (cexp(ii * Cx t0))) = --(f w)`,
  ("@binding:100/green.ml:2273:4:RADIAL_INTEGRAL_NEG_FW:0", {miz|!f w t0. (f continuous_on (:real^2) /\
f differentiable_on (:real^2) /\
bounded (support (+) f (:real^2))
==> integral {r | &0 <= drop r}
    (\r.
         frechet_derivative f
         (at (w + Cx (drop r) * cexp (ii * Cx t0)))
         (cexp (ii * Cx t0))) =
    --f w)
proof
  let f be real^2->real^2;
  let w be real^2;
  let t0 be real;
  assume f continuous_on (:real^2) /\
  f differentiable_on (:real^2) /\
  bounded (support (+) f (:real^2)) [hyp];
  f continuous_on (:real^2) [part] by MESON_TAC, hyp;
  f differentiable_on (:real^2) [part2] by MESON_TAC, hyp;
  bounded (support (+) f (:real^2)) [part3] by MESON_TAC, hyp;
  now [sufficient2]
    let R be real;
    assume &0 < R [hyp2];
    assume forall x. x IN support (+) f (:real^2) ==> norm x <= R [hyp3];
    thus integral {r | &0 <= drop r}
    (\r.
         frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0)))
         (cexp (ii * Cx t0))) =
    --f w
    proof
      set B = R + norm w + &1;
      R + norm w + &1 = B [fold] by REFL_TAC;
      (forall a.
           (\r.
                frechet_derivative f
                (at (w + Cx (drop r) * cexp (ii * Cx t0)))
                (cexp (ii * Cx t0))) integrable_on
           interval [vec 0,a]) /\
      ((\a.
            integral (interval [vec 0,lift a])
            (\r.
                 frechet_derivative f
                 (at (w + Cx (drop r) * cexp (ii * Cx t0)))
                 (cexp (ii * Cx t0)))) -->
       --f w)
      at_posinfinity [sufficient4]
      proof
        thus (forall a.
            (\r.
                 frechet_derivative f
                 (at (w + Cx (drop r) * cexp (ii * Cx t0)))
                 (cexp (ii * Cx t0))) integrable_on
            interval [vec 0,a])
        proof
          let a be real^1;
          cases;
          suppose drop a <= &0 [case_hyp];
            content (interval [vec 0,a]) = &0 [sufficient13] by (REWRITE_TAC [CONTENT_EQ_0_1; DROP_VEC] THEN ASM_REAL_ARITH_TAC), part, part2, hyp2, hyp3, fold, case_hyp;
          qed by MATCH_MP_TAC INTEGRABLE_ON_NULL, sufficient13;
          suppose ~(drop a <= &0) [case_hyp2];
            exists i.
                ((\r.
                      frechet_derivative f
                      (at (w + Cx (drop r) * cexp (ii * Cx t0)))
                      (cexp (ii * Cx t0))) has_integral
                 i)
                (interval [vec 0,a]) [sufficient14]
            proof
              take f (w + Cx (drop a) * cexp (ii * Cx t0)) - f w;
              &0 < drop a [first5] by ASM_REAL_ARITH_TAC, part, part2, hyp2, hyp3, fold, case_hyp2;
              ((\r.
                    frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0)))
                    (cexp (ii * Cx t0))) has_integral
               f (w + Cx (drop a) * cexp (ii * Cx t0)) - f w)
              (interval [vec 0,lift (drop a)])
              ==> ((\r.
                        frechet_derivative f
                        (at (w + Cx (drop r) * cexp (ii * Cx t0)))
                        (cexp (ii * Cx t0))) has_integral
                   f (w + Cx (drop a) * cexp (ii * Cx t0)) - f w)
                  (interval [vec 0,a]) [second5] by REWRITE_TAC [LIFT_DROP];
              (&0 < drop a
               ==> ((\r.
                         frechet_derivative f
                         (at (w + Cx (drop r) * cexp (ii * Cx t0)))
                         (cexp (ii * Cx t0))) has_integral
                    f (w + Cx (drop a) * cexp (ii * Cx t0)) - f w)
                   (interval [vec 0,lift (drop a)]))
              ==> ((\r.
                        frechet_derivative f
                        (at (w + Cx (drop r) * cexp (ii * Cx t0)))
                        (cexp (ii * Cx t0))) has_integral
                   f (w + Cx (drop a) * cexp (ii * Cx t0)) - f w)
                  (interval [vec 0,a]) [sufficient16] by ANTS_TAC, part, part2, hyp2, hyp3, fold, case_hyp2, first5, second5;
              (f continuous_on (:real^2) /\
               f differentiable_on (:real^2) /\
               &0 < drop a
               ==> ((\r.
                         frechet_derivative f
                         (at (w + Cx (drop r) * cexp (ii * Cx t0)))
                         (cexp (ii * Cx t0))) has_integral
                    f (w + Cx (drop a) * cexp (ii * Cx t0)) - f w)
                   (interval [vec 0,lift (drop a)]))
              ==> ((\r.
                        frechet_derivative f
                        (at (w + Cx (drop r) * cexp (ii * Cx t0)))
                        (cexp (ii * Cx t0))) has_integral
                   f (w + Cx (drop a) * cexp (ii * Cx t0)) - f w)
                  (interval [vec 0,a]) [sufficient15] by ASM_REWRITE_TAC [], part, part2, hyp2, hyp3, fold, case_hyp2, sufficient16;
            qed by MP_TAC
              (SPECL
                 [`f:complex->complex`;
                 `w:complex`;
                 `t0:real`;
                 `drop(a:real^1)`] RADIAL_FTC), part, part2, hyp2, hyp3, fold, case_hyp2, sufficient15;
          qed by MATCH_MP_TAC HAS_INTEGRAL_INTEGRABLE, sufficient14;
        end;
        thus ((\a.
              integral (interval [vec 0,lift a])
              (\r.
                   frechet_derivative f
                   (at (w + Cx (drop r) * cexp (ii * Cx t0)))
                   (cexp (ii * Cx t0)))) -->
         --f w)
        at_posinfinity
        proof
          forall e.
              &0 < e
              ==> (exists b.
                       forall x.
                           x >= b
                           ==> dist
                               (integral (interval [vec 0,lift x])
                                (\r.
                                     frechet_derivative f
                                     (at (w + Cx (drop r) * cexp (ii * Cx t0)))
                                     (cexp (ii * Cx t0))),
                                --f w) <
                               e) [sufficient5]
          proof
            let e be real;
            assume &0 < e [hyp4];
            take B;
            now [sufficient6]
              let a be real;
              thus a >= B
              ==> dist
                  (integral (interval [vec 0,lift a])
                   (\r.
                        frechet_derivative f
                        (at (w + Cx (drop r) * cexp (ii * Cx t0)))
                        (cexp (ii * Cx t0))),
                   --f w) <
                  e
              proof
                assume a >= B [hyp5];
                &0 < a [fact] by (MP_TAC (ISPEC `w:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC), part, part2, hyp2, hyp3, fold, hyp4, hyp5;
                integral (interval [vec 0,lift a])
                (\r.
                     frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0)))
                     (cexp (ii * Cx t0))) =
                f (w + Cx a * cexp (ii * Cx t0)) - f w [first]
                proof
                  f continuous_on (:real^2) /\ f differentiable_on (:real^2) /\ &0 < a [sufficient8] by ASM_REWRITE_TAC [], part, part2, hyp2, hyp3, fold, hyp4, hyp5, fact;
                  ((\r.
                        frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0)))
                        (cexp (ii * Cx t0))) has_integral
                   f (w + Cx a * cexp (ii * Cx t0)) - f w)
                  (interval [vec 0,lift a]) [sufficient7] by MATCH_MP_TAC RADIAL_FTC, sufficient8;
                qed by MATCH_MP_TAC INTEGRAL_UNIQUE, sufficient7;
                dist (f (w + Cx a * cexp (ii * Cx t0)) - f w,--f w) < e [second]
                proof
                  f (w + Cx a * cexp (ii * Cx t0)) = vec 0 [first2]
                  proof
                    ~(f (w + Cx a * cexp (ii * Cx t0)) = vec 0) ==> false [sufficient9]
                    proof
                      assume ~(f (w + Cx a * cexp (ii * Cx t0)) = vec 0) [hyp6];
                      norm (w + Cx a * cexp (ii * Cx t0)) <= R [first3]
                      proof
                        w + Cx a * cexp (ii * Cx t0) IN support (+) f (:real^2) [first4] by (REWRITE_TAC [IN_SUPPORT; IN_UNIV; NEUTRAL_VECTOR_ADD] THEN ASM_REWRITE_TAC []), part, part2, hyp2, hyp3, fold, hyp4, hyp5, fact, hyp6;
                        w + Cx a * cexp (ii * Cx t0) IN support (+) f (:real^2)
                        ==> norm (w + Cx a * cexp (ii * Cx t0)) <= R [second2] by ASM_MESON_TAC [], part, part2, hyp2, hyp3, fold, hyp4, hyp5, fact, hyp6;
                      qed by SUBGOAL_THEN
                        `w + Cx a * cexp(ii * Cx t0) IN
                               support (+) (f:complex->complex) (:complex)`
                        MP_TAC, part, part2, hyp2, hyp3, fold, hyp4, hyp5, fact, hyp6, first4, second2;
                      norm (w + Cx a * cexp (ii * Cx t0)) <= R ==> false [second3]
                      proof
                        abs a <= norm (w + Cx a * cexp (ii * Cx t0)) + norm w
                        ==> ~(norm (w + Cx a * cexp (ii * Cx t0)) <= R) [sufficient12] by (MP_TAC (ISPEC `w:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC), part, part2, hyp2, hyp3, fold, hyp4, hyp5, fact, hyp6;
                        norm (Cx a * cexp (ii * Cx t0)) <=
                        norm (w + Cx a * cexp (ii * Cx t0)) + norm w
                        ==> ~(norm (w + Cx a * cexp (ii * Cx t0)) <= R) [sufficient11] by REWRITE_TAC [COMPLEX_NORM_MUL; NORM_CEXP_II; COMPLEX_NORM_CX; REAL_MUL_RID], sufficient12;
                        norm (Cx a * cexp (ii * Cx t0)) <=
                        norm (w + Cx a * cexp (ii * Cx t0)) +
                        norm (Cx a * cexp (ii * Cx t0) - (w + Cx a * cexp (ii * Cx t0)))
                        ==> norm (w + Cx a * cexp (ii * Cx t0)) <= R
                        ==> false [sufficient10] by REWRITE_TAC [COMPLEX_RING `x - (w + x):complex = --w`; NORM_NEG], sufficient11;
                      qed by MP_TAC
                        (ISPECL
                           [`Cx a * cexp(ii * Cx t0)`;
                           `w + Cx a * cexp(ii * Cx t0):complex`] NORM_TRIANGLE_SUB), part, part2, hyp2, hyp3, fold, hyp4, hyp5, fact, hyp6, sufficient10;
                    qed by SUBGOAL_THEN `norm(w + Cx a * cexp(ii * Cx t0):complex) <= R`
                      MP_TAC, part, part2, hyp2, hyp3, fold, hyp4, hyp5, fact, hyp6, first3, second3;
                  qed by MATCH_MP_TAC (TAUT `(~p ==> F) ==> p`), sufficient9;
                  dist (vec 0 - f w,--f w) < e [second4] by (REWRITE_TAC [VECTOR_SUB_LZERO; DIST_REFL] THEN ASM_REAL_ARITH_TAC), part, part2, hyp2, hyp3, fold, hyp4, hyp5, fact;
                qed by SUBGOAL_THEN
                  `(f:complex->complex)(w + Cx a * cexp(ii * Cx t0)) = vec 0`
                  SUBST1_TAC, part, part2, hyp2, hyp3, fold, hyp4, hyp5, fact, first2, second4;
              qed by SUBGOAL_THEN
                `integral (interval[vec 0:real^1, lift a])
                    (\r. frechet_derivative (f:complex->complex)
                           (at (w + Cx(drop r) * cexp(ii * Cx t0)))
                           (cexp(ii * Cx t0))) =
                   f(w + Cx a * cexp(ii * Cx t0)) - f w`
                SUBST1_TAC, part, part2, hyp2, hyp3, fold, hyp4, hyp5, fact, first, second;
            end;
          qed by X_GEN_TAC `a:real`, part, part2, hyp2, hyp3, fold, hyp4, sufficient6;
        qed by REWRITE_TAC [LIM_AT_POSINFINITY], sufficient5;
      end;
      ((\r.
            frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx t0)))
            (cexp (ii * Cx t0))) has_integral
       --f w)
      {r | &0 <= drop r} [sufficient3] by REWRITE_TAC [HAS_INTEGRAL_LIM_AT_POSINFINITY], sufficient4;
    qed by SUBGOAL_THEN
      `((\r:real^1. frechet_derivative (f:complex->complex)
                        (at (w + Cx(drop r) * cexp(ii * Cx t0)))
                        (cexp(ii * Cx t0)))
         has_integral --(f w)) {r:real^1 | &0 <= drop r}`
      (fun th -> REWRITE_TAC [MATCH_MP INTEGRAL_UNIQUE th]), part, part2, hyp2, hyp3, fold, sufficient3;
  end;
  (exists b.
       &0 < b /\ (forall x. x IN support (+) f (:real^2) ==> norm x <= b))
  ==> integral {r | &0 <= drop r}
      (\r.
           frechet_derivative f
           (at (w + Cx (drop r) * cexp (ii * Cx t0)))
           (cexp (ii * Cx t0))) =
      --f w [sufficient] by DISCH_THEN (X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC), part, part2, sufficient2;
qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [BOUNDED_POS])), part, part2, part3, sufficient;
|miz}));;

(* Helper: in real^1, nonneg and nonzero means positive                      *)
let DROP_POS_OF_NONNEG_NZ = Miz3_inline.prove
 (`!r:real^1. &0 <= drop r /\ ~(r = vec 0) ==> &0 < drop r`,
  ("@binding:100/green.ml:2349:4:DROP_POS_OF_NONNEG_NZ:0", {miz|forall r. &0 <= drop r /\ ~(r = vec 0) ==> &0 < drop r
proof
  let r be real^1;
qed by (REWRITE_TAC [CART_EQ; DIMINDEX_1; FORALL_1; VEC_COMPONENT; drop] THEN REAL_ARITH_TAC);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Helpers for Fubini swap of polar integrals.                               *)
(* ------------------------------------------------------------------------- *)

let WIRTINGER_DZ_FRECHET = Miz3_inline.prove
 (`!f:complex->complex z.
        wirtinger_dz f z =
        (frechet_derivative f (at z) (Cx(&1)) -
         ii * frechet_derivative f (at z) ii) / Cx(&2)`,
  ("@binding:100/green.ml:2358:4:WIRTINGER_DZ_FRECHET:0", {miz|forall f z.
    wirtinger_dz f z =
    (frechet_derivative f (at z) (Cx (&1)) -
     ii * frechet_derivative f (at z) ii) /
    Cx (&2)
proof
  let f be real^2->real^2;
  let z be real^2;
  (frechet_derivative f (at z) (vector [&1; &0])$1 +
   frechet_derivative f (at z) (vector [&0; &1])$2) /
  &2 =
  (frechet_derivative f (at z) (vector [&1; &0])$1 +
   --(&0 * frechet_derivative f (at z) (vector [&0; &1])$1 -
      &1 * frechet_derivative f (at z) (vector [&0; &1])$2)) /
  &2 /\
  (frechet_derivative f (at z) (vector [&1; &0])$2 -
   frechet_derivative f (at z) (vector [&0; &1])$1) /
  &2 =
  (frechet_derivative f (at z) (vector [&1; &0])$2 +
   --(&0 * frechet_derivative f (at z) (vector [&0; &1])$2 +
      &1 * frechet_derivative f (at z) (vector [&0; &1])$1)) /
  &2 [sufficient8] by (REWRITE_TAC [GSYM RE_DEF; GSYM IM_DEF] THEN REAL_ARITH_TAC);
  (Re (frechet_derivative f (at z) (vector [&1; &0])) +
   Im (frechet_derivative f (at z) (vector [&0; &1]))) /
  &2 =
  (Re (frechet_derivative f (at z) (vector [&1; &0])) +
   --(&0 * Re (frechet_derivative f (at z) (vector [&0; &1])) -
      &1 * Im (frechet_derivative f (at z) (vector [&0; &1])))) /
  &2 /\
  (Im (frechet_derivative f (at z) (vector [&1; &0])) -
   Re (frechet_derivative f (at z) (vector [&0; &1]))) /
  &2 =
  (Im (frechet_derivative f (at z) (vector [&1; &0])) +
   --(&0 * Im (frechet_derivative f (at z) (vector [&0; &1])) +
      &1 * Re (frechet_derivative f (at z) (vector [&0; &1])))) /
  &2 [sufficient7] by REWRITE_TAC [RE_DEF; IM_DEF], sufficient8;
  (frechet_derivative f (at z) (Cx (&1))$1 +
   frechet_derivative f (at z) ii$2) /
  &2 =
  (frechet_derivative f (at z) (vector [&1; &0])$1 +
   --(&0 * frechet_derivative f (at z) (vector [&0; &1])$1 -
      &1 * frechet_derivative f (at z) (vector [&0; &1])$2)) /
  &2 /\
  (frechet_derivative f (at z) (Cx (&1))$2 -
   frechet_derivative f (at z) ii$1) /
  &2 =
  (frechet_derivative f (at z) (vector [&1; &0])$2 +
   --(&0 * frechet_derivative f (at z) (vector [&0; &1])$2 +
      &1 * frechet_derivative f (at z) (vector [&0; &1])$1)) /
  &2 [sufficient6] by REWRITE_TAC [GSYM RE_DEF; GSYM IM_DEF; ii; CX_DEF; complex], sufficient7;
  (frechet_derivative f (at z) (basis 1)$1 +
   frechet_derivative f (at z) (basis 2)$2) /
  &2 =
  (frechet_derivative f (at z) (vector [&1; &0])$1 +
   --(&0 * frechet_derivative f (at z) (vector [&0; &1])$1 -
      &1 * frechet_derivative f (at z) (vector [&0; &1])$2)) /
  &2 /\
  (frechet_derivative f (at z) (basis 1)$2 -
   frechet_derivative f (at z) (basis 2)$1) /
  &2 =
  (frechet_derivative f (at z) (vector [&1; &0])$2 +
   --(&0 * frechet_derivative f (at z) (vector [&0; &1])$2 +
      &1 * frechet_derivative f (at z) (vector [&0; &1])$1)) /
  &2 [sufficient5] by REWRITE_TAC [COMPLEX_BASIS], sufficient6;
  (frechet_derivative f (at z) (basis 1)$1 +
   frechet_derivative f (at z) (basis 2)$2) /
  &2 =
  (vector :(real)list->real^2)
  [frechet_derivative f (at z) ((vector :(real)list->real^2) [&1; &0])$1 +
   (vector :(real)list->real^2)
   [--((vector :(real)list->real^2)
       [(vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1 -
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2;
        (vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2 +
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1]$
       1);
    --((vector :(real)list->real^2)
       [(vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1 -
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2;
        (vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2 +
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1]$
       2)]$
   1;
   frechet_derivative f (at z) ((vector :(real)list->real^2) [&1; &0])$2 +
   (vector :(real)list->real^2)
   [--((vector :(real)list->real^2)
       [(vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1 -
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2;
        (vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2 +
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1]$
       1);
    --((vector :(real)list->real^2)
       [(vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1 -
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2;
        (vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2 +
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1]$
       2)]$
   2]$
  1 /
  &2 /\
  (frechet_derivative f (at z) (basis 1)$2 -
   frechet_derivative f (at z) (basis 2)$1) /
  &2 =
  (vector :(real)list->real^2)
  [frechet_derivative f (at z) ((vector :(real)list->real^2) [&1; &0])$1 +
   (vector :(real)list->real^2)
   [--((vector :(real)list->real^2)
       [(vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1 -
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2;
        (vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2 +
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1]$
       1);
    --((vector :(real)list->real^2)
       [(vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1 -
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2;
        (vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2 +
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1]$
       2)]$
   1;
   frechet_derivative f (at z) ((vector :(real)list->real^2) [&1; &0])$2 +
   (vector :(real)list->real^2)
   [--((vector :(real)list->real^2)
       [(vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1 -
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2;
        (vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2 +
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1]$
       1);
    --((vector :(real)list->real^2)
       [(vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1 -
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2;
        (vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2 +
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1]$
       2)]$
   2]$
  2 /
  &2 [sufficient4] by SIMP_TAC [LAMBDA_BETA; DIMINDEX_2; ARITH; VECTOR_2], sufficient5;
  (matrix (frechet_derivative f (at z))$1$1 +
   matrix (frechet_derivative f (at z))$2$2) /
  &2 =
  (vector :(real)list->real^2)
  [frechet_derivative f (at z) ((vector :(real)list->real^2) [&1; &0])$1 +
   (vector :(real)list->real^2)
   [--((vector :(real)list->real^2)
       [(vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1 -
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2;
        (vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2 +
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1]$
       1);
    --((vector :(real)list->real^2)
       [(vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1 -
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2;
        (vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2 +
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1]$
       2)]$
   1;
   frechet_derivative f (at z) ((vector :(real)list->real^2) [&1; &0])$2 +
   (vector :(real)list->real^2)
   [--((vector :(real)list->real^2)
       [(vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1 -
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2;
        (vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2 +
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1]$
       1);
    --((vector :(real)list->real^2)
       [(vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1 -
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2;
        (vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2 +
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1]$
       2)]$
   2]$
  1 /
  &2 /\
  (matrix (frechet_derivative f (at z))$2$1 -
   matrix (frechet_derivative f (at z))$1$2) /
  &2 =
  (vector :(real)list->real^2)
  [frechet_derivative f (at z) ((vector :(real)list->real^2) [&1; &0])$1 +
   (vector :(real)list->real^2)
   [--((vector :(real)list->real^2)
       [(vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1 -
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2;
        (vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2 +
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1]$
       1);
    --((vector :(real)list->real^2)
       [(vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1 -
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2;
        (vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2 +
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1]$
       2)]$
   1;
   frechet_derivative f (at z) ((vector :(real)list->real^2) [&1; &0])$2 +
   (vector :(real)list->real^2)
   [--((vector :(real)list->real^2)
       [(vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1 -
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2;
        (vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2 +
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1]$
       1);
    --((vector :(real)list->real^2)
       [(vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1 -
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2;
        (vector :(real)list->real^2) [&0; &1]$1 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        2 +
        (vector :(real)list->real^2) [&0; &1]$2 *
        frechet_derivative f (at z)
        ((vector :(real)list->real^2) [&0; &1])$
        1]$
       2)]$
   2]$
  2 /
  &2 [sufficient3] by SIMP_TAC [MATRIX_COMPONENT; DIMINDEX_2; ARITH], sufficient4;
  (matrix (frechet_derivative f (at z))$1$1 +
   matrix (frechet_derivative f (at z))$2$2) /
  &2 =
  Re
  (vector
  [Re (frechet_derivative f (at z) (vector [&1; &0])) +
   Re
   (vector
   [--Re
      (vector
      [Re (vector [&0; &1]) *
       Re (frechet_derivative f (at z) (vector [&0; &1])) -
       Im (vector [&0; &1]) *
       Im (frechet_derivative f (at z) (vector [&0; &1]));
       Re (vector [&0; &1]) *
       Im (frechet_derivative f (at z) (vector [&0; &1])) +
       Im (vector [&0; &1]) *
       Re (frechet_derivative f (at z) (vector [&0; &1]))]);
    --Im
      (vector
      [Re (vector [&0; &1]) *
       Re (frechet_derivative f (at z) (vector [&0; &1])) -
       Im (vector [&0; &1]) *
       Im (frechet_derivative f (at z) (vector [&0; &1]));
       Re (vector [&0; &1]) *
       Im (frechet_derivative f (at z) (vector [&0; &1])) +
       Im (vector [&0; &1]) *
       Re (frechet_derivative f (at z) (vector [&0; &1]))])]);
   Im (frechet_derivative f (at z) (vector [&1; &0])) +
   Im
   (vector
   [--Re
      (vector
      [Re (vector [&0; &1]) *
       Re (frechet_derivative f (at z) (vector [&0; &1])) -
       Im (vector [&0; &1]) *
       Im (frechet_derivative f (at z) (vector [&0; &1]));
       Re (vector [&0; &1]) *
       Im (frechet_derivative f (at z) (vector [&0; &1])) +
       Im (vector [&0; &1]) *
       Re (frechet_derivative f (at z) (vector [&0; &1]))]);
    --Im
      (vector
      [Re (vector [&0; &1]) *
       Re (frechet_derivative f (at z) (vector [&0; &1])) -
       Im (vector [&0; &1]) *
       Im (frechet_derivative f (at z) (vector [&0; &1]));
       Re (vector [&0; &1]) *
       Im (frechet_derivative f (at z) (vector [&0; &1])) +
       Im (vector [&0; &1]) *
       Re (frechet_derivative f (at z) (vector [&0; &1]))])])]) /
  &2 /\
  (matrix (frechet_derivative f (at z))$2$1 -
   matrix (frechet_derivative f (at z))$1$2) /
  &2 =
  Im
  (vector
  [Re (frechet_derivative f (at z) (vector [&1; &0])) +
   Re
   (vector
   [--Re
      (vector
      [Re (vector [&0; &1]) *
       Re (frechet_derivative f (at z) (vector [&0; &1])) -
       Im (vector [&0; &1]) *
       Im (frechet_derivative f (at z) (vector [&0; &1]));
       Re (vector [&0; &1]) *
       Im (frechet_derivative f (at z) (vector [&0; &1])) +
       Im (vector [&0; &1]) *
       Re (frechet_derivative f (at z) (vector [&0; &1]))]);
    --Im
      (vector
      [Re (vector [&0; &1]) *
       Re (frechet_derivative f (at z) (vector [&0; &1])) -
       Im (vector [&0; &1]) *
       Im (frechet_derivative f (at z) (vector [&0; &1]));
       Re (vector [&0; &1]) *
       Im (frechet_derivative f (at z) (vector [&0; &1])) +
       Im (vector [&0; &1]) *
       Re (frechet_derivative f (at z) (vector [&0; &1]))])]);
   Im (frechet_derivative f (at z) (vector [&1; &0])) +
   Im
   (vector
   [--Re
      (vector
      [Re (vector [&0; &1]) *
       Re (frechet_derivative f (at z) (vector [&0; &1])) -
       Im (vector [&0; &1]) *
       Im (frechet_derivative f (at z) (vector [&0; &1]));
       Re (vector [&0; &1]) *
       Im (frechet_derivative f (at z) (vector [&0; &1])) +
       Im (vector [&0; &1]) *
       Re (frechet_derivative f (at z) (vector [&0; &1]))]);
    --Im
      (vector
      [Re (vector [&0; &1]) *
       Re (frechet_derivative f (at z) (vector [&0; &1])) -
       Im (vector [&0; &1]) *
       Im (frechet_derivative f (at z) (vector [&0; &1]));
       Re (vector [&0; &1]) *
       Im (frechet_derivative f (at z) (vector [&0; &1])) +
       Im (vector [&0; &1]) *
       Re (frechet_derivative f (at z) (vector [&0; &1]))])])]) /
  &2 [sufficient2] by REWRITE_TAC [RE_DEF; IM_DEF], sufficient3;
  Re
  (complex
   (matrix (frechet_derivative f (at z))$1$1 +
    matrix (frechet_derivative f (at z))$2$2,
    matrix (frechet_derivative f (at z))$2$1 -
    matrix (frechet_derivative f (at z))$1$2) /
   Cx (&2)) =
  Re
  ((frechet_derivative f (at z) (Cx (&1)) -
    ii * frechet_derivative f (at z) ii) /
   Cx (&2)) /\
  Im
  (complex
   (matrix (frechet_derivative f (at z))$1$1 +
    matrix (frechet_derivative f (at z))$2$2,
    matrix (frechet_derivative f (at z))$2$1 -
    matrix (frechet_derivative f (at z))$1$2) /
   Cx (&2)) =
  Im
  ((frechet_derivative f (at z) (Cx (&1)) -
    ii * frechet_derivative f (at z) ii) /
   Cx (&2)) [sufficient] by REWRITE_TAC
    [complex_add;
    complex_sub;
    complex_mul;
    complex_neg;
    RE;
    IM;
    RE_DIV_CX;
    IM_DIV_CX;
    ii;
    CX_DEF;
    complex], sufficient2;
qed by REWRITE_TAC [wirtinger_dz; jacobian; COMPLEX_EQ], sufficient;
|miz}));;

let WIRTINGER_DZ_CONTINUOUS = Miz3_inline.prove
 (`!f:complex->complex s.
        (!h. (\z. frechet_derivative f (at z) h) continuous_on s)
        ==> (\z. wirtinger_dz f z) continuous_on s`,
  ("@binding:100/green.ml:2377:4:WIRTINGER_DZ_CONTINUOUS:0", {miz|forall f s.
    (forall h. (\z. frechet_derivative f (at z) h) continuous_on s)
    ==> (\z. wirtinger_dz f z) continuous_on s
proof
  let f be real^2->real^2;
  let s be real^2->bool;
  assume forall h. (\z. frechet_derivative f (at z) h) continuous_on s [hyp];
  (\z. frechet_derivative f (at z) (Cx (&1))) continuous_on s /\
  (\z. ii * frechet_derivative f (at z) ii) continuous_on s [sufficient4]
  proof
    thus (\z. frechet_derivative f (at z) (Cx (&1))) continuous_on s
    proof
      (\z. frechet_derivative f (at z) (Cx (&1))) continuous_on s [fact2] by SPEC `Cx(&1)`, hyp;
      (\z. frechet_derivative f (at z) (Cx (&1))) continuous_on s
      ==> (\z. frechet_derivative f (at z) (Cx (&1))) continuous_on s [sufficient7] by REWRITE_TAC [];
    qed by MATCH_MP_TAC, sufficient7, fact2;
    thus (\z. ii * frechet_derivative f (at z) ii) continuous_on s
    proof
      (\z. frechet_derivative f (at z) ii) continuous_on s [fact] by SPEC `ii`, hyp;
      (\z. frechet_derivative f (at z) ii) continuous_on s
      ==> (\z. frechet_derivative f (at z) ii) continuous_on s [sufficient6] by REWRITE_TAC [];
      (\z. frechet_derivative f (at z) ii) continuous_on s [sufficient5] by MATCH_MP_TAC, sufficient6, fact;
    qed by MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL, sufficient5;
  end;
  (\z.
       frechet_derivative f (at z) (Cx (&1)) -
       ii * frechet_derivative f (at z) ii) continuous_on
  s [sufficient3] by MATCH_MP_TAC CONTINUOUS_ON_SUB, sufficient4;
  (\z.
       (frechet_derivative f (at z) (Cx (&1)) -
        ii * frechet_derivative f (at z) ii) *
       inv (Cx (&2))) continuous_on
  s [sufficient2] by MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_RMUL, sufficient3;
  (\z.
       (frechet_derivative f (at z) (Cx (&1)) -
        ii * frechet_derivative f (at z) ii) /
       Cx (&2)) continuous_on
  s [sufficient] by REWRITE_TAC [complex_div], sufficient2;
qed by REWRITE_TAC [WIRTINGER_DZ_FRECHET], sufficient;
|miz}));;

let FRECHET_CONTINUOUS_ON_JOINT = Miz3_inline.prove
 (`!f:complex->complex (g:real^P->complex) (h:real^P->complex) s.
        f differentiable_on (:complex) /\
        (!e. (\z. frechet_derivative f (at z) e) continuous_on (:complex)) /\
        g continuous_on s /\
        h continuous_on s
        ==> (\x. frechet_derivative f (at (g x)) (h x)) continuous_on s`,
  ("@binding:100/green.ml:2389:4:FRECHET_CONTINUOUS_ON_JOINT:0", {miz|!(f:real^2->real^2) (g:real^P->real^2) h s. (f differentiable_on (:real^2) /\
(forall e. (\z. frechet_derivative f (at z) e) continuous_on (:real^2)) /\
g continuous_on s /\
h continuous_on s
==> (\x. frechet_derivative f (at (g x)) (h x)) continuous_on s)
proof
  let f be real^2->real^2;
  let g h be real^P->real^2;
  let s be real^P->bool;
  assume f differentiable_on (:real^2) /\
  (forall e. (\z. frechet_derivative f (at z) e) continuous_on (:real^2)) /\
  g continuous_on s /\
  h continuous_on s [hyp];
  forall z. f differentiable at z [fact] by ASM_MESON_TAC [DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV], hyp;
  (\x. frechet_derivative f (at (g x)) (h x)) =
  (\x. wirtinger_dz f (g x) * h x + wirtinger_dbar f (g x) * cnj (h x)) [first]
  proof
    forall x.
        frechet_derivative f (at (g x)) (h x) =
        wirtinger_dz f (g x) * h x + wirtinger_dbar f (g x) * cnj (h x) [sufficient]
    proof
      let x be real^P;
      (f has_derivative frechet_derivative f (at (g x))) (at (g x)) [first2] by ASM_REWRITE_TAC [GSYM FRECHET_DERIVATIVE_WORKS], fact;
      (forall h.
           frechet_derivative f (at (g x)) h =
           wirtinger_dz f (g x) * h + wirtinger_dbar f (g x) * cnj h)
      ==> frechet_derivative f (at (g x)) (h x) =
          wirtinger_dz f (g x) * h x + wirtinger_dbar f (g x) * cnj (h x) [second] by DISCH_THEN (fun th -> REWRITE_TAC [th]), hyp, fact;
      ((f has_derivative frechet_derivative f (at (g x))) (at (g x))
       ==> (forall h.
                frechet_derivative f (at (g x)) h =
                wirtinger_dz f (g x) * h + wirtinger_dbar f (g x) * cnj h))
      ==> frechet_derivative f (at (g x)) (h x) =
          wirtinger_dz f (g x) * h x + wirtinger_dbar f (g x) * cnj (h x) [sufficient2] by ANTS_TAC, hyp, fact, first2, second;
    qed by MP_TAC
      (ISPECL
         [`f:complex->complex`;
         `frechet_derivative (f:complex->complex)
                          (at ((g:real^P->complex) x))`;
         `(g:real^P->complex) x`] FRECHET_WIRTINGER), hyp, fact, sufficient2;
  qed by REWRITE_TAC [FUN_EQ_THM], sufficient;
  (\x. wirtinger_dz f (g x) * h x + wirtinger_dbar f (g x) * cnj (h x)) continuous_on
  s [second2]
  proof
    wirtinger_dz f continuous_on (:real^2) [fact2] by MATCH_MP_TAC (REWRITE_RULE [ETA_AX] WIRTINGER_DZ_CONTINUOUS), hyp;
    wirtinger_dbar f continuous_on (:real^2) [fact3] by MATCH_MP_TAC (REWRITE_RULE [ETA_AX] WIRTINGER_DBAR_CONTINUOUS), hyp;
    (\x. wirtinger_dz f (g x) * h x) continuous_on s /\
    (\x. wirtinger_dbar f (g x) * cnj (h x)) continuous_on s [sufficient3]
    proof
      thus (\x. wirtinger_dz f (g x) * h x) continuous_on s
      proof
        (\x. wirtinger_dz f (g x)) continuous_on s /\ h continuous_on s [sufficient11]
        proof
          thus (\x. wirtinger_dz f (g x)) continuous_on s
          proof
            exists s'. wirtinger_dz f continuous_on s' /\ IMAGE g s SUBSET s' [sufficient15]
            proof
              take (:real^2);
            qed by ASM_REWRITE_TAC [SUBSET_UNIV], hyp, fact, fact2, fact3;
            wirtinger_dz f continuous_on IMAGE g s [sufficient14] by MATCH_MP_TAC CONTINUOUS_ON_SUBSET, sufficient15;
            g continuous_on s /\ wirtinger_dz f continuous_on IMAGE g s [sufficient13] by ASM_REWRITE_TAC [], hyp, fact, fact2, fact3, sufficient14;
            wirtinger_dz f o g continuous_on s [sufficient12] by MATCH_MP_TAC CONTINUOUS_ON_COMPOSE, sufficient13;
          qed by GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF], hyp, fact, fact2, fact3, sufficient12;
          thus h continuous_on s by ASM_REWRITE_TAC [ETA_AX], hyp, fact, fact2, fact3;
        end;
      qed by MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL, sufficient11;
      thus (\x. wirtinger_dbar f (g x) * cnj (h x)) continuous_on s
      proof
        (\x. wirtinger_dbar f (g x)) continuous_on s /\
        (\x. cnj (h x)) continuous_on s [sufficient4]
        proof
          thus (\x. wirtinger_dbar f (g x)) continuous_on s
          proof
            exists s'. wirtinger_dbar f continuous_on s' /\ IMAGE g s SUBSET s' [sufficient10]
            proof
              take (:real^2);
            qed by ASM_REWRITE_TAC [SUBSET_UNIV], hyp, fact, fact2, fact3;
            wirtinger_dbar f continuous_on IMAGE g s [sufficient9] by MATCH_MP_TAC CONTINUOUS_ON_SUBSET, sufficient10;
            g continuous_on s /\ wirtinger_dbar f continuous_on IMAGE g s [sufficient8] by ASM_REWRITE_TAC [], hyp, fact, fact2, fact3, sufficient9;
            wirtinger_dbar f o g continuous_on s [sufficient7] by MATCH_MP_TAC CONTINUOUS_ON_COMPOSE, sufficient8;
          qed by GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF], hyp, fact, fact2, fact3, sufficient7;
          thus (\x. cnj (h x)) continuous_on s
          proof
            h continuous_on s /\ cnj continuous_on IMAGE h s [sufficient6] by ASM_REWRITE_TAC [ETA_AX; CONTINUOUS_ON_CNJ], hyp, fact, fact2, fact3;
            cnj o h continuous_on s [sufficient5] by MATCH_MP_TAC CONTINUOUS_ON_COMPOSE, sufficient6;
          qed by GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF], hyp, fact, fact2, fact3, sufficient5;
        end;
      qed by MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL, sufficient4;
    end;
  qed by MATCH_MP_TAC CONTINUOUS_ON_ADD, sufficient3;
qed by SUBGOAL_THEN
  `(\x:real^P. frechet_derivative (f:complex->complex)
          (at ((g:real^P->complex) x)) ((h:real^P->complex) x)) =
     (\x. wirtinger_dz f (g x) * h x + wirtinger_dbar f (g x) * cnj(h x))`
  SUBST1_TAC, hyp, fact, first, second2;
|miz}));;

let CONTINUOUS_ON_CEXP_SNDCART = Miz3_inline.prove
 (`!s. (\z:real^(1,1)finite_sum.
          cexp(ii * Cx(drop(sndcart z)))) continuous_on s`,
  ("@binding:100/green.ml:2441:4:CONTINUOUS_ON_CEXP_SNDCART:0", {miz|!(s:real^(1,1)finite_sum->bool). ((\z. cexp (ii * Cx (drop (sndcart z)))) continuous_on s)
proof
  let s be real^(1,1)finite_sum->bool;
  (linear :(real^(1,1)finite_sum->real^1)->bool) sndcart [sufficient6] by REWRITE_TAC [LINEAR_SNDCART];
  sndcart continuous_on s [sufficient5] by MATCH_MP_TAC LINEAR_CONTINUOUS_ON, sufficient6;
  (\z. Cx (drop (sndcart z))) continuous_on s [sufficient4] by MATCH_MP_TAC CONTINUOUS_ON_CX_DROP, sufficient5;
  (\z. ii * Cx (drop (sndcart z))) continuous_on s [sufficient3] by MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL, sufficient4;
  (\z. ii * Cx (drop (sndcart z))) continuous_on s /\
  cexp continuous_on IMAGE (\z. ii * Cx (drop (sndcart z))) s [sufficient2] by REWRITE_TAC [CONTINUOUS_ON_CEXP], sufficient3;
  cexp o (\z. ii * Cx (drop (sndcart z))) continuous_on s [sufficient] by MATCH_MP_TAC CONTINUOUS_ON_COMPOSE, sufficient2;
qed by GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF], sufficient;
|miz}));;

let CONTINUOUS_ON_POLAR_PASTECART = Miz3_inline.prove
 (`!w:complex s.
     (\z:real^(1,1)finite_sum.
        w + Cx(drop(fstcart z)) * cexp(ii * Cx(drop(sndcart z))))
     continuous_on s`,
  ("@binding:100/green.ml:2451:4:CONTINUOUS_ON_POLAR_PASTECART:0", {miz|forall w s.
    (\z. w + Cx (drop (fstcart z)) * cexp (ii * Cx (drop (sndcart z)))) continuous_on
    s
proof
  let w be real^2;
  let s be real^(1,1)finite_sum->bool;
  (\z. w) continuous_on s /\
  (\z. Cx (drop (fstcart z)) * cexp (ii * Cx (drop (sndcart z)))) continuous_on
  s [sufficient]
  proof
    thus (\z. w) continuous_on s by REWRITE_TAC [CONTINUOUS_ON_CONST];
    thus (\z. Cx (drop (fstcart z)) * cexp (ii * Cx (drop (sndcart z)))) continuous_on
    s
    proof
      (\z. Cx (drop (fstcart z))) continuous_on s /\
      (\z. cexp (ii * Cx (drop (sndcart z)))) continuous_on s [sufficient2]
      proof
        thus (\z. Cx (drop (fstcart z))) continuous_on s
        proof
          (linear :(real^(1,1)finite_sum->real^1)->bool) fstcart [sufficient4] by REWRITE_TAC [LINEAR_FSTCART];
          fstcart continuous_on s [sufficient3] by MATCH_MP_TAC LINEAR_CONTINUOUS_ON, sufficient4;
        qed by MATCH_MP_TAC CONTINUOUS_ON_CX_DROP, sufficient3;
        thus (\z. cexp (ii * Cx (drop (sndcart z)))) continuous_on s by REWRITE_TAC [CONTINUOUS_ON_CEXP_SNDCART];
      end;
    qed by MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL, sufficient2;
  end;
qed by MATCH_MP_TAC CONTINUOUS_ON_ADD, sufficient;
|miz}));;

let FRECHET_DERIVATIVE_ZERO_OUTSIDE = Miz3_inline.prove
 (`!f:real^M->real^N z h R.
    f differentiable_on (:real^M) /\
    (!y. R < norm y ==> f y = vec 0) /\
    R < norm z
    ==> frechet_derivative f (at z) h = vec 0`,
  ("@binding:100/green.ml:2463:4:FRECHET_DERIVATIVE_ZERO_OUTSIDE:0", {miz|!(f:real^M->real^N) z h R. (f differentiable_on (:real^M) /\
(forall y. R < norm y ==> f y = vec 0) /\
R < norm z
==> frechet_derivative f (at z) h = vec 0)
proof
  let f be real^M->real^N;
  let z h be real^M;
  let R be real;
  assume f differentiable_on (:real^M) /\
  (forall y. R < norm y ==> f y = vec 0) /\
  R < norm z [hyp];
  f differentiable_on (:real^M) [part] by MESON_TAC, hyp;
  forall y. R < norm y ==> f y = vec 0 [part2] by MESON_TAC, hyp;
  R < norm z [part3] by MESON_TAC, hyp;
  (f has_derivative (\h. vec 0)) (at z) [fact]
  proof
    &0 < (norm z - R) / &2 /\
    (forall x'. dist (x',z) < (norm z - R) / &2 ==> vec 0 = f x') [first]
    proof
      thus &0 < (norm z - R) / &2 by ASM_REAL_ARITH_TAC, part3;
      thus forall x'. dist (x',z) < (norm z - R) / &2 ==> vec 0 = f x'
      proof
        now [sufficient4]
          let y be real^M;
          thus dist (y,z) < (norm z - R) / &2 ==> vec 0 = f y
          proof
            norm (y - z) < (norm z - R) / &2 ==> vec 0 = f y [sufficient5]
            proof
              assume norm (y - z) < (norm z - R) / &2 [hyp2];
              norm z <= norm y + norm (z - y) ==> R < norm y [sufficient8] by (REWRITE_TAC [NORM_SUB] THEN ASM_REAL_ARITH_TAC), part, part3, hyp2;
              R < norm y [sufficient7] by MP_TAC
                (ISPECL [`z:real^M`; `y:real^M`] NORM_TRIANGLE_SUB), part, part3, hyp2, sufficient8;
              f y = vec 0 [sufficient6] by FIRST_X_ASSUM MATCH_MP_TAC, part, part2, part3, hyp2, sufficient7;
            qed by CONV_TAC SYM_CONV, part, part2, part3, hyp2, sufficient6;
          qed by REWRITE_TAC [dist], sufficient5;
        end;
      qed by X_GEN_TAC `y:real^M`, part, part2, part3, sufficient4;
    end;
    (f has_derivative (\h. vec 0)) (at z)
    ==> (f has_derivative (\h. vec 0)) (at z) [second] by REWRITE_TAC [];
    (&0 < (norm z - R) / &2 /\
     (forall x'. dist (x',z) < (norm z - R) / &2 ==> vec 0 = f x')
     ==> (f has_derivative (\h. vec 0)) (at z))
    ==> (f has_derivative (\h. vec 0)) (at z) [sufficient3] by ANTS_TAC, part, part2, part3, first, second;
    (&0 < (norm z - R) / &2 /\
     (forall x'.
          dist (x',z) < (norm z - R) / &2
          ==> (\y. (vec 0 :real^N)) x' = f x') /\
     ((\y. (vec 0 :real^N)) has_derivative (\h. (vec 0 :real^N))) (at z)
     ==> (f has_derivative (\h. (vec 0 :real^N))) (at z))
    ==> (f has_derivative (\h. (vec 0 :real^N))) (at z) [sufficient2] by REWRITE_TAC [HAS_DERIVATIVE_CONST], sufficient3;
  qed by MP_TAC
    (ISPECL
       [`\y:real^M. vec 0:real^N`;
       `\h:real^M. vec 0:real^N`;
       `f:real^M->real^N`;
       `z:real^M`;
       `(norm(z:real^M) - R) / &2`] HAS_DERIVATIVE_TRANSFORM_AT), part, part2, part3, sufficient2;
  (\h. vec 0) = frechet_derivative f (at z) [fact2] by MATCH_MP FRECHET_DERIVATIVE_AT, fact;
  (\h. vec 0) = frechet_derivative f (at z)
  ==> frechet_derivative f (at z) h = vec 0 [sufficient] by DISCH_THEN (fun th -> REWRITE_TAC [GSYM th]), part, part2, part3;
qed by MATCH_MP_TAC, sufficient, fact2;
|miz}));;

let ZERO_OUTSIDE_SUPPORT_BALL = Miz3_inline.prove
 (`!f:real^M->real^N R.
    (!x. x IN support (+) f (:real^M) ==> norm x <= R)
    ==> (!y. R < norm y ==> f y = vec 0)`,
  ("@binding:100/green.ml:2488:4:ZERO_OUTSIDE_SUPPORT_BALL:0", {miz|!(f:real^M->real^N) R. ((forall x. x IN support (+) f (:real^M) ==> norm x <= R)
==> (forall y. R < norm y ==> f y = vec 0))
proof
  let f be real^M->real^N;
  let R be real;
  assume forall x. x IN support (+) f (:real^M) ==> norm x <= R [hyp];
  let y be real^M;
  assume R < norm y [hyp2];
  ~(f y = vec 0) ==> false [sufficient]
  proof
    assume ~(f y = vec 0) [hyp3];
    y IN support (+) f (:real^M) [first] by (REWRITE_TAC [IN_SUPPORT; IN_UNIV; NEUTRAL_VECTOR_ADD] THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3;
    y IN support (+) f (:real^M) ==> false [second] by (DISCH_THEN (fun th -> FIRST_ASSUM ((o) MP_TAC (C MATCH_MP th))) THEN ASM_REAL_ARITH_TAC), hyp, hyp2, hyp3;
  qed by SUBGOAL_THEN `y IN support (+) (f:real^M->real^N) (:real^M)`
    MP_TAC, hyp, hyp2, hyp3, first, second;
qed by MATCH_MP_TAC (TAUT `(~p ==> F) ==> p`), sufficient;
|miz}));;

let POLAR_POINT_NORM_BOUND = Miz3_inline.prove
 (`!w:complex r:real^1 t:real^1 R.
    R + norm w + &1 <= drop r
    ==> R < norm(w + Cx(drop r) * cexp(ii * Cx(drop t)))`,
  ("@binding:100/green.ml:2500:4:POLAR_POINT_NORM_BOUND:0", {miz|forall w r t R.
    R + norm w + &1 <= drop r
    ==> R < norm (w + Cx (drop r) * cexp (ii * Cx (drop t)))
proof
  let w be real^2;
  let r t be real^1;
  let R be real;
  assume R + norm w + &1 <= drop r [hyp];
  abs (drop r) <=
  norm (w + Cx (drop r) * cexp (ii * Cx (drop t))) + norm w
  ==> R < norm (w + Cx (drop r) * cexp (ii * Cx (drop t))) [sufficient3] by (MP_TAC (ISPEC `w:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC), hyp;
  norm (Cx (drop r) * cexp (ii * Cx (drop t))) <=
  norm (w + Cx (drop r) * cexp (ii * Cx (drop t))) + norm w
  ==> R < norm (w + Cx (drop r) * cexp (ii * Cx (drop t))) [sufficient2] by REWRITE_TAC [COMPLEX_NORM_MUL; NORM_CEXP_II; COMPLEX_NORM_CX; REAL_MUL_RID], sufficient3;
  norm (Cx (drop r) * cexp (ii * Cx (drop t))) <=
  norm (w + Cx (drop r) * cexp (ii * Cx (drop t))) +
  norm
  (Cx (drop r) * cexp (ii * Cx (drop t)) -
   (w + Cx (drop r) * cexp (ii * Cx (drop t))))
  ==> R < norm (w + Cx (drop r) * cexp (ii * Cx (drop t))) [sufficient] by REWRITE_TAC [COMPLEX_RING `x - (w + x):complex = --w`; NORM_NEG], sufficient2;
qed by MP_TAC
  (ISPECL
     [`Cx(drop(r:real^1)) * cexp(ii * Cx(drop(t:real^1)))`;
     `w + Cx(drop(r:real^1)) * cexp(ii * Cx(drop(t:real^1)))`]
     NORM_TRIANGLE_SUB), hyp, sufficient;
|miz}));;

let POLAR_FUBINI_SWAP = Miz3_inline.prove
 (`!f:complex->complex w.
     f continuous_on (:complex) /\
     f differentiable_on (:complex) /\
     (!h. (\z. frechet_derivative f (at z) h) continuous_on (:complex)) /\
     bounded (support (+) f (:complex))
     ==>
     integral {r:real^1 | &0 <= drop r}
       (\r. integral (interval[vec 0, lift(&2 * pi)])
              (\t. frechet_derivative f
                     (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                     (cexp(ii * Cx(drop t))))) =
     integral (interval[vec 0, lift(&2 * pi)])
       (\t. integral {r:real^1 | &0 <= drop r}
              (\r. frechet_derivative f
                     (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                     (cexp(ii * Cx(drop t)))))`,
  ("@binding:100/green.ml:2513:4:POLAR_FUBINI_SWAP:0", {miz|!f w. (f continuous_on (:real^2) /\
f differentiable_on (:real^2) /\
(forall h. (\z. frechet_derivative f (at z) h) continuous_on (:real^2)) /\
bounded (support (+) f (:real^2))
==> integral {r | &0 <= drop r}
    (\r.
         integral (interval [vec 0,lift (&2 * pi)])
         (\t.
              frechet_derivative f
              (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
              (cexp (ii * Cx (drop t))))) =
    integral (interval [vec 0,lift (&2 * pi)])
    (\t.
         integral {r | &0 <= drop r}
         (\r.
              frechet_derivative f
              (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
              (cexp (ii * Cx (drop t))))))
proof
  let f be real^2->real^2;
  let w be real^2;
  assume f continuous_on (:real^2) /\
  f differentiable_on (:real^2) /\
  (forall h. (\z. frechet_derivative f (at z) h) continuous_on (:real^2)) /\
  bounded (support (+) f (:real^2)) [hyp];
  f continuous_on (:real^2) [part] by MESON_TAC, hyp;
  f differentiable_on (:real^2) [part2] by MESON_TAC, hyp;
  forall h. (\z. frechet_derivative f (at z) h) continuous_on (:real^2) [part3] by MESON_TAC, hyp;
  bounded (support (+) f (:real^2)) [part4] by MESON_TAC, hyp;
  now [sufficient2]
    let R be real;
    assume &0 < R [hyp2];
    assume forall x. x IN support (+) f (:real^2) ==> norm x <= R [hyp3];
    thus integral {r | &0 <= drop r}
    (\r.
         integral (interval [vec 0,lift (&2 * pi)])
         (\t.
              frechet_derivative f
              (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
              (cexp (ii * Cx (drop t))))) =
    integral (interval [vec 0,lift (&2 * pi)])
    (\t.
         integral {r | &0 <= drop r}
         (\r.
              frechet_derivative f
              (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
              (cexp (ii * Cx (drop t)))))
    proof
      set B = R + norm w + &1 [definition];
      R + norm w + &1 = B [fold] by SYM, definition;
      &0 < B [fact]
      proof
        &0 < R + norm w + &1 [sufficient33] by (MP_TAC (ISPEC `w:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC), part, part2, part3, hyp2, hyp3, fold;
      qed by EXPAND_TAC "B", part, part2, part3, hyp2, hyp3, fold, sufficient33;
      (forall y. R < norm y ==> f y = vec 0)
      ==> integral {r | &0 <= drop r}
          (\r.
               integral (interval [vec 0,lift (&2 * pi)])
               (\t.
                    frechet_derivative f
                    (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                    (cexp (ii * Cx (drop t))))) =
          integral (interval [vec 0,lift (&2 * pi)])
          (\t.
               integral {r | &0 <= drop r}
               (\r.
                    frechet_derivative f
                    (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                    (cexp (ii * Cx (drop t))))) [sufficient4]
      proof
        assume forall y. R < norm y ==> f y = vec 0 [hyp4];
        forall r t.
            B < drop r
            ==> frechet_derivative f
                (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                (cexp (ii * Cx (drop t))) =
                vec 0 [fact2]
        proof
          let r t be real^1;
          assume B < drop r [hyp5];
          R + norm w + &1 <= drop r [sufficient32] by ASM_REAL_ARITH_TAC, part, part2, part3, hyp2, hyp3, fold, fact, hyp4, hyp5;
          R < norm (w + Cx (drop r) * cexp (ii * Cx (drop t))) [sufficient31] by MATCH_MP_TAC POLAR_POINT_NORM_BOUND, sufficient32;
          f differentiable_on (:real^2) /\
          (forall y. R < norm y ==> f y = vec 0) /\
          R < norm (w + Cx (drop r) * cexp (ii * Cx (drop t))) [sufficient30] by ASM_REWRITE_TAC [], part, part2, part3, hyp2, hyp3, fold, fact, hyp4, hyp5, sufficient31;
          exists R.
              f differentiable_on (:real^2) /\
              (forall y. R < norm y ==> f y = vec 0) /\
              R < norm (w + Cx (drop r) * cexp (ii * Cx (drop t))) [sufficient29] by EXISTS_TAC `R:real`, part, part2, part3, hyp2, hyp3, fold, fact, hyp4, hyp5, sufficient30;
        qed by MATCH_MP_TAC FRECHET_DERIVATIVE_ZERO_OUTSIDE, sufficient29;
        integral {r | &0 <= drop r}
        (\r.
             integral (interval [vec 0,lift (&2 * pi)])
             (\t.
                  frechet_derivative f
                  (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                  (cexp (ii * Cx (drop t))))) =
        integral (interval [vec 0,lift B])
        (\r.
             integral (interval [vec 0,lift (&2 * pi)])
             (\t.
                  frechet_derivative f
                  (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                  (cexp (ii * Cx (drop t))))) [first]
        proof
          now [sufficient8]
            let r be real^1;
            thus (if r IN {r | &0 <= drop r}
             then integral (interval [vec 0,lift (&2 * pi)])
                  (\t.
                       frechet_derivative f
                       (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                       (cexp (ii * Cx (drop t))))
             else vec 0) =
            (if r IN interval [vec 0,lift B]
             then integral (interval [vec 0,lift (&2 * pi)])
                  (\t.
                       frechet_derivative f
                       (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                       (cexp (ii * Cx (drop t))))
             else vec 0)
            proof
              (if &0 <= drop r
               then integral (interval [vec 0,lift (&2 * pi)])
                    (\t.
                         frechet_derivative f
                         (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                         (cexp (ii * Cx (drop t))))
               else vec 0) =
              (if &0 <= drop r /\ drop r <= B
               then integral (interval [vec 0,lift (&2 * pi)])
                    (\t.
                         frechet_derivative f
                         (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                         (cexp (ii * Cx (drop t))))
               else vec 0) [sufficient9]
              proof
                cases;
                suppose &0 <= drop r [case_hyp];
                  integral (interval [vec 0,lift (&2 * pi)])
                  (\t.
                       frechet_derivative f
                       (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                       (cexp (ii * Cx (drop t)))) =
                  (if drop r <= B
                   then integral (interval [vec 0,lift (&2 * pi)])
                        (\t.
                             frechet_derivative f
                             (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                             (cexp (ii * Cx (drop t))))
                   else vec 0) [sufficient10]
                  proof
                    cases;
                    suppose drop r <= B [case_hyp2];
                    qed by ASM_REWRITE_TAC [], part, part2, part3, hyp2, hyp3, fold, fact, hyp4, fact2, case_hyp, case_hyp2;
                    suppose ~(drop r <= B) [case_hyp3];
                      forall t.
                          frechet_derivative f
                          (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                          (cexp (ii * Cx (drop t))) =
                          vec 0 [sufficient12]
                      proof
                        let t be real^1;
                        B < drop r [sufficient13] by ASM_REAL_ARITH_TAC, part, part2, part3, hyp2, hyp3, fold, fact, hyp4, case_hyp, case_hyp3;
                      qed by FIRST_X_ASSUM MATCH_MP_TAC, part, part2, part3, hyp2, hyp3, fold, fact, hyp4, fact2, case_hyp, case_hyp3, sufficient13;
                      integral (interval [vec 0,lift (&2 * pi)])
                      (\t.
                           frechet_derivative f
                           (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                           (cexp (ii * Cx (drop t)))) =
                      vec 0 [sufficient11] by SUBGOAL_THEN
                        `!t:real^1.
                            frechet_derivative (f:complex->complex)
                              (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                              (cexp(ii * Cx(drop t))) = vec 0`
                        (fun th -> REWRITE_TAC [th; INTEGRAL_0]), part, part2, part3, hyp2, hyp3, fold, fact, hyp4, fact2, case_hyp, case_hyp3, sufficient12;
                    qed by ASM_REWRITE_TAC [], part, part2, part3, hyp2, hyp3, fold, fact, hyp4, fact2, case_hyp, case_hyp3, sufficient11;
                  end;
                qed by ASM_REWRITE_TAC [], part, part2, part3, hyp2, hyp3, fold, fact, hyp4, fact2, case_hyp, sufficient10;
                suppose ~(&0 <= drop r) [case_hyp4];
                qed by ASM_REWRITE_TAC [], part, part2, part3, hyp2, hyp3, fold, fact, hyp4, fact2, case_hyp4;
              end;
            qed by REWRITE_TAC [IN_ELIM_THM; IN_INTERVAL_1; DROP_VEC; LIFT_DROP], sufficient9;
          end;
          forall x.
              (if x IN {r | &0 <= drop r}
               then integral (interval [vec 0,lift (&2 * pi)])
                    (\t.
                         frechet_derivative f
                         (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                         (cexp (ii * Cx (drop t))))
               else vec 0) =
              (if x IN interval [vec 0,lift B]
               then integral (interval [vec 0,lift (&2 * pi)])
                    (\t.
                         frechet_derivative f
                         (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                         (cexp (ii * Cx (drop t))))
               else vec 0) [sufficient7] by X_GEN_TAC `r:real^1`, part, part2, part3, hyp2, hyp3, fold, fact, hyp4, fact2, sufficient8;
          (\x.
               if x IN {r | &0 <= drop r}
               then (\r.
                         integral (interval [vec 0,lift (&2 * pi)])
                         (\t.
                              frechet_derivative f
                              (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                              (cexp (ii * Cx (drop t)))))
                    x
               else vec 0) =
          (\x.
               if x IN interval [vec 0,lift B]
               then (\r.
                         integral (interval [vec 0,lift (&2 * pi)])
                         (\t.
                              frechet_derivative f
                              (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                              (cexp (ii * Cx (drop t)))))
                    x
               else vec 0) [sufficient6] by REWRITE_TAC [FUN_EQ_THM], sufficient7;
          integral (:real^1)
          (\x.
               if x IN {r | &0 <= drop r}
               then (\r.
                         integral (interval [vec 0,lift (&2 * pi)])
                         (\t.
                              frechet_derivative f
                              (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                              (cexp (ii * Cx (drop t)))))
                    x
               else vec 0) =
          integral (:real^1)
          (\x.
               if x IN interval [vec 0,lift B]
               then (\r.
                         integral (interval [vec 0,lift (&2 * pi)])
                         (\t.
                              frechet_derivative f
                              (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                              (cexp (ii * Cx (drop t)))))
                    x
               else vec 0) [sufficient5] by AP_TERM_TAC, sufficient6;
        qed by ONCE_REWRITE_TAC [GSYM INTEGRAL_RESTRICT_UNIV], sufficient5;
        integral (interval [vec 0,lift B])
        (\r.
             integral (interval [vec 0,lift (&2 * pi)])
             (\t.
                  frechet_derivative f
                  (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                  (cexp (ii * Cx (drop t))))) =
        integral (interval [vec 0,lift (&2 * pi)])
        (\t.
             integral {r | &0 <= drop r}
             (\r.
                  frechet_derivative f
                  (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                  (cexp (ii * Cx (drop t))))) [second]
        proof
          integral (interval [vec 0,lift (&2 * pi)])
          (\t.
               integral {r | &0 <= drop r}
               (\r.
                    frechet_derivative f
                    (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                    (cexp (ii * Cx (drop t))))) =
          integral (interval [vec 0,lift (&2 * pi)])
          (\t.
               integral (interval [vec 0,lift B])
               (\r.
                    frechet_derivative f
                    (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                    (cexp (ii * Cx (drop t))))) [first2]
          proof
            now [sufficient16]
              let t be real^1;
              thus integral {r | &0 <= drop r}
              (\r.
                   frechet_derivative f
                   (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                   (cexp (ii * Cx (drop t)))) =
              integral (interval [vec 0,lift B])
              (\r.
                   frechet_derivative f
                   (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                   (cexp (ii * Cx (drop t))))
              proof
                now [sufficient20]
                  let r be real^1;
                  thus (if r IN {r | &0 <= drop r}
                   then frechet_derivative f
                        (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                        (cexp (ii * Cx (drop t)))
                   else vec 0) =
                  (if r IN interval [vec 0,lift B]
                   then frechet_derivative f
                        (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                        (cexp (ii * Cx (drop t)))
                   else vec 0)
                  proof
                    (if &0 <= drop r
                     then frechet_derivative f
                          (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                          (cexp (ii * Cx (drop t)))
                     else vec 0) =
                    (if &0 <= drop r /\ drop r <= B
                     then frechet_derivative f
                          (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                          (cexp (ii * Cx (drop t)))
                     else vec 0) [sufficient21]
                    proof
                      cases;
                      suppose &0 <= drop r [case_hyp5];
                        frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                        (cexp (ii * Cx (drop t))) =
                        (if drop r <= B
                         then frechet_derivative f
                              (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                              (cexp (ii * Cx (drop t)))
                         else vec 0) [sufficient22]
                        proof
                          cases;
                          suppose drop r <= B [case_hyp6];
                          qed by ASM_REWRITE_TAC [], part, part2, part3, hyp2, hyp3, fold, fact, hyp4, fact2, case_hyp5, case_hyp6;
                          suppose ~(drop r <= B) [case_hyp7];
                            B < drop r [sufficient24] by ASM_REAL_ARITH_TAC, part, part2, part3, hyp2, hyp3, fold, fact, hyp4, case_hyp5, case_hyp7;
                            frechet_derivative f (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                            (cexp (ii * Cx (drop t))) =
                            vec 0 [sufficient23] by FIRST_X_ASSUM MATCH_MP_TAC, part, part2, part3, hyp2, hyp3, fold, fact, hyp4, fact2, case_hyp5, case_hyp7, sufficient24;
                          qed by ASM_REWRITE_TAC [], part, part2, part3, hyp2, hyp3, fold, fact, hyp4, fact2, case_hyp5, case_hyp7, sufficient23;
                        end;
                      qed by ASM_REWRITE_TAC [], part, part2, part3, hyp2, hyp3, fold, fact, hyp4, fact2, case_hyp5, sufficient22;
                      suppose ~(&0 <= drop r) [case_hyp8];
                      qed by ASM_REWRITE_TAC [], part, part2, part3, hyp2, hyp3, fold, fact, hyp4, fact2, case_hyp8;
                    end;
                  qed by REWRITE_TAC [IN_ELIM_THM; IN_INTERVAL_1; DROP_VEC; LIFT_DROP], sufficient21;
                end;
                forall x.
                    (if x IN {r | &0 <= drop r}
                     then frechet_derivative f
                          (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                          (cexp (ii * Cx (drop t)))
                     else vec 0) =
                    (if x IN interval [vec 0,lift B]
                     then frechet_derivative f
                          (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                          (cexp (ii * Cx (drop t)))
                     else vec 0) [sufficient19] by X_GEN_TAC `r:real^1`, part, part2, part3, hyp2, hyp3, fold, fact, hyp4, fact2, sufficient20;
                (\x.
                     if x IN {r | &0 <= drop r}
                     then (\r.
                               frechet_derivative f
                               (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                               (cexp (ii * Cx (drop t))))
                          x
                     else vec 0) =
                (\x.
                     if x IN interval [vec 0,lift B]
                     then (\r.
                               frechet_derivative f
                               (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                               (cexp (ii * Cx (drop t))))
                          x
                     else vec 0) [sufficient18] by REWRITE_TAC [FUN_EQ_THM], sufficient19;
                integral (:real^1)
                (\x.
                     if x IN {r | &0 <= drop r}
                     then (\r.
                               frechet_derivative f
                               (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                               (cexp (ii * Cx (drop t))))
                          x
                     else vec 0) =
                integral (:real^1)
                (\x.
                     if x IN interval [vec 0,lift B]
                     then (\r.
                               frechet_derivative f
                               (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                               (cexp (ii * Cx (drop t))))
                          x
                     else vec 0) [sufficient17] by AP_TERM_TAC, sufficient18;
              qed by ONCE_REWRITE_TAC [GSYM INTEGRAL_RESTRICT_UNIV], sufficient17;
            end;
            forall x.
                integral {r | &0 <= drop r}
                (\r.
                     frechet_derivative f
                     (at (w + Cx (drop r) * cexp (ii * Cx (drop x))))
                     (cexp (ii * Cx (drop x)))) =
                integral (interval [vec 0,lift B])
                (\r.
                     frechet_derivative f
                     (at (w + Cx (drop r) * cexp (ii * Cx (drop x))))
                     (cexp (ii * Cx (drop x)))) [sufficient15] by X_GEN_TAC `t:real^1`, part, part2, part3, hyp2, hyp3, fold, fact, hyp4, fact2, sufficient16;
            (\t.
                 integral {r | &0 <= drop r}
                 (\r.
                      frechet_derivative f
                      (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                      (cexp (ii * Cx (drop t))))) =
            (\t.
                 integral (interval [vec 0,lift B])
                 (\r.
                      frechet_derivative f
                      (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                      (cexp (ii * Cx (drop t))))) [sufficient14] by REWRITE_TAC [FUN_EQ_THM], sufficient15;
          qed by AP_TERM_TAC, sufficient14;
          integral (interval [vec 0,lift B])
          (\r.
               integral (interval [vec 0,lift (&2 * pi)])
               (\t.
                    frechet_derivative f
                    (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                    (cexp (ii * Cx (drop t))))) =
          integral (interval [vec 0,lift (&2 * pi)])
          (\t.
               integral (interval [vec 0,lift B])
               (\r.
                    frechet_derivative f
                    (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                    (cexp (ii * Cx (drop t))))) [second2]
          proof
            (f differentiable_on (:real^2) /\
            (forall e. (\z. frechet_derivative f (at z) e) continuous_on (:real^2)) /\
            (\z. w + Cx (drop (fstcart z)) * cexp (ii * Cx (drop (sndcart z)))) continuous_on
            interval
            [pastecart (vec 0) (vec 0),pastecart (lift B) (lift (&2 * pi))] /\
            (\z. cexp (ii * Cx (drop (sndcart z)))) continuous_on
            interval
            [pastecart (vec 0) (vec 0),pastecart (lift B) (lift (&2 * pi))]) [sufficient28] by ASM_REWRITE_TAC [CONTINUOUS_ON_POLAR_PASTECART; CONTINUOUS_ON_CEXP_SNDCART], part, part2, part3, hyp2, hyp3, fold, fact, hyp4, fact2;
            ((\z.
                 frechet_derivative f
                 (at
                 (w + Cx (drop (fstcart z)) * cexp (ii * Cx (drop (sndcart z)))))
                 (cexp (ii * Cx (drop (sndcart z))))) continuous_on
            interval
            [pastecart (vec 0) (vec 0),pastecart (lift B) (lift (&2 * pi))]) [sufficient27] by MATCH_MP_TAC FRECHET_CONTINUOUS_ON_JOINT, sufficient28;
            ((\z.
                  frechet_derivative f
                  (at
                  (w + Cx (drop (fstcart z)) * cexp (ii * Cx (drop (sndcart z)))))
                  (cexp (ii * Cx (drop (sndcart z))))) continuous_on
             interval
             [pastecart (vec 0) (vec 0),pastecart (lift B) (lift (&2 * pi))]
             ==> integral (interval [vec 0,lift B])
                 (\x.
                      integral (interval [vec 0,lift (&2 * pi)])
                      (\t.
                           frechet_derivative f
                           (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                           (cexp (ii * Cx (drop t))))) =
                 integral (interval [vec 0,lift (&2 * pi)])
                 (\y.
                      integral (interval [vec 0,lift B])
                      (\x.
                           frechet_derivative f
                           (at (w + Cx (drop x) * cexp (ii * Cx (drop y))))
                           (cexp (ii * Cx (drop y))))))
            ==> integral (interval [vec 0,lift B])
                (\r.
                     integral (interval [vec 0,lift (&2 * pi)])
                     (\t.
                          frechet_derivative f
                          (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                          (cexp (ii * Cx (drop t))))) =
                integral (interval [vec 0,lift (&2 * pi)])
                (\t.
                     integral (interval [vec 0,lift B])
                     (\r.
                          frechet_derivative f
                          (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                          (cexp (ii * Cx (drop t))))) [sufficient26] by DISCH_THEN MATCH_MP_TAC, part, part2, part3, hyp2, hyp3, fold, fact, hyp4, fact2, sufficient27;
            ((\z.
                  (\r t.
                       frechet_derivative f
                       (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                       (cexp (ii * Cx (drop t))))
                  (fstcart z)
                  (sndcart z)) continuous_on
             interval
             [pastecart (vec 0) (vec 0),pastecart (lift B) (lift (&2 * pi))]
             ==> integral (interval [vec 0,lift B])
                 (\x.
                      integral (interval [vec 0,lift (&2 * pi)])
                      ((\r t.
                            frechet_derivative f
                            (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                            (cexp (ii * Cx (drop t))))
                      x)) =
                 integral (interval [vec 0,lift (&2 * pi)])
                 (\y.
                      integral (interval [vec 0,lift B])
                      (\x.
                           (\r t.
                                frechet_derivative f
                                (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                                (cexp (ii * Cx (drop t))))
                           x
                           y)))
            ==> integral (interval [vec 0,lift B])
                (\r.
                     integral (interval [vec 0,lift (&2 * pi)])
                     (\t.
                          frechet_derivative f
                          (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                          (cexp (ii * Cx (drop t))))) =
                integral (interval [vec 0,lift (&2 * pi)])
                (\t.
                     integral (interval [vec 0,lift B])
                     (\r.
                          frechet_derivative f
                          (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                          (cexp (ii * Cx (drop t))))) [sufficient25] by REWRITE_TAC [], sufficient26;
          qed by MP_TAC
            (ISPECL
               [`\r:real^1 t:real^1. frechet_derivative (f:complex->complex)
                 (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                 (cexp(ii * Cx(drop t)))`;
               `vec 0:real^1`;
               `lift B:real^1`;
               `vec 0:real^1`;
               `lift(&2 * pi):real^1`] INTEGRAL_SWAP_CONTINUOUS), part, part2, part3, hyp2, hyp3, fold, fact, hyp4, fact2, sufficient25;
        qed by SUBGOAL_THEN
          `integral (interval[vec 0, lift(&2 * pi)])
               (\t. integral {r:real^1 | &0 <= drop r}
                      (\r. frechet_derivative (f:complex->complex)
                             (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                             (cexp(ii * Cx(drop t))))) =
             integral (interval[vec 0, lift(&2 * pi)])
               (\t. integral (interval[vec 0:real^1, lift B])
                      (\r. frechet_derivative f
                             (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                             (cexp(ii * Cx(drop t)))))`
          SUBST1_TAC, part, part2, part3, hyp2, hyp3, fold, fact, hyp4, fact2, first2, second2;
      qed by SUBGOAL_THEN
        `integral {r:real^1 | &0 <= drop r}
             (\r. integral (interval[vec 0, lift(&2 * pi)])
                    (\t. frechet_derivative (f:complex->complex)
                           (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                           (cexp(ii * Cx(drop t))))) =
           integral (interval[vec 0:real^1, lift B])
             (\r. integral (interval[vec 0, lift(&2 * pi)])
                    (\t. frechet_derivative f
                           (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                           (cexp(ii * Cx(drop t)))))`
        SUBST1_TAC, part, part2, part3, hyp2, hyp3, fold, fact, hyp4, fact2, first, second;
      ((forall x. x IN support (+) f (:real^2) ==> norm x <= R)
       ==> (forall y. R < norm y ==> f y = vec 0))
      ==> integral {r | &0 <= drop r}
          (\r.
               integral (interval [vec 0,lift (&2 * pi)])
               (\t.
                    frechet_derivative f
                    (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                    (cexp (ii * Cx (drop t))))) =
          integral (interval [vec 0,lift (&2 * pi)])
          (\t.
               integral {r | &0 <= drop r}
               (\r.
                    frechet_derivative f
                    (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                    (cexp (ii * Cx (drop t))))) [sufficient3] by ASM_REWRITE_TAC [], part, part2, part3, hyp2, hyp3, fold, fact, sufficient4;
    qed by MP_TAC
      (ISPECL [`f:complex->complex`; `R:real`]
         ZERO_OUTSIDE_SUPPORT_BALL), part, part2, part3, hyp2, hyp3, fold, fact, sufficient3;
  end;
  (exists b.
       &0 < b /\ (forall x. x IN support (+) f (:real^2) ==> norm x <= b))
  ==> integral {r | &0 <= drop r}
      (\r.
           integral (interval [vec 0,lift (&2 * pi)])
           (\t.
                frechet_derivative f
                (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                (cexp (ii * Cx (drop t))))) =
      integral (interval [vec 0,lift (&2 * pi)])
      (\t.
           integral {r | &0 <= drop r}
           (\r.
                frechet_derivative f
                (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                (cexp (ii * Cx (drop t))))) [sufficient] by DISCH_THEN (X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC), part, part2, part3, sufficient2;
qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [BOUNDED_POS])), part, part2, part3, part4, sufficient;
|miz}));;

(* Full polar decomposition: converts 2D dbar integral to constant           *)
(* angular integral. Combines FUBINI_POLAR + INNER_INTEGRAL_SIMPLIFY +       *)
(* Fubini swap + RADIAL_INTEGRAL_NEG_FW.                                     *)

let POLAR_INTEGRAL_DECOMPOSITION = Miz3_inline.prove
 (`!f:complex->complex w.
     f differentiable_on (:complex) /\
     (!h. (\z. frechet_derivative f (at z) h) continuous_on (:complex)) /\
     bounded (support (+) f (:complex))
     ==> integral (:complex) (\z. wirtinger_dbar f (w + z) / z) =
         inv(Cx(&2)) *
         integral (interval[vec 0:real^1, lift(&2 * pi)]) (\t:real^1. --(f w))`,
  ("@binding:100/green.ml:2616:4:POLAR_INTEGRAL_DECOMPOSITION:0", {miz|!f w. (f differentiable_on (:real^2) /\
(forall h. (\z. frechet_derivative f (at z) h) continuous_on (:real^2)) /\
bounded (support (+) f (:real^2))
==> integral (:real^2) (\z. wirtinger_dbar f (w + z) / z) =
    inv (Cx (&2)) *
    integral (interval [vec 0,lift (&2 * pi)]) (\t. --f w))
proof
  let f be real^2->real^2;
  let w be real^2;
  assume f differentiable_on (:real^2) /\
  (forall h. (\z. frechet_derivative f (at z) h) continuous_on (:real^2)) /\
  bounded (support (+) f (:real^2)) [hyp];
  f continuous_on (:real^2) [fact] by MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_ON, hyp;
  (\z. wirtinger_dbar f (w + z) / z) absolutely_integrable_on (:real^2) [fact2]
  proof
    (\z. wirtinger_dbar f z) continuous_on (:real^2) /\
    bounded (support (+) (wirtinger_dbar f) (:real^2)) [sufficient19]
    proof
      thus (\z. wirtinger_dbar f z) continuous_on (:real^2) by MATCH_MP_TAC WIRTINGER_DBAR_CONTINUOUS, hyp;
      thus bounded (support (+) (wirtinger_dbar f) (:real^2))
      proof
        f differentiable_on (:real^2) /\ bounded (support (+) f (:real^2)) [sufficient20] by ASM_REWRITE_TAC [], hyp;
      qed by MATCH_MP_TAC WIRTINGER_DBAR_BOUNDED_SUPPORT, sufficient20;
    end;
  qed by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_DBAR_KERNEL, sufficient19;
  integral (:real^2) (\z. wirtinger_dbar f (w + z) / z) =
  integral {r | &0 <= drop r}
  (\r.
       integral (interval [vec 0,lift (&2 * pi)])
       (\t.
            drop r %
            wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
            (Cx (drop r) * cexp (ii * Cx (drop t))))) [first]
  proof
    negligible
    {r | &0 <= drop r /\
         ~((\t.
                drop r %
                wirtinger_dbar f
                (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
                (Cx (drop r) * cexp (ii * Cx (drop t)))) absolutely_integrable_on
           interval [vec 0,lift (&2 * pi)])} /\
    (\r.
         integral (interval [vec 0,lift (&2 * pi)])
         (\t.
              drop r %
              wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
              (Cx (drop r) * cexp (ii * Cx (drop t))))) absolutely_integrable_on
    {r | &0 <= drop r} /\
    integral {r | &0 <= drop r}
    (\r.
         integral (interval [vec 0,lift (&2 * pi)])
         (\t.
              drop r %
              wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
              (Cx (drop r) * cexp (ii * Cx (drop t))))) =
    integral (:real^2) (\z. wirtinger_dbar f (w + z) / z)
    ==> integral (:real^2) (\z. wirtinger_dbar f (w + z) / z) =
        integral {r | &0 <= drop r}
        (\r.
             integral (interval [vec 0,lift (&2 * pi)])
             (\t.
                  drop r %
                  wirtinger_dbar f
                  (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
                  (Cx (drop r) * cexp (ii * Cx (drop t))))) [second] by DISCH_THEN ((o) ((o) ((o) ACCEPT_TAC SYM) CONJUNCT2) CONJUNCT2), hyp, fact, fact2;
    ((\z. wirtinger_dbar f (w + z) / z) absolutely_integrable_on (:real^2)
     ==> negligible
         {r | &0 <= drop r /\
              ~((\t.
                     drop r %
                     wirtinger_dbar f
                     (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
                     (Cx (drop r) * cexp (ii * Cx (drop t)))) absolutely_integrable_on
                interval [vec 0,lift (&2 * pi)])} /\
         (\r.
              integral (interval [vec 0,lift (&2 * pi)])
              (\t.
                   drop r %
                   wirtinger_dbar f
                   (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
                   (Cx (drop r) * cexp (ii * Cx (drop t))))) absolutely_integrable_on
         {r | &0 <= drop r} /\
         integral {r | &0 <= drop r}
         (\r.
              integral (interval [vec 0,lift (&2 * pi)])
              (\t.
                   drop r %
                   wirtinger_dbar f
                   (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
                   (Cx (drop r) * cexp (ii * Cx (drop t))))) =
         integral (:real^2) (\z. wirtinger_dbar f (w + z) / z))
    ==> integral (:real^2) (\z. wirtinger_dbar f (w + z) / z) =
        integral {r | &0 <= drop r}
        (\r.
             integral (interval [vec 0,lift (&2 * pi)])
             (\t.
                  drop r %
                  wirtinger_dbar f
                  (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
                  (Cx (drop r) * cexp (ii * Cx (drop t))))) [sufficient] by ANTS_TAC, hyp, fact, fact2, second;
  qed by MP_TAC
    (BETA_RULE
       (ISPEC
          `\z. wirtinger_dbar (f:complex->complex) (w + z) / z`
          FUBINI_POLAR)), hyp, fact, fact2, sufficient;
  integral {r | &0 <= drop r}
  (\r.
       integral (interval [vec 0,lift (&2 * pi)])
       (\t.
            drop r %
            wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
            (Cx (drop r) * cexp (ii * Cx (drop t))))) =
  inv (Cx (&2)) * integral (interval [vec 0,lift (&2 * pi)]) (\t. --f w) [second2]
  proof
    integral {r | &0 <= drop r}
    (\r.
         integral (interval [vec 0,lift (&2 * pi)])
         (\t.
              drop r %
              wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
              (Cx (drop r) * cexp (ii * Cx (drop t))))) =
    inv (Cx (&2)) *
    integral {r | &0 <= drop r}
    (\r.
         integral (interval [vec 0,lift (&2 * pi)])
         (\t.
              frechet_derivative f
              (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
              (cexp (ii * Cx (drop t))))) [first2]
    proof
      (\r.
           integral (interval [vec 0,lift (&2 * pi)])
           (\t.
                drop r %
                wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
                (Cx (drop r) * cexp (ii * Cx (drop t))))) absolutely_integrable_on
      {r | &0 <= drop r} [fact3]
      proof
        negligible
        {r | &0 <= drop r /\
             ~((\t.
                    drop r %
                    wirtinger_dbar f
                    (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
                    (Cx (drop r) * cexp (ii * Cx (drop t)))) absolutely_integrable_on
               interval [vec 0,lift (&2 * pi)])} /\
        (\r.
             integral (interval [vec 0,lift (&2 * pi)])
             (\t.
                  drop r %
                  wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
                  (Cx (drop r) * cexp (ii * Cx (drop t))))) absolutely_integrable_on
        {r | &0 <= drop r} /\
        integral {r | &0 <= drop r}
        (\r.
             integral (interval [vec 0,lift (&2 * pi)])
             (\t.
                  drop r %
                  wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
                  (Cx (drop r) * cexp (ii * Cx (drop t))))) =
        integral (:real^2) (\z. wirtinger_dbar f (w + z) / z)
        ==> (\r.
                 integral (interval [vec 0,lift (&2 * pi)])
                 (\t.
                      drop r %
                      wirtinger_dbar f
                      (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
                      (Cx (drop r) * cexp (ii * Cx (drop t))))) absolutely_integrable_on
            {r | &0 <= drop r} [second7] by DISCH_THEN (fun th -> ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 th))), hyp, fact, fact2;
        ((\z. wirtinger_dbar f (w + z) / z) absolutely_integrable_on (:real^2)
         ==> negligible
             {r | &0 <= drop r /\
                  ~((\t.
                         drop r %
                         wirtinger_dbar f
                         (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
                         (Cx (drop r) * cexp (ii * Cx (drop t)))) absolutely_integrable_on
                    interval [vec 0,lift (&2 * pi)])} /\
             (\r.
                  integral (interval [vec 0,lift (&2 * pi)])
                  (\t.
                       drop r %
                       wirtinger_dbar f
                       (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
                       (Cx (drop r) * cexp (ii * Cx (drop t))))) absolutely_integrable_on
             {r | &0 <= drop r} /\
             integral {r | &0 <= drop r}
             (\r.
                  integral (interval [vec 0,lift (&2 * pi)])
                  (\t.
                       drop r %
                       wirtinger_dbar f
                       (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
                       (Cx (drop r) * cexp (ii * Cx (drop t))))) =
             integral (:real^2) (\z. wirtinger_dbar f (w + z) / z))
        ==> (\r.
                 integral (interval [vec 0,lift (&2 * pi)])
                 (\t.
                      drop r %
                      wirtinger_dbar f
                      (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
                      (Cx (drop r) * cexp (ii * Cx (drop t))))) absolutely_integrable_on
            {r | &0 <= drop r} [sufficient14] by ANTS_TAC, hyp, fact, fact2, second7;
      qed by MP_TAC
        (BETA_RULE
           (ISPEC
              `\z. wirtinger_dbar (f:complex->complex) (w + z) / z`
              FUBINI_POLAR)), hyp, fact, fact2, sufficient14;
      integral {r | &0 <= drop r}
      (\r.
           integral (interval [vec 0,lift (&2 * pi)])
           (\t.
                drop r %
                wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
                (Cx (drop r) * cexp (ii * Cx (drop t))))) =
      integral {r | &0 <= drop r}
      (\r.
           inv (Cx (&2)) *
           integral (interval [vec 0,lift (&2 * pi)])
           (\t.
                frechet_derivative f
                (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                (cexp (ii * Cx (drop t))))) [first3]
      proof
        exists s.
            negligible s /\
            (forall x.
                 x IN {r | &0 <= drop r} DIFF s
                 ==> (\r.
                          inv (Cx (&2)) *
                          integral (interval [vec 0,lift (&2 * pi)])
                          (\t.
                               frechet_derivative f
                               (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                               (cexp (ii * Cx (drop t)))))
                     x =
                     (\r.
                          integral (interval [vec 0,lift (&2 * pi)])
                          (\t.
                               drop r %
                               wirtinger_dbar f
                               (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
                               (Cx (drop r) * cexp (ii * Cx (drop t)))))
                     x) [sufficient2]
        proof
          take {(vec :num->real^1) 0};
          forall x.
              &0 <= drop x /\ ~(x = vec 0)
              ==> inv (Cx (&2)) *
                  integral (interval [vec 0,lift (&2 * pi)])
                  (\t.
                       frechet_derivative f
                       (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                       (cexp (ii * Cx (drop t)))) =
                  integral (interval [vec 0,lift (&2 * pi)])
                  (\t.
                       drop x %
                       wirtinger_dbar f
                       (w + Cx (drop x) * cexp (ii * Cx (drop t))) /
                       (Cx (drop x) * cexp (ii * Cx (drop t)))) [sufficient3]
          proof
            let x be real^1;
            assume &0 <= drop x /\ ~(x = vec 0) [hyp2];
            &0 < drop x [first4] by ASM_MESON_TAC [DROP_POS_OF_NONNEG_NZ], hyp, fact, fact2, fact3, hyp2;
            integral (interval [vec 0,lift (&2 * pi)])
            (\t.
                 drop x %
                 wirtinger_dbar f (w + Cx (drop x) * cexp (ii * Cx (drop t))) /
                 (Cx (drop x) * cexp (ii * Cx (drop t)))) =
            inv (Cx (&2)) *
            integral (interval [vec 0,lift (&2 * pi)])
            (\t.
                 frechet_derivative f
                 (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                 (cexp (ii * Cx (drop t))))
            ==> inv (Cx (&2)) *
                integral (interval [vec 0,lift (&2 * pi)])
                (\t.
                     frechet_derivative f
                     (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                     (cexp (ii * Cx (drop t)))) =
                integral (interval [vec 0,lift (&2 * pi)])
                (\t.
                     drop x %
                     wirtinger_dbar f (w + Cx (drop x) * cexp (ii * Cx (drop t))) /
                     (Cx (drop x) * cexp (ii * Cx (drop t)))) [second3] by SIMP_TAC [];
            (&0 < drop x
             ==> integral (interval [vec 0,lift (&2 * pi)])
                 (\t.
                      drop x %
                      wirtinger_dbar f (w + Cx (drop x) * cexp (ii * Cx (drop t))) /
                      (Cx (drop x) * cexp (ii * Cx (drop t)))) =
                 inv (Cx (&2)) *
                 integral (interval [vec 0,lift (&2 * pi)])
                 (\t.
                      frechet_derivative f
                      (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                      (cexp (ii * Cx (drop t)))))
            ==> inv (Cx (&2)) *
                integral (interval [vec 0,lift (&2 * pi)])
                (\t.
                     frechet_derivative f
                     (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                     (cexp (ii * Cx (drop t)))) =
                integral (interval [vec 0,lift (&2 * pi)])
                (\t.
                     drop x %
                     wirtinger_dbar f (w + Cx (drop x) * cexp (ii * Cx (drop t))) /
                     (Cx (drop x) * cexp (ii * Cx (drop t)))) [sufficient5] by ANTS_TAC, hyp, fact, fact2, fact3, hyp2, first4, second3;
            (f continuous_on (:real^2) /\
             f differentiable_on (:real^2) /\
             (forall h.
                  (\z. frechet_derivative f (at z) h) continuous_on (:real^2)) /\
             &0 < drop x
             ==> integral (interval [vec 0,lift (&2 * pi)])
                 (\t.
                      drop x %
                      wirtinger_dbar f (w + Cx (drop x) * cexp (ii * Cx (drop t))) /
                      (Cx (drop x) * cexp (ii * Cx (drop t)))) =
                 inv (Cx (&2)) *
                 integral (interval [vec 0,lift (&2 * pi)])
                 (\t.
                      frechet_derivative f
                      (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                      (cexp (ii * Cx (drop t)))))
            ==> inv (Cx (&2)) *
                integral (interval [vec 0,lift (&2 * pi)])
                (\t.
                     frechet_derivative f
                     (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                     (cexp (ii * Cx (drop t)))) =
                integral (interval [vec 0,lift (&2 * pi)])
                (\t.
                     drop x %
                     wirtinger_dbar f (w + Cx (drop x) * cexp (ii * Cx (drop t))) /
                     (Cx (drop x) * cexp (ii * Cx (drop t)))) [sufficient4] by ASM_REWRITE_TAC [], hyp, fact, fact2, fact3, hyp2, sufficient5;
          qed by MP_TAC
            (SPECL
               [`f:complex->complex`;
               `w:complex`;
               `x:real^1`] INNER_INTEGRAL_SIMPLIFY), hyp, fact, fact2, fact3, hyp2, sufficient4;
        qed by REWRITE_TAC [NEGLIGIBLE_SING; IN_DIFF; IN_ELIM_THM; IN_SING], sufficient3;
      qed by MATCH_MP_TAC INTEGRAL_SPIKE, sufficient2;
      integral {r | &0 <= drop r}
      (\r.
           inv (Cx (&2)) *
           integral (interval [vec 0,lift (&2 * pi)])
           (\t.
                frechet_derivative f
                (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                (cexp (ii * Cx (drop t))))) =
      inv (Cx (&2)) *
      integral {r | &0 <= drop r}
      (\r.
           integral (interval [vec 0,lift (&2 * pi)])
           (\t.
                frechet_derivative f
                (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                (cexp (ii * Cx (drop t))))) [second4]
      proof
        (\r.
             integral (interval [vec 0,lift (&2 * pi)])
             (\t.
                  frechet_derivative f
                  (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                  (cexp (ii * Cx (drop t))))) integrable_on
        {r | &0 <= drop r} [fact4]
        proof
          (\r.
               inv (Cx (&2)) *
               integral (interval [vec 0,lift (&2 * pi)])
               (\t.
                    frechet_derivative f
                    (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                    (cexp (ii * Cx (drop t))))) integrable_on
          {r | &0 <= drop r} [first5]
          proof
            exists f' s.
                (negligible s /\
                 (forall x.
                      x IN {r | &0 <= drop r} DIFF s
                      ==> (\r.
                               inv (Cx (&2)) *
                               integral (interval [vec 0,lift (&2 * pi)])
                               (\t.
                                    frechet_derivative f
                                    (at
                                    (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                                    (cexp (ii * Cx (drop t)))))
                          x =
                          f' x)) /\
                f' integrable_on {r | &0 <= drop r} [sufficient6]
            proof
              take \r.
                  integral (interval [vec 0,lift (&2 * pi)])
                  (\t.
                       drop r %
                       wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
                       (Cx (drop r) * cexp (ii * Cx (drop t))));
              take {(vec :num->real^1) 0};
              (forall x.
                   &0 <= drop x /\ ~(x = vec 0)
                   ==> inv (Cx (&2)) *
                       integral (interval [vec 0,lift (&2 * pi)])
                       (\t.
                            frechet_derivative f
                            (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                            (cexp (ii * Cx (drop t)))) =
                       integral (interval [vec 0,lift (&2 * pi)])
                       (\t.
                            drop x %
                            wirtinger_dbar f
                            (w + Cx (drop x) * cexp (ii * Cx (drop t))) /
                            (Cx (drop x) * cexp (ii * Cx (drop t))))) /\
              (\r.
                   integral (interval [vec 0,lift (&2 * pi)])
                   (\t.
                        drop r %
                        wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
                        (Cx (drop r) * cexp (ii * Cx (drop t))))) integrable_on
              {r | &0 <= drop r} [sufficient7]
              proof
                thus forall x.
                    &0 <= drop x /\ ~(x = vec 0)
                    ==> inv (Cx (&2)) *
                        integral (interval [vec 0,lift (&2 * pi)])
                        (\t.
                             frechet_derivative f
                             (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                             (cexp (ii * Cx (drop t)))) =
                        integral (interval [vec 0,lift (&2 * pi)])
                        (\t.
                             drop x %
                             wirtinger_dbar f
                             (w + Cx (drop x) * cexp (ii * Cx (drop t))) /
                             (Cx (drop x) * cexp (ii * Cx (drop t))))
                proof
                  let x be real^1;
                  assume &0 <= drop x /\ ~(x = vec 0) [hyp3];
                  &0 < drop x [first6] by ASM_MESON_TAC [DROP_POS_OF_NONNEG_NZ], hyp, fact, fact2, fact3, hyp3;
                  integral (interval [vec 0,lift (&2 * pi)])
                  (\t.
                       drop x %
                       wirtinger_dbar f (w + Cx (drop x) * cexp (ii * Cx (drop t))) /
                       (Cx (drop x) * cexp (ii * Cx (drop t)))) =
                  inv (Cx (&2)) *
                  integral (interval [vec 0,lift (&2 * pi)])
                  (\t.
                       frechet_derivative f
                       (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                       (cexp (ii * Cx (drop t))))
                  ==> integral (interval [vec 0,lift (&2 * pi)])
                      (\t.
                           drop x %
                           wirtinger_dbar f (w + Cx (drop x) * cexp (ii * Cx (drop t))) /
                           (Cx (drop x) * cexp (ii * Cx (drop t)))) =
                      inv (Cx (&2)) *
                      integral (interval [vec 0,lift (&2 * pi)])
                      (\t.
                           frechet_derivative f
                           (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                           (cexp (ii * Cx (drop t)))) [second5] by SIMP_TAC [];
                  (&0 < drop x
                   ==> integral (interval [vec 0,lift (&2 * pi)])
                       (\t.
                            drop x %
                            wirtinger_dbar f (w + Cx (drop x) * cexp (ii * Cx (drop t))) /
                            (Cx (drop x) * cexp (ii * Cx (drop t)))) =
                       inv (Cx (&2)) *
                       integral (interval [vec 0,lift (&2 * pi)])
                       (\t.
                            frechet_derivative f
                            (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                            (cexp (ii * Cx (drop t)))))
                  ==> integral (interval [vec 0,lift (&2 * pi)])
                      (\t.
                           drop x %
                           wirtinger_dbar f (w + Cx (drop x) * cexp (ii * Cx (drop t))) /
                           (Cx (drop x) * cexp (ii * Cx (drop t)))) =
                      inv (Cx (&2)) *
                      integral (interval [vec 0,lift (&2 * pi)])
                      (\t.
                           frechet_derivative f
                           (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                           (cexp (ii * Cx (drop t)))) [sufficient10] by ANTS_TAC, hyp, fact, fact2, fact3, hyp3, first6, second5;
                  (f continuous_on (:real^2) /\
                   f differentiable_on (:real^2) /\
                   (forall h.
                        (\z. frechet_derivative f (at z) h) continuous_on (:real^2)) /\
                   &0 < drop x
                   ==> integral (interval [vec 0,lift (&2 * pi)])
                       (\t.
                            drop x %
                            wirtinger_dbar f (w + Cx (drop x) * cexp (ii * Cx (drop t))) /
                            (Cx (drop x) * cexp (ii * Cx (drop t)))) =
                       inv (Cx (&2)) *
                       integral (interval [vec 0,lift (&2 * pi)])
                       (\t.
                            frechet_derivative f
                            (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                            (cexp (ii * Cx (drop t)))))
                  ==> integral (interval [vec 0,lift (&2 * pi)])
                      (\t.
                           drop x %
                           wirtinger_dbar f (w + Cx (drop x) * cexp (ii * Cx (drop t))) /
                           (Cx (drop x) * cexp (ii * Cx (drop t)))) =
                      inv (Cx (&2)) *
                      integral (interval [vec 0,lift (&2 * pi)])
                      (\t.
                           frechet_derivative f
                           (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                           (cexp (ii * Cx (drop t)))) [sufficient9] by ASM_REWRITE_TAC [], hyp, fact, fact2, fact3, hyp3, sufficient10;
                  integral (interval [vec 0,lift (&2 * pi)])
                  (\t.
                       drop x %
                       wirtinger_dbar f (w + Cx (drop x) * cexp (ii * Cx (drop t))) /
                       (Cx (drop x) * cexp (ii * Cx (drop t)))) =
                  inv (Cx (&2)) *
                  integral (interval [vec 0,lift (&2 * pi)])
                  (\t.
                       frechet_derivative f
                       (at (w + Cx (drop x) * cexp (ii * Cx (drop t))))
                       (cexp (ii * Cx (drop t)))) [sufficient8] by MP_TAC
                    (SPECL
                       [`f:complex->complex`;
                       `w:complex`;
                       `x:real^1`] INNER_INTEGRAL_SIMPLIFY), hyp, fact, fact2, fact3, hyp3, sufficient9;
                qed by CONV_TAC SYM_CONV, hyp, fact, fact2, fact3, hyp3, sufficient8;
                thus (\r.
                     integral (interval [vec 0,lift (&2 * pi)])
                     (\t.
                          drop r %
                          wirtinger_dbar f (w + Cx (drop r) * cexp (ii * Cx (drop t))) /
                          (Cx (drop r) * cexp (ii * Cx (drop t))))) integrable_on
                {r | &0 <= drop r} by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, fact3;
              end;
            qed by REWRITE_TAC [NEGLIGIBLE_SING; IN_DIFF; IN_ELIM_THM; IN_SING], sufficient7;
          qed by MATCH_MP_TAC (REWRITE_RULE [IMP_IMP] INTEGRABLE_SPIKE), sufficient6;
          (\r.
               inv (Cx (&2)) *
               integral (interval [vec 0,lift (&2 * pi)])
               (\t.
                    frechet_derivative f
                    (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                    (cexp (ii * Cx (drop t))))) integrable_on
          {r | &0 <= drop r}
          ==> (\r.
                   integral (interval [vec 0,lift (&2 * pi)])
                   (\t.
                        frechet_derivative f
                        (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                        (cexp (ii * Cx (drop t))))) integrable_on
              {r | &0 <= drop r} [second6]
          proof
            now [sufficient12]
              assume inv (Cx (&2)) = Cx (&0) [hyp4];
              thus (\r.
                   integral (interval [vec 0,lift (&2 * pi)])
                   (\t.
                        frechet_derivative f
                        (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                        (cexp (ii * Cx (drop t))))) integrable_on
              {r | &0 <= drop r}
              proof
                inv (Cx (&2)) = Cx (&0)
                ==> (\r.
                         integral (interval [vec 0,lift (&2 * pi)])
                         (\t.
                              frechet_derivative f
                              (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                              (cexp (ii * Cx (drop t))))) integrable_on
                    {r | &0 <= drop r} [sufficient13] by (REWRITE_TAC [COMPLEX_INV_EQ_0; CX_INJ] THEN REAL_ARITH_TAC), hyp, fact, fact2, fact3;
              qed by MATCH_MP_TAC, sufficient13, hyp4;
            end;
            inv (Cx (&2)) = Cx (&0) \/
            (\r.
                 integral (interval [vec 0,lift (&2 * pi)])
                 (\t.
                      frechet_derivative f
                      (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                      (cexp (ii * Cx (drop t))))) integrable_on
            {r | &0 <= drop r}
            ==> (\r.
                     integral (interval [vec 0,lift (&2 * pi)])
                     (\t.
                          frechet_derivative f
                          (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                          (cexp (ii * Cx (drop t))))) integrable_on
                {r | &0 <= drop r} [sufficient11] by STRIP_TAC, hyp, fact, fact2, fact3, sufficient12;
          qed by REWRITE_TAC [INTEGRABLE_COMPLEX_LMUL_EQ], sufficient11;
        qed by SUBGOAL_THEN
          `(\r:real^1. inv(Cx(&2)) *
                      integral (interval[vec 0, lift(&2 * pi)])
                        (\t. frechet_derivative (f:complex->complex)
                               (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                               (cexp(ii * Cx(drop t)))))
                 integrable_on {r | &0 <= drop r}`
          MP_TAC, hyp, fact, fact2, fact3, first5, second6;
      qed by ASM_SIMP_TAC [GSYM INTEGRAL_COMPLEX_LMUL], hyp, fact, fact2, fact3, fact4;
    qed by SUBGOAL_THEN
      `integral {r:real^1 | &0 <= drop r}
             (\r. integral (interval[vec 0, lift(&2 * pi)])
                    (\t. drop r %
                         (wirtinger_dbar (f:complex->complex)
                            (w + Cx(drop r) * cexp(ii * Cx(drop t))) /
                          (Cx(drop r) * cexp(ii * Cx(drop t)))))) =
           integral {r:real^1 | &0 <= drop r}
             (\r. inv(Cx(&2)) *
                  integral (interval[vec 0, lift(&2 * pi)])
                    (\t. frechet_derivative (f:complex->complex)
                           (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                           (cexp(ii * Cx(drop t)))))`
      SUBST1_TAC, hyp, fact, fact2, fact3, first3, second4;
    inv (Cx (&2)) *
    integral {r | &0 <= drop r}
    (\r.
         integral (interval [vec 0,lift (&2 * pi)])
         (\t.
              frechet_derivative f
              (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
              (cexp (ii * Cx (drop t))))) =
    inv (Cx (&2)) * integral (interval [vec 0,lift (&2 * pi)]) (\t. --f w) [second8]
    proof
      integral {r | &0 <= drop r}
      (\r.
           integral (interval [vec 0,lift (&2 * pi)])
           (\t.
                frechet_derivative f
                (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                (cexp (ii * Cx (drop t))))) =
      integral (interval [vec 0,lift (&2 * pi)])
      (\t.
           integral {r | &0 <= drop r}
           (\r.
                frechet_derivative f
                (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                (cexp (ii * Cx (drop t))))) [first7]
      proof
        f continuous_on (:real^2) /\
        f differentiable_on (:real^2) /\
        (forall h. (\z. frechet_derivative f (at z) h) continuous_on (:real^2)) /\
        bounded (support (+) f (:real^2)) [sufficient15] by ASM_REWRITE_TAC [], hyp, fact;
      qed by MATCH_MP_TAC POLAR_FUBINI_SWAP, sufficient15;
      inv (Cx (&2)) *
      integral (interval [vec 0,lift (&2 * pi)])
      (\t.
           integral {r | &0 <= drop r}
           (\r.
                frechet_derivative f
                (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                (cexp (ii * Cx (drop t))))) =
      inv (Cx (&2)) * integral (interval [vec 0,lift (&2 * pi)]) (\t. --f w) [second9]
      proof
        now [sufficient17]
          let t0 be real^1;
          thus integral {r | &0 <= drop r}
          (\r.
               frechet_derivative f
               (at (w + Cx (drop r) * cexp (ii * Cx (drop t0))))
               (cexp (ii * Cx (drop t0)))) =
          --f w
          proof
            (f continuous_on (:real^2) /\
             f differentiable_on (:real^2) /\
             bounded (support (+) f (:real^2))
             ==> integral {r | &0 <= drop r}
                 (\r.
                      frechet_derivative f
                      (at (w + Cx (drop r) * cexp (ii * Cx (drop t0))))
                      (cexp (ii * Cx (drop t0)))) =
                 --f w)
            ==> integral {r | &0 <= drop r}
                (\r.
                     frechet_derivative f
                     (at (w + Cx (drop r) * cexp (ii * Cx (drop t0))))
                     (cexp (ii * Cx (drop t0)))) =
                --f w [sufficient18] by ASM_REWRITE_TAC [], hyp, fact;
          qed by MP_TAC
            (SPECL
               [`f:complex->complex`;
               `w:complex`;
               `drop(t0:real^1)`] RADIAL_INTEGRAL_NEG_FW), hyp, fact, fact2, sufficient18;
        end;
        forall t.
            integral {r | &0 <= drop r}
            (\r.
                 frechet_derivative f
                 (at (w + Cx (drop r) * cexp (ii * Cx (drop t))))
                 (cexp (ii * Cx (drop t)))) =
            --f w [sufficient16] by X_GEN_TAC `t0:real^1`, hyp, fact, fact2, sufficient17;
      qed by SUBGOAL_THEN
        `!t:real^1. integral {r:real^1 | &0 <= drop r}
                        (\r. frechet_derivative (f:complex->complex)
                               (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                               (cexp(ii * Cx(drop t)))) = --(f w)`
        (fun th -> REWRITE_TAC [th]), hyp, fact, fact2, sufficient16;
    qed by SUBGOAL_THEN
      `integral {r:real^1 | &0 <= drop r}
           (\r. integral (interval[vec 0, lift(&2 * pi)])
                  (\t. frechet_derivative (f:complex->complex)
                         (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                         (cexp(ii * Cx(drop t))))) =
         integral (interval[vec 0, lift(&2 * pi)])
           (\t. integral {r:real^1 | &0 <= drop r}
                  (\r. frechet_derivative f
                         (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                         (cexp(ii * Cx(drop t)))))`
      SUBST1_TAC, hyp, fact, fact2, first7, second9;
  qed by SUBGOAL_THEN
    `integral {r:real^1 | &0 <= drop r}
         (\r. integral (interval[vec 0, lift(&2 * pi)])
                (\t. drop r %
                     (wirtinger_dbar (f:complex->complex)
                        (w + Cx(drop r) * cexp(ii * Cx(drop t))) /
                      (Cx(drop r) * cexp(ii * Cx(drop t)))))) =
       inv(Cx(&2)) *
       integral {r:real^1 | &0 <= drop r}
         (\r. integral (interval[vec 0, lift(&2 * pi)])
                (\t. frechet_derivative f
                       (at (w + Cx(drop r) * cexp(ii * Cx(drop t))))
                       (cexp(ii * Cx(drop t)))))`
    SUBST1_TAC, hyp, fact, fact2, first2, second8;
qed by SUBGOAL_THEN
  `integral (:complex) (\z. wirtinger_dbar (f:complex->complex) (w + z) / z) =
     integral {r:real^1 | &0 <= drop r}
       (\r. integral (interval[vec 0, lift(&2 * pi)])
              (\t. drop r %
                   (wirtinger_dbar f (w + Cx(drop r) * cexp(ii * Cx(drop t))) /
                    (Cx(drop r) * cexp(ii * Cx(drop t))))))`
  SUBST1_TAC, hyp, fact, fact2, first, second2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Helper lemmas for the Pompeiu formula.                                    *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_CONST_2PI = Miz3_inline.prove
 (`!c:complex.
     integral (interval[vec 0:real^1, lift(&2 * pi)]) (\t. c) =
     Cx(&2 * pi) * c`,
  ("@binding:100/green.ml:2780:4:INTEGRAL_CONST_2PI:0", {miz|!c. (integral (interval [vec 0,lift (&2 * pi)]) (\t. c) = Cx (&2 * pi) * c)
proof
  let c be real^2;
  content (interval [vec 0,lift (&2 * pi)]) = &2 * pi [first]
  proof
    (&0 <= &2 * pi
     ==> content (interval [vec 0,lift (&2 * pi)]) = &2 * pi - &0)
    ==> content (interval [vec 0,lift (&2 * pi)]) = &2 * pi [sufficient3] by (MP_TAC PI_POS THEN REAL_ARITH_TAC);
    (drop (vec 0) <= drop (lift (&2 * pi))
     ==> content (interval [vec 0,lift (&2 * pi)]) =
         drop (lift (&2 * pi)) - drop (vec 0))
    ==> content (interval [vec 0,lift (&2 * pi)]) = &2 * pi [sufficient2] by REWRITE_TAC [DROP_VEC; LIFT_DROP], sufficient3;
  qed by MP_TAC
    (SPECL [`vec 0:real^1`; `lift(&2 * pi)`] CONTENT_1), sufficient2;
  (&2 * pi) % c = Cx (&2 * pi) * c [second] by REWRITE_TAC [COMPLEX_CMUL];
  content (interval [vec 0,lift (&2 * pi)]) % c = Cx (&2 * pi) * c [sufficient] by SUBGOAL_THEN
    `content(interval[vec 0:real^1, lift(&2 * pi)]) = &2 * pi`
    SUBST1_TAC, first, second;
qed by REWRITE_TAC [INTEGRAL_CONST], sufficient;
|miz}));;

let INV_TWO_TIMES_TWO_PI = Miz3_inline.prove
 (`inv(Cx(&2)) * Cx(&2 * pi) = Cx(pi)`,
  ("@binding:100/green.ml:2792:4:INV_TWO_TIMES_TWO_PI:0", {miz|inv (Cx (&2)) * Cx (&2 * pi) = Cx pi
proof
  ~(Cx (&2) = Cx (&0)) [sufficient3] by (REWRITE_TAC [CX_INJ] THEN REAL_ARITH_TAC);
  inv (Cx (&2)) * Cx (&2) = Cx (&1) [sufficient2] by MATCH_MP_TAC COMPLEX_MUL_LINV, sufficient3;
  inv (Cx (&2)) * Cx (&2) * Cx pi = Cx pi [sufficient] by SUBGOAL_THEN `inv(Cx(&2)) * Cx(&2) = Cx(&1)`
    (fun th -> REWRITE_TAC [COMPLEX_MUL_ASSOC; th; COMPLEX_MUL_LID]), sufficient2;
qed by REWRITE_TAC [CX_MUL], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The Pompeiu formula: Cauchy transform inverts dbar.                       *)
(* ------------------------------------------------------------------------- *)

let CAUCHY_TRANSFORM_INVERTS_DBAR = Miz3_inline.prove
 (`!f:complex->complex w.
        f differentiable_on (:complex) /\
        (!h. (\z. frechet_derivative f (at z) h) continuous_on (:complex)) /\
        bounded (support (+) f (:complex))
        ==> integral (:complex)
              (\z. wirtinger_dbar f z / (z - w)) = --(Cx pi * f w)`,
  ("@binding:100/green.ml:2804:4:CAUCHY_TRANSFORM_INVERTS_DBAR:0", {miz|!f w. (f differentiable_on (:real^2) /\
(forall h. (\z. frechet_derivative f (at z) h) continuous_on (:real^2)) /\
bounded (support (+) f (:real^2))
==> integral (:real^2) (\z. wirtinger_dbar f z / (z - w)) =
    --(Cx pi * f w))
proof
  let f be real^2->real^2;
  let w be real^2;
  assume f differentiable_on (:real^2) /\
  (forall h. (\z. frechet_derivative f (at z) h) continuous_on (:real^2)) /\
  bounded (support (+) f (:real^2)) [hyp];
  integral (:real^2) (\z. wirtinger_dbar f (w + z) / z) =
  inv (Cx (&2)) * integral (interval [vec 0,lift (&2 * pi)]) (\t. --f w) [first] by MATCH_MP_TAC POLAR_INTEGRAL_DECOMPOSITION, hyp;
  inv (Cx (&2)) * integral (interval [vec 0,lift (&2 * pi)]) (\t. --f w) =
  --(Cx pi * f w) [second]
  proof
    inv (Cx (&2)) * Cx (&2 * pi) * --f w = --(Cx pi * f w) [sufficient2] by REWRITE_TAC [COMPLEX_MUL_ASSOC; INV_TWO_TIMES_TWO_PI; COMPLEX_MUL_RNEG];
  qed by REWRITE_TAC [INTEGRAL_CONST_2PI], sufficient2;
  integral (:real^2) (\z. wirtinger_dbar f (w + z) / z) = --(Cx pi * f w) [sufficient] by SUBGOAL_THEN
    `integral (:complex) (\z. wirtinger_dbar (f:complex->complex) (w + z) / z) =
       inv(Cx(&2)) *
       integral (interval[vec 0:real^1, lift(&2 * pi)]) (\t:real^1. --(f w))`
    SUBST1_TAC, hyp, first, second;
qed by ONCE_REWRITE_TAC [CAUCHY_TRANSFORM_DBAR_TRANSLATION], sufficient;
|miz}));;

(* ========================================================================= *)
(* Hermite cutoff infrastructure for smooth extension.                       *)
(* ========================================================================= *)

let PIECEWISE_HAS_DERIVATIVE_LOCAL = Miz3_inline.prove
 (`!(f:real^M->real^N) g ef f' z d0.
    &0 < d0 /\
    (f has_derivative f') (at z) /\
    (g has_derivative f') (at z) /\
    f z = g z /\
    (!y:real^M. norm(y - z) < d0 ==> ef y = f y \/ ef y = g y) /\
    ef z = f z
    ==> (ef has_derivative f') (at z)`,
  ("@binding:100/green.ml:2828:4:PIECEWISE_HAS_DERIVATIVE_LOCAL:0", {miz|!(f:real^M->real^N) g ef f' z d0. (&0 < d0 /\
(f has_derivative f') (at z) /\
(g has_derivative f') (at z) /\
f z = g z /\
(forall y. norm (y - z) < d0 ==> ef y = f y \/ ef y = g y) /\
ef z = f z
==> (ef has_derivative f') (at z)) by thenl_
  (then_
     (thenl_
        (then_
           (then_
              (then_
                 (then_
                    (then_
                       (thenl_
                          (then_
                             (then_
                                (then_
                                   (thenl_
                                      (then_
                                         (then_
                                            (then_
                                               (then_
                                                  (thenl_
                                                     (then_
                                                        (then_
                                                           (then_
                                                              (then_
                                                                 (then_
                                                                    (
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (REPEAT
                                                                    GEN_TAC)
                                                                    (REWRITE_TAC
                                                                    [HAS_DERIVATIVE_AT_ALT]))
                                                                    STRIP_TAC)
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (
                                                                    X_GEN_TAC
                                                                    `e:real`))
                                                                 DISCH_TAC)
                                                              (UNDISCH_TAC
                                                                 `!e. &0 < e
         ==> (?d. &0 < d /\
                  (!y. norm (y - z) < d
                       ==> norm ((f:real^M->real^N) y - f z - f' (y - z))
                           <= e * norm (y - z)))`))
                                                           (DISCH_THEN
                                                              ((o) MP_TAC
                                                                 (SPEC
                                                                    `e:real`))))
                                                        ANTS_TAC)
                                                     [ASM_REWRITE_TAC [];
                                                     ALL_TAC])
                                                  (DISCH_THEN
                                                     (X_CHOOSE_THEN
                                                        `d1:real`
                                                        STRIP_ASSUME_TAC)))
                                               (UNDISCH_TAC
                                                  `!e. &0 < e
         ==> (?d. &0 < d /\
                  (!y. norm (y - z) < d
                       ==> norm ((g:real^M->real^N) y - g z - f' (y - z))
                           <= e * norm (y - z)))`))
                                            (DISCH_THEN
                                               ((o) MP_TAC
                                                  (SPEC `e:real`))))
                                         ANTS_TAC)
                                      [ASM_REWRITE_TAC []; ALL_TAC])
                                   (DISCH_THEN
                                      (X_CHOOSE_THEN `d2:real`
                                         STRIP_ASSUME_TAC)))
                                (EXISTS_TAC `min d0 (min d1 d2)`))
                             CONJ_TAC) [ASM_REAL_ARITH_TAC; ALL_TAC])
                       (X_GEN_TAC `y:real^M`)) DISCH_TAC)
                 (UNDISCH_TAC
                    `!y:real^M. norm(y - z) < d0
                ==> (ef:real^M->real^N) y = f y \/ ef y = g y`))
              (DISCH_THEN ((o) MP_TAC (SPEC `y:real^M`))))
           ANTS_TAC) [ASM_REAL_ARITH_TAC; ALL_TAC])
     (DISCH_THEN DISJ_CASES_TAC))
  [thenl_
     (SUBGOAL_THEN
        `(ef:real^M->real^N) y - g z - f'(y - z:real^M) =
       f y - f z - f'(y - z)`
        SUBST1_TAC)
     [thenl_
        (SUBGOAL_THEN `(g:real^M->real^N) z = f z`
           (fun th -> REWRITE_TAC [th]))
        [ASM_MESON_TAC []; ASM_REWRITE_TAC []];
     then_
       (FIRST_X_ASSUM
          ((o) MATCH_MP_TAC
             (check (fun th -> free_in `d1:real` (concl th)))))
       ASM_REAL_ARITH_TAC];
  thenl_
    (SUBGOAL_THEN
       `(ef:real^M->real^N) y - g z - f'(y - z:real^M) =
       g y - g z - f'(y - z)`
       SUBST1_TAC)
    [ASM_REWRITE_TAC [];
    then_
      (FIRST_X_ASSUM
         ((o) MATCH_MP_TAC
            (check (fun th -> free_in `d2:real` (concl th)))))
      ASM_REAL_ARITH_TAC]];
|miz}));;

let PIECEWISE_HAS_REAL_DERIVATIVE_LOCAL = Miz3_inline.prove
 (`!f g ef f' x d0.
    &0 < d0 /\
    (f has_real_derivative f') (atreal x) /\
    (g has_real_derivative f') (atreal x) /\
    f x = g x /\
    (!y. abs(y - x) < d0 ==> ef y = f y \/ ef y = g y) /\
    ef x = f x
    ==> (ef has_real_derivative f') (atreal x)`,
  ("@binding:100/green.ml:2885:4:PIECEWISE_HAS_REAL_DERIVATIVE_LOCAL:0", {miz|forall f g ef f' x d0.
    &0 < d0 /\
    (f has_real_derivative f') (atreal x) /\
    (g has_real_derivative f') (atreal x) /\
    f x = g x /\
    (forall y. abs (y - x) < d0 ==> ef y = f y \/ ef y = g y) /\
    ef x = f x
    ==> (ef has_real_derivative f') (atreal x)
proof
  let f g ef be real->real;
  let f' x d0 be real;
  &0 < d0 /\
  ((\x. lift (f (drop x))) has_derivative (\x. f' % x)) (at (lift x)) /\
  ((\x. lift (g (drop x))) has_derivative (\x. f' % x)) (at (lift x)) /\
  f x = g x /\
  (forall y. abs (y - x) < d0 ==> ef y = f y \/ ef y = g y) /\
  ef x = f x
  ==> ((\x. lift (ef (drop x))) has_derivative (\x. f' % x))
      (at (lift x)) [sufficient]
  proof
    assume &0 < d0 /\
    ((\x. lift (f (drop x))) has_derivative (\x. f' % x)) (at (lift x)) /\
    ((\x. lift (g (drop x))) has_derivative (\x. f' % x)) (at (lift x)) /\
    f x = g x /\
    (forall y. abs (y - x) < d0 ==> ef y = f y \/ ef y = g y) /\
    ef x = f x [hyp];
    &0 < d0 [part] by MESON_TAC, hyp;
    ((\x. lift (f (drop x))) has_derivative (\x. f' % x)) (at (lift x)) [part2] by MESON_TAC, hyp;
    ((\x. lift (g (drop x))) has_derivative (\x. f' % x)) (at (lift x)) [part3] by MESON_TAC, hyp;
    f x = g x [part4] by MESON_TAC, hyp;
    forall y. abs (y - x) < d0 ==> ef y = f y \/ ef y = g y [part5] by MESON_TAC, hyp;
    ef x = f x [part6] by MESON_TAC, hyp;
    forall y.
        norm (y - lift x) < d0
        ==> ef (drop y) = f (drop y) \/ ef (drop y) = g (drop y) [sufficient5]
    proof
      let y be real^1;
      assume norm (y - lift x) < d0 [hyp2];
      abs (drop y - x) < d0
      ==> ef (drop y) = f (drop y) \/ ef (drop y) = g (drop y) [fact] by SPEC `drop y`, part5;
      abs (drop y - x) < d0 [first]
      proof
        norm (y - lift x) < d0 ==> abs (drop y - x) < d0 [sufficient7] by REWRITE_TAC [NORM_REAL; GSYM drop; DROP_SUB; LIFT_DROP];
      qed by MATCH_MP_TAC, sufficient7, hyp2;
      ef (drop y) = f (drop y) \/ ef (drop y) = g (drop y)
      ==> ef (drop y) = f (drop y) \/ ef (drop y) = g (drop y) [second] by SIMP_TAC [];
      (abs (drop y - x) < d0
       ==> ef (drop y) = f (drop y) \/ ef (drop y) = g (drop y))
      ==> ef (drop y) = f (drop y) \/ ef (drop y) = g (drop y) [sufficient6] by ANTS_TAC, part, part2, part3, part4, part6, hyp2, first, second;
    qed by MATCH_MP_TAC, sufficient6, fact;
    &0 < d0 /\
    ((\y. lift (f (drop y))) has_derivative (\x. f' % x)) (at (lift x)) /\
    ((\y. lift (g (drop y))) has_derivative (\x. f' % x)) (at (lift x)) /\
    lift (f (drop (lift x))) = lift (g (drop (lift x))) /\
    (forall y.
         norm (y - lift x) < d0
         ==> lift (ef (drop y)) = lift (f (drop y)) \/
             lift (ef (drop y)) = lift (g (drop y))) /\
    lift (ef (drop (lift x))) = lift (f (drop (lift x))) [sufficient4] by ASM_REWRITE_TAC [LIFT_EQ; LIFT_DROP], part, part2, part3, part4, part5, part6, sufficient5;
    &0 < d0 /\
    ((\y. lift (f (drop y))) has_derivative (\x. f' % x)) (at (lift x)) /\
    ((\y. lift (g (drop y))) has_derivative (\x. f' % x)) (at (lift x)) /\
    (\y. lift (f (drop y))) (lift x) = (\y. lift (g (drop y))) (lift x) /\
    (forall y.
         norm (y - lift x) < d0
         ==> (\x. lift (ef (drop x))) y = (\y. lift (f (drop y))) y \/
             (\x. lift (ef (drop x))) y = (\y. lift (g (drop y))) y) /\
    (\x. lift (ef (drop x))) (lift x) = (\y. lift (f (drop y))) (lift x) [sufficient3] by CONV_TAC (DEPTH_CONV BETA_CONV), part, part2, part3, part4, part5, part6, sufficient4;
    exists f g d0.
        &0 < d0 /\
        (f has_derivative (\x. f' % x)) (at (lift x)) /\
        (g has_derivative (\x. f' % x)) (at (lift x)) /\
        f (lift x) = g (lift x) /\
        (forall y.
             norm (y - lift x) < d0
             ==> (\x. lift (ef (drop x))) y = f y \/
                 (\x. lift (ef (drop x))) y = g y) /\
        (\x. lift (ef (drop x))) (lift x) = f (lift x) [sufficient2] by MAP_EVERY EXISTS_TAC
      [`(\y:real^1. lift(f(drop y)))`;
      `(\y:real^1. lift(g(drop y)))`;
      `d0:real`], part, part2, part3, part4, part5, part6, sufficient3;
  qed by MATCH_MP_TAC PIECEWISE_HAS_DERIVATIVE_LOCAL, sufficient2;
qed by REWRITE_TAC [HAS_REAL_FRECHET_DERIVATIVE_AT; o_DEF; LIFT_DROP], sufficient;
|miz}));;

let hermite_cutoff = new_definition
 `hermite_cutoff (t:real) =
    if t <= &0 then &1
    else if &1 <= t then &0
    else &2 * t pow 3 - &3 * t pow 2 + &1`;;

let hermite_cutoff_deriv = new_definition
 `hermite_cutoff_deriv (t:real) =
    if t <= &0 then &0
    else if &1 <= t then &0
    else &6 * t pow 2 - &6 * t`;;


let HAS_REAL_DERIVATIVE_HERMITE_INTERIOR = Miz3_inline.prove
 (`!t. &0 < t /\ t < &1
       ==> (hermite_cutoff has_real_derivative (&6 * t pow 2 - &6 * t))
           (atreal t)`,
  ("@binding:100/green.ml:2925:4:HAS_REAL_DERIVATIVE_HERMITE_INTERIOR:0", {miz|!t. (&0 < t /\ t < &1
==> (hermite_cutoff has_real_derivative &6 * t pow 2 - &6 * t)
    (atreal t))
proof
  let t be real;
  assume &0 < t /\ t < &1 [hyp];
  &0 < min t (&1 - t) /\
  (forall x'.
       abs (x' - t) < min t (&1 - t)
       ==> (\t. &2 * t pow 3 - &3 * t pow 2 + &1) x' = hermite_cutoff x') /\
  ((\t. &2 * t pow 3 - &3 * t pow 2 + &1) has_real_derivative
   &6 * t pow 2 - &6 * t)
  (atreal t) [first]
  proof
    thus &0 < min t (&1 - t) by ASM_REAL_ARITH_TAC, hyp;
    thus (forall x'.
         abs (x' - t) < min t (&1 - t)
         ==> (\t. &2 * t pow 3 - &3 * t pow 2 + &1) x' = hermite_cutoff x') /\
    ((\t. &2 * t pow 3 - &3 * t pow 2 + &1) has_real_derivative
     &6 * t pow 2 - &6 * t)
    (atreal t)
    proof
      thus forall x'.
          abs (x' - t) < min t (&1 - t)
          ==> (\t. &2 * t pow 3 - &3 * t pow 2 + &1) x' = hermite_cutoff x'
      proof
        now [sufficient3]
          let s be real;
          thus abs (s - t) < min t (&1 - t)
          ==> (\t. &2 * t pow 3 - &3 * t pow 2 + &1) s = hermite_cutoff s
          proof
            assume abs (s - t) < min t (&1 - t) [hyp2];
            &2 * s pow 3 - &3 * s pow 2 + &1 =
            (if s <= &0
             then &1
             else if &1 <= s then &0 else &2 * s pow 3 - &3 * s pow 2 + &1) [sufficient4]
            proof
              cases;
              suppose s <= &0 [case_hyp];
                &2 * s pow 3 - &3 * s pow 2 + &1 = &1 [reduced] by ASM_REAL_ARITH_TAC, hyp2, case_hyp;
              qed by REWRITE_TAC, case_hyp, reduced;
              suppose ~(s <= &0) [case_hyp2];
                &2 * s pow 3 - &3 * s pow 2 + &1 =
                (if &1 <= s then &0 else &2 * s pow 3 - &3 * s pow 2 + &1) [reduced2]
                proof
                  cases;
                  suppose &1 <= s [case_hyp3];
                    &2 * s pow 3 - &3 * s pow 2 + &1 = &0 [reduced3] by ASM_REAL_ARITH_TAC, hyp2, case_hyp3;
                  qed by REWRITE_TAC, case_hyp3, reduced3;
                  suppose ~(&1 <= s) [case_hyp4];
                  qed by REWRITE_TAC, case_hyp4;
                end;
              qed by REWRITE_TAC, case_hyp2, reduced2;
            end;
          qed by REWRITE_TAC [hermite_cutoff], sufficient4;
        end;
      qed by X_GEN_TAC `s:real`, hyp, sufficient3;
      thus ((\t. &2 * t pow 3 - &3 * t pow 2 + &1) has_real_derivative
       &6 * t pow 2 - &6 * t)
      (atreal t)
      proof
        &2 * &3 * t pow (3 - 1) * &1 - &3 * &2 * t pow (2 - 1) * &1 + &0 =
        &6 * t pow 2 - &6 * t [sufficient2] by (CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC), hyp;
      qed by REAL_DIFF_TAC, hyp, sufficient2;
    end;
  end;
  (hermite_cutoff has_real_derivative &6 * t pow 2 - &6 * t) (atreal t)
  ==> (hermite_cutoff has_real_derivative &6 * t pow 2 - &6 * t)
      (atreal t) [second] by SIMP_TAC [];
  (&0 < min t (&1 - t) /\
   (forall x'.
        abs (x' - t) < min t (&1 - t)
        ==> (\t. &2 * t pow 3 - &3 * t pow 2 + &1) x' = hermite_cutoff x') /\
   ((\t. &2 * t pow 3 - &3 * t pow 2 + &1) has_real_derivative
    &6 * t pow 2 - &6 * t)
   (atreal t)
   ==> (hermite_cutoff has_real_derivative &6 * t pow 2 - &6 * t)
       (atreal t))
  ==> (hermite_cutoff has_real_derivative &6 * t pow 2 - &6 * t)
      (atreal t) [sufficient] by ANTS_TAC, hyp, first, second;
qed by MP_TAC
  (SPECL
     [`\t:real. &2 * t pow 3 - &3 * t pow 2 + &1`;
     `&6 * t pow 2 - &6 * t`;
     `hermite_cutoff`;
     `t:real`;
     `min t (&1 - t)`] HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL), hyp, sufficient;
|miz}));;

let HAS_REAL_DERIVATIVE_HERMITE_LEFT = Miz3_inline.prove
 (`!t. t < &0
       ==> (hermite_cutoff has_real_derivative (&0)) (atreal t)`,
  ("@binding:100/green.ml:2944:4:HAS_REAL_DERIVATIVE_HERMITE_LEFT:0", {miz|forall t. t < &0 ==> (hermite_cutoff has_real_derivative &0) (atreal t)
proof
  let t be real;
  assume t < &0 [hyp];
  &0 < --t /\
  (forall x'. abs (x' - t) < --t ==> (\t. &1) x' = hermite_cutoff x') /\
  ((\t. &1) has_real_derivative &0) (atreal t) [first]
  proof
    thus &0 < --t by ASM_REAL_ARITH_TAC, hyp;
    thus (forall x'. abs (x' - t) < --t ==> (\t. &1) x' = hermite_cutoff x') /\
    ((\t. &1) has_real_derivative &0) (atreal t)
    proof
      thus forall x'. abs (x' - t) < --t ==> (\t. &1) x' = hermite_cutoff x'
      proof
        now [sufficient2]
          let s be real;
          thus abs (s - t) < --t ==> (\t. &1) s = hermite_cutoff s
          proof
            assume abs (s - t) < --t [hyp2];
            &1 =
            (if s <= &0
             then &1
             else if &1 <= s then &0 else &2 * s pow 3 - &3 * s pow 2 + &1) [sufficient3]
            proof
              cases;
              suppose s <= &0 [case_hyp];
              qed by REWRITE_TAC, case_hyp;
              suppose ~(s <= &0) [case_hyp2];
                &1 = (if &1 <= s then &0 else &2 * s pow 3 - &3 * s pow 2 + &1) [reduced] by ASM_REAL_ARITH_TAC, hyp2, case_hyp2;
              qed by REWRITE_TAC, case_hyp2, reduced;
            end;
          qed by REWRITE_TAC [hermite_cutoff], sufficient3;
        end;
      qed by X_GEN_TAC `s:real`, hyp, sufficient2;
      thus ((\t. &1) has_real_derivative &0) (atreal t) by (REAL_DIFF_TAC THEN REFL_TAC), hyp;
    end;
  end;
  (hermite_cutoff has_real_derivative &0) (atreal t)
  ==> (hermite_cutoff has_real_derivative &0) (atreal t) [second] by SIMP_TAC [];
  (&0 < --t /\
   (forall x'. abs (x' - t) < --t ==> (\t. &1) x' = hermite_cutoff x') /\
   ((\t. &1) has_real_derivative &0) (atreal t)
   ==> (hermite_cutoff has_real_derivative &0) (atreal t))
  ==> (hermite_cutoff has_real_derivative &0) (atreal t) [sufficient] by ANTS_TAC, hyp, first, second;
qed by MP_TAC
  (SPECL
     [`\t:real. &1`;
     `&0:real`;
     `hermite_cutoff`;
     `t:real`;
     `-- t:real`] HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL), hyp, sufficient;
|miz}));;

let HAS_REAL_DERIVATIVE_HERMITE_RIGHT = Miz3_inline.prove
 (`!t. &1 < t
       ==> (hermite_cutoff has_real_derivative (&0)) (atreal t)`,
  ("@binding:100/green.ml:2960:4:HAS_REAL_DERIVATIVE_HERMITE_RIGHT:0", {miz|forall t. &1 < t ==> (hermite_cutoff has_real_derivative &0) (atreal t)
proof
  let t be real;
  assume &1 < t [hyp];
  &0 < t - &1 /\
  (forall x'. abs (x' - t) < t - &1 ==> (\t. &0) x' = hermite_cutoff x') /\
  ((\t. &0) has_real_derivative &0) (atreal t) [first]
  proof
    thus &0 < t - &1 by ASM_REAL_ARITH_TAC, hyp;
    thus (forall x'. abs (x' - t) < t - &1 ==> (\t. &0) x' = hermite_cutoff x') /\
    ((\t. &0) has_real_derivative &0) (atreal t)
    proof
      thus forall x'. abs (x' - t) < t - &1 ==> (\t. &0) x' = hermite_cutoff x'
      proof
        now [sufficient2]
          let s be real;
          thus abs (s - t) < t - &1 ==> (\t. &0) s = hermite_cutoff s
          proof
            assume abs (s - t) < t - &1 [hyp2];
            &0 =
            (if s <= &0
             then &1
             else if &1 <= s then &0 else &2 * s pow 3 - &3 * s pow 2 + &1) [sufficient3]
            proof
              cases;
              suppose s <= &0 [case_hyp];
                &0 = &1 [reduced] by ASM_REAL_ARITH_TAC, hyp2, case_hyp;
              qed by REWRITE_TAC, case_hyp, reduced;
              suppose ~(s <= &0) [case_hyp2];
                &0 = (if &1 <= s then &0 else &2 * s pow 3 - &3 * s pow 2 + &1) [reduced2]
                proof
                  cases;
                  suppose &1 <= s [case_hyp3];
                  qed by REWRITE_TAC, case_hyp3;
                  suppose ~(&1 <= s) [case_hyp4];
                    &0 = &2 * s pow 3 - &3 * s pow 2 + &1 [reduced3] by ASM_REAL_ARITH_TAC, hyp2, case_hyp4;
                  qed by REWRITE_TAC, case_hyp4, reduced3;
                end;
              qed by REWRITE_TAC, case_hyp2, reduced2;
            end;
          qed by REWRITE_TAC [hermite_cutoff], sufficient3;
        end;
      qed by X_GEN_TAC `s:real`, hyp, sufficient2;
      thus ((\t. &0) has_real_derivative &0) (atreal t) by (REAL_DIFF_TAC THEN REFL_TAC), hyp;
    end;
  end;
  (hermite_cutoff has_real_derivative &0) (atreal t)
  ==> (hermite_cutoff has_real_derivative &0) (atreal t) [second] by SIMP_TAC [];
  (&0 < t - &1 /\
   (forall x'. abs (x' - t) < t - &1 ==> (\t. &0) x' = hermite_cutoff x') /\
   ((\t. &0) has_real_derivative &0) (atreal t)
   ==> (hermite_cutoff has_real_derivative &0) (atreal t))
  ==> (hermite_cutoff has_real_derivative &0) (atreal t) [sufficient] by ANTS_TAC, hyp, first, second;
qed by MP_TAC
  (SPECL
     [`\t:real. &0:real`;
     `&0:real`;
     `hermite_cutoff`;
     `t:real`;
     `t - &1:real`] HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL), hyp, sufficient;
|miz}));;

let HAS_REAL_DERIVATIVE_HERMITE_AT_0 = Miz3_inline.prove
 (`(hermite_cutoff has_real_derivative (&0)) (atreal (&0))`,
  ("@binding:100/green.ml:2977:4:HAS_REAL_DERIVATIVE_HERMITE_AT_0:0", {miz|(hermite_cutoff has_real_derivative &0) (atreal (&0))
proof
  &0 < &1 [branch] by REAL_ARITH_TAC;
  ((\t. &1) has_real_derivative &0) (atreal (&0)) [branch2] by (REAL_DIFF_TAC THEN REFL_TAC);
  ((\t. &2 * t pow 3 - &3 * t pow 2 + &1) has_real_derivative &0)
  (atreal (&0)) [branch3]
  proof
    &2 * &3 * &0 pow (3 - 1) * &1 - &3 * &2 * &0 pow (2 - 1) * &1 + &0 = &0 [sufficient3] by (CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC);
  qed by REAL_DIFF_TAC, sufficient3;
  (\t. &1) (&0) = (\t. &2 * t pow 3 - &3 * t pow 2 + &1) (&0) [branch4] by REAL_ARITH_TAC;
  forall y.
      abs (y - &0) < &1
      ==> hermite_cutoff y = (\t. &1) y \/
          hermite_cutoff y = (\t. &2 * t pow 3 - &3 * t pow 2 + &1) y [branch5]
  proof
    now [sufficient4]
      let t be real;
      thus abs (t - &0) < &1
      ==> hermite_cutoff t = (\t. &1) t \/
          hermite_cutoff t = (\t. &2 * t pow 3 - &3 * t pow 2 + &1) t
      proof
        abs t < &1
        ==> hermite_cutoff t = &1 \/
            hermite_cutoff t = &2 * t pow 3 - &3 * t pow 2 + &1 [sufficient5]
        proof
          assume abs t < &1 [hyp];
          (if t <= &0
           then &1
           else if &1 <= t then &0 else &2 * t pow 3 - &3 * t pow 2 + &1) =
          &1 \/
          (if t <= &0
           then &1
           else if &1 <= t then &0 else &2 * t pow 3 - &3 * t pow 2 + &1) =
          &2 * t pow 3 - &3 * t pow 2 + &1 [sufficient6]
          proof
            cases;
            suppose t <= &0 [case_hyp];
              &1 = &1 \/ &1 = &2 * t pow 3 - &3 * t pow 2 + &1 [reduced] by (DISJ1_TAC THEN REFL_TAC), hyp, case_hyp;
            qed by REWRITE_TAC, case_hyp, reduced;
            suppose ~(t <= &0) [case_hyp2];
              (if &1 <= t then &0 else &2 * t pow 3 - &3 * t pow 2 + &1) = &1 \/
              (if &1 <= t then &0 else &2 * t pow 3 - &3 * t pow 2 + &1) =
              &2 * t pow 3 - &3 * t pow 2 + &1 [reduced2]
              proof
                cases;
                suppose &1 <= t [case_hyp3];
                  &0 = &1 \/ &0 = &2 * t pow 3 - &3 * t pow 2 + &1 [reduced3] by ASM_REAL_ARITH_TAC, hyp, case_hyp3;
                qed by REWRITE_TAC, case_hyp3, reduced3;
                suppose ~(&1 <= t) [case_hyp4];
                  &2 * t pow 3 - &3 * t pow 2 + &1 = &1 \/
                  &2 * t pow 3 - &3 * t pow 2 + &1 = &2 * t pow 3 - &3 * t pow 2 + &1 [reduced4] by (DISJ2_TAC THEN REFL_TAC), hyp, case_hyp2, case_hyp4;
                qed by REWRITE_TAC, case_hyp4, reduced4;
              end;
            qed by REWRITE_TAC, case_hyp2, reduced2;
          end;
        qed by REWRITE_TAC [hermite_cutoff], sufficient6;
      qed by REWRITE_TAC [REAL_SUB_RZERO], sufficient5;
    end;
  qed by X_GEN_TAC `t:real`, sufficient4;
  hermite_cutoff (&0) = (\t. &1) (&0) [branch6] by (REWRITE_TAC [hermite_cutoff] THEN REAL_ARITH_TAC);
  &0 < &1 /\
  ((\t. &1) has_real_derivative &0) (atreal (&0)) /\
  ((\t. &2 * t pow 3 - &3 * t pow 2 + &1) has_real_derivative &0)
  (atreal (&0)) /\
  (\t. &1) (&0) = (\t. &2 * t pow 3 - &3 * t pow 2 + &1) (&0) /\
  (forall y.
       abs (y - &0) < &1
       ==> hermite_cutoff y = (\t. &1) y \/
           hermite_cutoff y = (\t. &2 * t pow 3 - &3 * t pow 2 + &1) y) /\
  hermite_cutoff (&0) = (\t. &1) (&0) [sufficient2] by REPEAT CONJ_TAC, branch, branch2, branch3, branch4, branch5, branch6;
  exists f g d0.
      &0 < d0 /\
      (f has_real_derivative &0) (atreal (&0)) /\
      (g has_real_derivative &0) (atreal (&0)) /\
      f (&0) = g (&0) /\
      (forall y.
           abs (y - &0) < d0
           ==> hermite_cutoff y = f y \/ hermite_cutoff y = g y) /\
      hermite_cutoff (&0) = f (&0) [sufficient] by MAP_EVERY EXISTS_TAC
    [`\t:real. &1`;
    `\t:real. &2 * t pow 3 - &3 * t pow 2 + &1`;
    `&1`], sufficient2;
qed by MATCH_MP_TAC PIECEWISE_HAS_REAL_DERIVATIVE_LOCAL, sufficient;
|miz}));;

let HAS_REAL_DERIVATIVE_HERMITE_AT_1 = Miz3_inline.prove
 (`(hermite_cutoff has_real_derivative (&0)) (atreal (&1))`,
  ("@binding:100/green.ml:2992:4:HAS_REAL_DERIVATIVE_HERMITE_AT_1:0", {miz|(hermite_cutoff has_real_derivative &0) (atreal (&1))
proof
  &0 < &1 [branch] by REAL_ARITH_TAC;
  ((\t. &2 * t pow 3 - &3 * t pow 2 + &1) has_real_derivative &0)
  (atreal (&1)) [branch2]
  proof
    &2 * &3 * &1 pow (3 - 1) * &1 - &3 * &2 * &1 pow (2 - 1) * &1 + &0 = &0 [sufficient3] by (CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC);
  qed by REAL_DIFF_TAC, sufficient3;
  ((\t. &0) has_real_derivative &0) (atreal (&1)) [branch3] by (REAL_DIFF_TAC THEN REFL_TAC);
  (\t. &2 * t pow 3 - &3 * t pow 2 + &1) (&1) = (\t. &0) (&1) [branch4] by REAL_ARITH_TAC;
  forall y.
      abs (y - &1) < &1
      ==> hermite_cutoff y = (\t. &2 * t pow 3 - &3 * t pow 2 + &1) y \/
          hermite_cutoff y = (\t. &0) y [branch5]
  proof
    now [sufficient4]
      let t be real;
      thus abs (t - &1) < &1
      ==> hermite_cutoff t = (\t. &2 * t pow 3 - &3 * t pow 2 + &1) t \/
          hermite_cutoff t = (\t. &0) t
      proof
        assume abs (t - &1) < &1 [hyp];
        (if t <= &0
         then &1
         else if &1 <= t then &0 else &2 * t pow 3 - &3 * t pow 2 + &1) =
        &2 * t pow 3 - &3 * t pow 2 + &1 \/
        (if t <= &0
         then &1
         else if &1 <= t then &0 else &2 * t pow 3 - &3 * t pow 2 + &1) =
        &0 [sufficient5]
        proof
          cases;
          suppose t <= &0 [case_hyp];
            &1 = &2 * t pow 3 - &3 * t pow 2 + &1 \/ &1 = &0 [reduced] by (DISJ1_TAC THEN ASM_REAL_ARITH_TAC), hyp, case_hyp;
          qed by REWRITE_TAC, case_hyp, reduced;
          suppose ~(t <= &0) [case_hyp2];
            (if &1 <= t then &0 else &2 * t pow 3 - &3 * t pow 2 + &1) =
            &2 * t pow 3 - &3 * t pow 2 + &1 \/
            (if &1 <= t then &0 else &2 * t pow 3 - &3 * t pow 2 + &1) = &0 [reduced2]
            proof
              cases;
              suppose &1 <= t [case_hyp3];
                &0 = &2 * t pow 3 - &3 * t pow 2 + &1 \/ &0 = &0 [reduced3] by (DISJ2_TAC THEN REAL_ARITH_TAC), hyp, case_hyp2, case_hyp3;
              qed by REWRITE_TAC, case_hyp3, reduced3;
              suppose ~(&1 <= t) [case_hyp4];
                &2 * t pow 3 - &3 * t pow 2 + &1 = &2 * t pow 3 - &3 * t pow 2 + &1 \/
                &2 * t pow 3 - &3 * t pow 2 + &1 = &0 [reduced4] by (DISJ1_TAC THEN REFL_TAC), hyp, case_hyp2, case_hyp4;
              qed by REWRITE_TAC, case_hyp4, reduced4;
            end;
          qed by REWRITE_TAC, case_hyp2, reduced2;
        end;
      qed by REWRITE_TAC [hermite_cutoff], sufficient5;
    end;
  qed by X_GEN_TAC `t:real`, sufficient4;
  hermite_cutoff (&1) = (\t. &2 * t pow 3 - &3 * t pow 2 + &1) (&1) [branch6] by (REWRITE_TAC [hermite_cutoff] THEN REAL_ARITH_TAC);
  &0 < &1 /\
  ((\t. &2 * t pow 3 - &3 * t pow 2 + &1) has_real_derivative &0)
  (atreal (&1)) /\
  ((\t. &0) has_real_derivative &0) (atreal (&1)) /\
  (\t. &2 * t pow 3 - &3 * t pow 2 + &1) (&1) = (\t. &0) (&1) /\
  (forall y.
       abs (y - &1) < &1
       ==> hermite_cutoff y = (\t. &2 * t pow 3 - &3 * t pow 2 + &1) y \/
           hermite_cutoff y = (\t. &0) y) /\
  hermite_cutoff (&1) = (\t. &2 * t pow 3 - &3 * t pow 2 + &1) (&1) [sufficient2] by REPEAT CONJ_TAC, branch, branch2, branch3, branch4, branch5, branch6;
  exists f g d0.
      &0 < d0 /\
      (f has_real_derivative &0) (atreal (&1)) /\
      (g has_real_derivative &0) (atreal (&1)) /\
      f (&1) = g (&1) /\
      (forall y.
           abs (y - &1) < d0
           ==> hermite_cutoff y = f y \/ hermite_cutoff y = g y) /\
      hermite_cutoff (&1) = f (&1) [sufficient] by MAP_EVERY EXISTS_TAC
    [`\t:real. &2 * t pow 3 - &3 * t pow 2 + &1`;
    `\t:real. &0`;
    `&1`], sufficient2;
qed by MATCH_MP_TAC PIECEWISE_HAS_REAL_DERIVATIVE_LOCAL, sufficient;
|miz}));;

let HAS_REAL_DERIVATIVE_HERMITE_EXPLICIT = Miz3_inline.prove
 (`!t. (hermite_cutoff has_real_derivative hermite_cutoff_deriv t) (atreal t)`,
  ("@binding:100/green.ml:3008:4:HAS_REAL_DERIVATIVE_HERMITE_EXPLICIT:0", {miz|!t. ((hermite_cutoff has_real_derivative hermite_cutoff_deriv t) (atreal t))
proof
  let t be real;
  (hermite_cutoff has_real_derivative
   (if t <= &0 then &0 else if &1 <= t then &0 else &6 * t pow 2 - &6 * t))
  (atreal t) [sufficient]
  proof
    cases;
    suppose t <= &0 [case_hyp];
      (hermite_cutoff has_real_derivative &0) (atreal t) [reduced]
      proof
        cases;
        suppose t = &0 [case_hyp2];
        qed by ASM_REWRITE_TAC [HAS_REAL_DERIVATIVE_HERMITE_AT_0], case_hyp2;
        suppose ~(t = &0) [case_hyp3];
          t < &0 [sufficient2] by ASM_REAL_ARITH_TAC, case_hyp, case_hyp3;
        qed by MATCH_MP_TAC HAS_REAL_DERIVATIVE_HERMITE_LEFT, sufficient2;
      end;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~(t <= &0) [case_hyp4];
      (hermite_cutoff has_real_derivative
       (if &1 <= t then &0 else &6 * t pow 2 - &6 * t))
      (atreal t) [reduced2]
      proof
        cases;
        suppose &1 <= t [case_hyp5];
          (hermite_cutoff has_real_derivative &0) (atreal t) [reduced3]
          proof
            cases;
            suppose t = &1 [case_hyp6];
            qed by ASM_REWRITE_TAC [HAS_REAL_DERIVATIVE_HERMITE_AT_1], case_hyp6;
            suppose ~(t = &1) [case_hyp7];
              &1 < t [sufficient3] by ASM_REAL_ARITH_TAC, case_hyp5, case_hyp7;
            qed by MATCH_MP_TAC HAS_REAL_DERIVATIVE_HERMITE_RIGHT, sufficient3;
          end;
        qed by REWRITE_TAC, case_hyp5, reduced3;
        suppose ~(&1 <= t) [case_hyp8];
          &0 < t /\ t < &1 [sufficient4] by ASM_REAL_ARITH_TAC, case_hyp4, case_hyp8;
          (hermite_cutoff has_real_derivative &6 * t pow 2 - &6 * t) (atreal t) [reduced4] by MATCH_MP_TAC HAS_REAL_DERIVATIVE_HERMITE_INTERIOR, sufficient4;
        qed by REWRITE_TAC, case_hyp8, reduced4;
      end;
    qed by REWRITE_TAC, case_hyp4, reduced2;
  end;
qed by REWRITE_TAC [hermite_cutoff_deriv], sufficient;
|miz}));;

let POLY_CONTINUOUS_REAL1 = Miz3_inline.prove
 (`(\x:real^1. lift(&6 * drop x pow 2 - &6 * drop x)) continuous_on s`,
  ("@binding:100/green.ml:3024:4:POLY_CONTINUOUS_REAL1:0", {miz|parameter s be real^1->bool;
(\x. lift (&6 * drop x pow 2 - &6 * drop x)) continuous_on s
proof
  exists s'.
      (\x. lift (&6 * drop x pow 2 - &6 * drop x)) continuous_on s' /\
      s SUBSET s' [sufficient]
  proof
    take (:real^1);
    (\x. lift (&6 * drop x pow 2 - &6 * drop x)) =
    (\x. &6 % lift (x dot x) - &6 % x) [first]
    proof
      forall x.
          lift (&6 * drop x pow 2 - &6 * drop x) =
          &6 % lift (x dot x) - &6 % x [sufficient3]
      proof
        let x be real^1;
      qed by SIMP_TAC
        [CART_EQ;
        DIMINDEX_1;
        FORALL_1;
        VECTOR_SUB_COMPONENT;
        VECTOR_MUL_COMPONENT;
        lift;
        LAMBDA_BETA;
        LE_REFL;
        DOT_1;
        drop;
        REAL_POW_2];
    qed by REWRITE_TAC [FUN_EQ_THM], sufficient3;
    (\x. &6 % lift (x dot x) - &6 % x) continuous_on (:real^1) [second]
    proof
      (\x. &6 % lift (x dot x)) continuous_on (:real^1) /\
      (\x. &6 % x) continuous_on (:real^1) [sufficient4]
      proof
        thus (\x. &6 % lift (x dot x)) continuous_on (:real^1)
        proof
          (\x. x) continuous_on (:real^1) /\ (\x. x) continuous_on (:real^1) [sufficient7] by REWRITE_TAC [CONTINUOUS_ON_ID];
          (\x. lift (x dot x)) continuous_on (:real^1) [sufficient6] by MATCH_MP_TAC CONTINUOUS_ON_LIFT_DOT2, sufficient7;
        qed by MATCH_MP_TAC CONTINUOUS_ON_CMUL, sufficient6;
        thus (\x. &6 % x) continuous_on (:real^1)
        proof
          (\x. x) continuous_on (:real^1) [sufficient5] by REWRITE_TAC [CONTINUOUS_ON_ID];
        qed by MATCH_MP_TAC CONTINUOUS_ON_CMUL, sufficient5;
      end;
    qed by MATCH_MP_TAC CONTINUOUS_ON_SUB, sufficient4;
    (\x. lift (&6 * drop x pow 2 - &6 * drop x)) continuous_on (:real^1) [sufficient2] by SUBGOAL_THEN
      `(\x:real^1. lift(&6 * drop x pow 2 - &6 * drop x)) =
         (\x. &6 % lift(x dot x) - &6 % x)`
      SUBST1_TAC, first, second;
  qed by REWRITE_TAC [SUBSET_UNIV], sufficient2;
qed by MATCH_MP_TAC CONTINUOUS_ON_SUBSET, sufficient;
|miz}));;

let HERMITE_CUTOFF_DERIV_CONTINUOUS = Miz3_inline.prove
 (`(lift o hermite_cutoff_deriv o drop) continuous_on (:real^1)`,
  ("@binding:100/green.ml:3043:4:HERMITE_CUTOFF_DERIV_CONTINUOUS:0", {miz|lift o hermite_cutoff_deriv o drop continuous_on (:real^1)
proof
  lift o hermite_cutoff_deriv o drop =
  (\x.
       if drop x <= &0
       then vec 0
       else if drop x <= &1
            then lift (&6 * drop x pow 2 - &6 * drop x)
            else vec 0) [first]
  proof
    forall x.
        lift
        (if drop x <= &0
         then &0
         else if &1 <= drop x then &0 else &6 * drop x pow 2 - &6 * drop x) =
        (if drop x <= &0
         then vec 0
         else if drop x <= &1
              then lift (&6 * drop x pow 2 - &6 * drop x)
              else vec 0) [sufficient]
    proof
      let x be real^1;
      cases;
      suppose drop x <= &0 [case_hyp];
      qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [LIFT_NUM]), case_hyp;
      suppose ~(drop x <= &0) [case_hyp2];
        lift (if &1 <= drop x then &0 else &6 * drop x pow 2 - &6 * drop x) =
        (if drop x <= &1 then lift (&6 * drop x pow 2 - &6 * drop x) else vec 0) [sufficient2]
        proof
          cases;
          suppose &1 <= drop x [case_hyp3];
            vec 0 =
            (if drop x <= &1 then lift (&6 * drop x pow 2 - &6 * drop x) else vec 0) [sufficient3]
            proof
              cases;
              suppose drop x <= &1 [case_hyp4];
                drop x = &1 [first2] by ASM_REAL_ARITH_TAC, case_hyp3, case_hyp4;
                vec 0 = lift (&6 * &1 pow 2 - &6 * &1) [second] by (CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC [LIFT_NUM]), case_hyp2, case_hyp3, case_hyp4;
                vec 0 = lift (&6 * drop x pow 2 - &6 * drop x) [reduced2] by SUBGOAL_THEN `drop(x:real^1) = &1` SUBST1_TAC, case_hyp2, case_hyp3, case_hyp4, first2, second;
              qed by REWRITE_TAC, case_hyp4, reduced2;
              suppose ~(drop x <= &1) [case_hyp5];
              qed by REWRITE_TAC, case_hyp5;
            end;
          qed by ASM_REWRITE_TAC [LIFT_NUM], case_hyp2, case_hyp3, sufficient3;
          suppose ~(&1 <= drop x) [case_hyp6];
            lift (&6 * drop x pow 2 - &6 * drop x) =
            (if drop x <= &1 then lift (&6 * drop x pow 2 - &6 * drop x) else vec 0) [sufficient4]
            proof
              cases;
              suppose drop x <= &1 [case_hyp7];
              qed by REWRITE_TAC, case_hyp7;
              suppose ~(drop x <= &1) [case_hyp8];
                lift (&6 * drop x pow 2 - &6 * drop x) = vec 0 [reduced3] by ASM_REAL_ARITH_TAC, case_hyp6, case_hyp8;
              qed by REWRITE_TAC, case_hyp8, reduced3;
            end;
          qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp6, sufficient4;
        end;
        lift (if &1 <= drop x then &0 else &6 * drop x pow 2 - &6 * drop x) =
        (if false
         then vec 0
         else if drop x <= &1
              then lift (&6 * drop x pow 2 - &6 * drop x)
              else vec 0) [reduced] by REWRITE_TAC [LIFT_NUM], sufficient2;
      qed by REWRITE_TAC, case_hyp2, reduced;
    end;
  qed by REWRITE_TAC [FUN_EQ_THM; o_THM; hermite_cutoff_deriv], sufficient;
  (\x.
       if drop x <= &0
       then vec 0
       else if drop x <= &1
            then lift (&6 * drop x pow 2 - &6 * drop x)
            else vec 0) continuous_on
  (:real^1) [second2]
  proof
    (\x. (vec :num->real^1) 0) continuous_on
    {x | x IN (:real^1) /\ drop x <= &0} [branch] by REWRITE_TAC [CONTINUOUS_ON_CONST];
    (\x.
         if drop x <= &1
         then lift (&6 * drop x pow 2 - &6 * drop x)
         else vec 0) continuous_on
    {x | x IN (:real^1) /\ &0 <= drop x} [branch2]
    proof
      (\x. lift (&6 * drop x pow 2 - &6 * drop x)) continuous_on
      {x | x IN {x | x IN (:real^1) /\ &0 <= drop x} /\ drop x <= &1} [branch3] by REWRITE_TAC [POLY_CONTINUOUS_REAL1];
      (\x. (vec :num->real^1) 0) continuous_on
      {x | x IN {x | x IN (:real^1) /\ &0 <= drop x} /\ &1 <= drop x} [branch4] by REWRITE_TAC [CONTINUOUS_ON_CONST];
      lift o drop continuous_on {x | x IN (:real^1) /\ &0 <= drop x} [branch5]
      proof
        exists s.
            lift o drop continuous_on s /\
            {x | x IN (:real^1) /\ &0 <= drop x} SUBSET s [sufficient7]
        proof
          take (:real^1);
        qed by REWRITE_TAC [SUBSET_UNIV; o_DEF; LIFT_DROP; CONTINUOUS_ON_ID];
      qed by MATCH_MP_TAC CONTINUOUS_ON_SUBSET, sufficient7;
      forall x.
          x IN {x | x IN (:real^1) /\ &0 <= drop x} /\ drop x = &1
          ==> lift (&6 * drop x pow 2 - &6 * drop x) = vec 0 [branch6]
      proof
        forall x.
            x IN {x | x IN (:real^1) /\ &0 <= drop x} /\ drop x = &1
            ==> lift (&6 * &1 pow 2 - &6 * &1) = vec 0 [sufficient8] by (CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC [LIFT_NUM]);
      qed by SIMP_TAC [], sufficient8;
      (\x. lift (&6 * drop x pow 2 - &6 * drop x)) continuous_on
      {x | x IN {x | x IN (:real^1) /\ &0 <= drop x} /\ drop x <= &1} /\
      (\x. (vec 0 :real^1)) continuous_on
      {x | x IN {x | x IN (:real^1) /\ &0 <= drop x} /\ &1 <= drop x} /\
      lift o drop continuous_on {x | x IN (:real^1) /\ &0 <= drop x} /\
      (forall x.
           x IN {x | x IN (:real^1) /\ &0 <= drop x} /\ drop x = &1
           ==> lift (&6 * drop x pow 2 - &6 * drop x) = (vec 0 :real^1)) [sufficient6] by REPEAT CONJ_TAC, branch3, branch4, branch5, branch6;
    qed by MATCH_MP_TAC CONTINUOUS_ON_CASES_LE, sufficient6;
    lift o drop continuous_on (:real^1) [branch7] by REWRITE_TAC [o_DEF; LIFT_DROP; CONTINUOUS_ON_ID];
    forall x.
        x IN (:real^1) /\ drop x = &0
        ==> vec 0 =
            (if drop x <= &1
             then lift (&6 * drop x pow 2 - &6 * drop x)
             else vec 0) [branch8]
    proof
      forall x.
          x IN (:real^1) /\ drop x = &0
          ==> vec 0 =
              (if &0 <= &1 then lift (&6 * &0 pow 2 - &6 * &0) else vec 0) [sufficient9] by (CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC [LIFT_NUM]);
    qed by SIMP_TAC [], sufficient9;
    (\x. (vec 0 :real^1)) continuous_on
    {x | x IN (:real^1) /\ drop x <= &0} /\
    (\x.
         if drop x <= &1
         then lift (&6 * drop x pow 2 - &6 * drop x)
         else (vec 0 :real^1)) continuous_on
    {x | x IN (:real^1) /\ &0 <= drop x} /\
    lift o drop continuous_on (:real^1) /\
    (forall x.
         x IN (:real^1) /\ drop x = &0
         ==> (vec 0 :real^1) =
             (if drop x <= &1
              then lift (&6 * drop x pow 2 - &6 * drop x)
              else (vec 0 :real^1))) [sufficient5] by REPEAT CONJ_TAC, branch, branch2, branch7, branch8;
  qed by MATCH_MP_TAC CONTINUOUS_ON_CASES_LE, sufficient5;
qed by SUBGOAL_THEN
  `(lift o hermite_cutoff_deriv o drop) =
     (\x:real^1. if drop x <= &0 then vec 0
                 else if drop x <= &1
                 then lift(&6 * drop x pow 2 - &6 * drop x)
                 else vec 0)`
  SUBST1_TAC, first, second2;
|miz}));;

let HERMITE_CUTOFF_DIFFERENTIABLE = Miz3_inline.prove
 (`!x:real^1. (lift o hermite_cutoff o drop) differentiable (at x)`,
  ("@binding:100/green.ml:3081:4:HERMITE_CUTOFF_DIFFERENTIABLE:0", {miz|forall x. lift o hermite_cutoff o drop differentiable at x
proof
  let x be real^1;
  exists f'. (lift o hermite_cutoff o drop has_derivative f') (at x) [sufficient]
  proof
    take \(v :real^1). hermite_cutoff_deriv (drop x) % (v :real^1);
    (hermite_cutoff has_real_derivative hermite_cutoff_deriv (drop x))
    (atreal (drop x))
    ==> (lift o hermite_cutoff o drop has_derivative
         (\v. hermite_cutoff_deriv (drop x) % v))
        (at x) [sufficient2] by REWRITE_TAC [HAS_REAL_FRECHET_DERIVATIVE_AT; o_DEF; LIFT_DROP];
  qed by MP_TAC (SPEC `drop x` HAS_REAL_DERIVATIVE_HERMITE_EXPLICIT), sufficient2;
qed by REWRITE_TAC [differentiable], sufficient;
|miz}));;

let HERMITE_CUTOFF_DIFFERENTIABLE_ON = Miz3_inline.prove
 (`!s. (lift o hermite_cutoff o drop) differentiable_on s`,
  ("@binding:100/green.ml:3088:4:HERMITE_CUTOFF_DIFFERENTIABLE_ON:0", {miz|forall s. lift o hermite_cutoff o drop differentiable_on s
proof
  forall s x.
      x IN s
      ==> lift o hermite_cutoff o drop differentiable at x within s [sufficient]
  proof
    let s be real^1->bool;
    let x be real^1;
    assume x IN s [hyp];
    lift o hermite_cutoff o drop differentiable at x [sufficient2] by REWRITE_TAC [HERMITE_CUTOFF_DIFFERENTIABLE];
  qed by MATCH_MP_TAC DIFFERENTIABLE_AT_WITHIN, sufficient2;
qed by REWRITE_TAC [differentiable_on], sufficient;
|miz}));;

let HERMITE_CUTOFF_CONTINUOUS = Miz3_inline.prove
 (`(lift o hermite_cutoff o drop) continuous_on (:real^1)`,
  ("@binding:100/green.ml:3095:4:HERMITE_CUTOFF_CONTINUOUS:0", {miz|lift o hermite_cutoff o drop continuous_on (:real^1)
proof
  lift o hermite_cutoff o drop differentiable_on (:real^1) [sufficient] by REWRITE_TAC [HERMITE_CUTOFF_DIFFERENTIABLE_ON];
qed by MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_ON, sufficient;
|miz}));;

(* Chain rule for hermite_cutoff composed with phi(z) = (norm z^2 - R^2)/c   *)
let HERMITE_CUTOFF_CHI_HAS_DERIVATIVE = Miz3_inline.prove
 (`!R c (z:complex).
     &0 < c
     ==> ((\z'. lift(hermite_cutoff((norm z' pow 2 - R pow 2) / c)))
          has_derivative
          (\h:complex. lift(hermite_cutoff_deriv((norm z pow 2 - R pow 2) / c) *
                            (&2 * (z dot h)) / c))) (at z)`,
  ("@binding:100/green.ml:3101:4:HERMITE_CUTOFF_CHI_HAS_DERIVATIVE:0", {miz|!R c (z:real^2). (&0 < c
==> ((\z'. lift (hermite_cutoff ((norm z' pow 2 - R pow 2) / c))) has_derivative
     (\h.
          lift
          (hermite_cutoff_deriv ((norm z pow 2 - R pow 2) / c) *
           (&2 * (z dot h)) / c)))
    (at z))
proof
  let R c be real;
  let z be real^2;
  assume &0 < c [hyp];
  (\z'.
       lift
       (hermite_cutoff (((norm :real^2->real) z' pow 2 - R pow 2) / c))) =
  (lift o hermite_cutoff o drop) o
  (\z'. lift (((norm :real^2->real) z' pow 2 - R pow 2) / c)) [first] by REWRITE_TAC [FUN_EQ_THM; o_DEF; LIFT_DROP];
  ((lift o hermite_cutoff o drop) o
   (\z'. lift ((norm z' pow 2 - R pow 2) / c)) has_derivative
   (\h.
        lift
        (hermite_cutoff_deriv ((norm z pow 2 - R pow 2) / c) *
         (&2 * (z dot h)) / c)))
  (at z) [second]
  proof
    (\h.
         lift
         (hermite_cutoff_deriv ((norm z pow 2 - R pow 2) / c) *
          (&2 * (z dot h)) / c)) =
    (\h.
         hermite_cutoff_deriv ((norm z pow 2 - R pow 2) / c) %
         lift ((&2 * (z dot h)) / c)) [first2]
    proof
      forall x.
          lift
          (hermite_cutoff_deriv ((norm z pow 2 - R pow 2) / c) *
           (&2 * (z dot x)) / c) =
          hermite_cutoff_deriv ((norm z pow 2 - R pow 2) / c) %
          lift ((&2 * (z dot x)) / c) [sufficient]
      proof
        let x be real^2;
      qed by SIMP_TAC
        [CART_EQ;
        DIMINDEX_1;
        FORALL_1;
        VECTOR_MUL_COMPONENT;
        lift;
        LAMBDA_BETA;
        LE_REFL];
    qed by REWRITE_TAC [FUN_EQ_THM], sufficient;
    ((lift o hermite_cutoff o drop) o
     (\z'. lift ((norm z' pow 2 - R pow 2) / c)) has_derivative
     (\h.
          hermite_cutoff_deriv ((norm z pow 2 - R pow 2) / c) %
          lift ((&2 * (z dot h)) / c)))
    (at z) [second2]
    proof
      (\h.
           hermite_cutoff_deriv ((norm z pow 2 - R pow 2) / c) %
           lift ((&2 * (z dot h)) / c)) =
      (\v. hermite_cutoff_deriv ((norm z pow 2 - R pow 2) / c) % v) o
      (\h. lift ((&2 * (z dot h)) / c)) [first3] by REWRITE_TAC [FUN_EQ_THM; o_DEF];
      ((lift o hermite_cutoff o drop) o
       (\z'. lift ((norm z' pow 2 - R pow 2) / c)) has_derivative
       (\v. hermite_cutoff_deriv ((norm z pow 2 - R pow 2) / c) % v) o
       (\h. lift ((&2 * (z dot h)) / c)))
      (at z) [second3]
      proof
        ((\z'. lift ((norm z' pow 2 - R pow 2) / c)) has_derivative
         (\h. lift ((&2 * (z dot h)) / c)))
        (at z) /\
        (lift o hermite_cutoff o drop has_derivative
         (\v. hermite_cutoff_deriv ((norm z pow 2 - R pow 2) / c) % v))
        (at ((\z'. lift ((norm z' pow 2 - R pow 2) / c)) z)) [sufficient2]
        proof
          thus ((\z'. lift ((norm z' pow 2 - R pow 2) / c)) has_derivative
           (\h. lift ((&2 * (z dot h)) / c)))
          (at z)
          proof
            (\z'. lift (((norm :real^2->real) z' pow 2 - R pow 2) / c)) =
            (\z'.
                 inv c % lift ((norm :real^2->real) z' pow 2) +
                 lift (--(R pow 2 / c))) [first4]
            proof
              forall x.
                  lift (((norm :real^2->real) x pow 2 - R pow 2) / c) =
                  inv c % lift ((norm :real^2->real) x pow 2) +
                  lift (--(R pow 2 / c)) [sufficient4]
              proof
                let x be real^2;
                &0 < c
                ==> (norm x pow 2 - R pow 2) / c =
                    inv c * norm x pow 2 + --(R pow 2 / c) [sufficient6] by CONV_TAC REAL_FIELD;
                (norm x pow 2 - R pow 2) / c = inv c * norm x pow 2 + --(R pow 2 / c) [sufficient5] by MATCH_MP_TAC, sufficient6, hyp;
              qed by SIMP_TAC
                [CART_EQ;
                DIMINDEX_1;
                FORALL_1;
                VECTOR_MUL_COMPONENT;
                VECTOR_ADD_COMPONENT;
                lift;
                LAMBDA_BETA;
                LE_REFL], hyp, sufficient5;
            qed by REWRITE_TAC [FUN_EQ_THM], sufficient4;
            ((\z'. inv c % lift (norm z' pow 2) + lift (--(R pow 2 / c))) has_derivative
             (\h. lift ((&2 * (z dot h)) / c)))
            (at z) [second4]
            proof
              (\h. lift ((&2 * (z dot h)) / c)) =
              (\h. inv c % (\h. &2 % lift (z dot h)) h + (\h. vec 0) h) [first5]
              proof
                forall x.
                    lift ((&2 * (z dot x)) / c) = inv c % &2 % lift (z dot x) + vec 0 [sufficient7]
                proof
                  let x be real^2;
                  (&2 * (z dot x)) * inv c = (inv c * &2) * (z dot x) + &0 [sufficient8] by REAL_ARITH_TAC, hyp;
                qed by SIMP_TAC
                  [CART_EQ;
                  DIMINDEX_1;
                  FORALL_1;
                  VECTOR_MUL_COMPONENT;
                  VECTOR_ADD_COMPONENT;
                  VEC_COMPONENT;
                  lift;
                  LAMBDA_BETA;
                  LE_REFL;
                  real_div;
                  REAL_MUL_ASSOC], hyp, sufficient8;
              qed by REWRITE_TAC [FUN_EQ_THM], sufficient7;
              ((\z'. inv c % lift (norm z' pow 2) + lift (--(R pow 2 / c))) has_derivative
               (\h. inv c % (\h. &2 % lift (z dot h)) h + (\h. vec 0) h))
              (at z) [second5]
              proof
                ((\z'. lift (norm z' pow 2)) has_derivative (\h. &2 % lift (z dot h)))
                (at z) [sufficient11] by REWRITE_TAC [HAS_DERIVATIVE_SQNORM_AT];
                ((\z'. inv c % lift (norm z' pow 2)) has_derivative
                 (\h. inv c % &2 % lift (z dot h)))
                (at z) [sufficient10] by MATCH_MP_TAC HAS_DERIVATIVE_CMUL, sufficient11;
                ((\z'. inv c % lift (norm z' pow 2)) has_derivative
                 (\h. inv c % (\h. &2 % lift (z dot h)) h))
                (at z) /\
                ((\z'. lift (--(R pow 2 / c))) has_derivative (\h. vec 0)) (at z) [sufficient9] by REWRITE_TAC [HAS_DERIVATIVE_CONST], sufficient10;
              qed by MATCH_MP_TAC HAS_DERIVATIVE_ADD, sufficient9;
            qed by SUBGOAL_THEN
              `(\h:complex. lift((&2 * (z dot h)) / c)) =
                   (\h. inv(c) % (\h. &2 % lift(z dot h)) h + (\h:complex. vec 0) h)`
              SUBST1_TAC, hyp, first5, second5;
          qed by SUBGOAL_THEN
            `(\z':complex. lift((norm z' pow 2 - R pow 2) / c)) =
                 (\z'. inv(c) % lift(norm z' pow 2) + lift(--(R pow 2 / c)))`
            SUBST1_TAC, hyp, first4, second4;
          thus (lift o hermite_cutoff o drop has_derivative
           (\v. hermite_cutoff_deriv ((norm z pow 2 - R pow 2) / c) % v))
          (at ((\z'. lift ((norm z' pow 2 - R pow 2) / c)) z))
          proof
            (hermite_cutoff has_real_derivative
             hermite_cutoff_deriv ((norm z pow 2 - R pow 2) / c))
            (atreal ((norm z pow 2 - R pow 2) / c))
            ==> (lift o hermite_cutoff o drop has_derivative
                 (\v. hermite_cutoff_deriv ((norm z pow 2 - R pow 2) / c) % v))
                (at ((\z'. lift ((norm z' pow 2 - R pow 2) / c)) z)) [sufficient3] by REWRITE_TAC [HAS_REAL_FRECHET_DERIVATIVE_AT; o_DEF; LIFT_DROP];
          qed by MP_TAC
            (SPEC `(norm(z:complex) pow 2 - R pow 2) / c`
               HAS_REAL_DERIVATIVE_HERMITE_EXPLICIT), hyp, sufficient3;
        end;
      qed by MATCH_MP_TAC DIFF_CHAIN_AT, sufficient2;
    qed by SUBGOAL_THEN
      `(\h:complex. hermite_cutoff_deriv((norm(z:complex) pow 2 - R pow 2) / c) %
              lift((&2 * (z dot h)) / c)) =
         (\v:real^1. hermite_cutoff_deriv((norm z pow 2 - R pow 2) / c) % v) o
         (\h:complex. lift((&2 * (z dot h)) / c))`
      SUBST1_TAC, hyp, first3, second3;
  qed by SUBGOAL_THEN
    `(\h:complex. lift(hermite_cutoff_deriv((norm z pow 2 - R pow 2) / c) *
                         (&2 * (z dot h)) / c)) =
       (\h. hermite_cutoff_deriv((norm(z:complex) pow 2 - R pow 2) / c) %
            lift((&2 * (z dot h)) / c))`
    SUBST1_TAC, hyp, first2, second2;
qed by SUBGOAL_THEN
  `(\z':complex. lift(hermite_cutoff((norm z' pow 2 - R pow 2) / c))) =
     (lift o hermite_cutoff o drop) o
     (\z':complex. lift((norm z' pow 2 - R pow 2) / c))`
  SUBST1_TAC, hyp, first, second;
|miz}));;

(* Helper lemmas for continuity of composed functions                        *)
let HERMITE_CUTOFF_LE_0 = Miz3_inline.prove
 (`!t. t <= &0 ==> hermite_cutoff t = &1`,
  ("@binding:100/green.ml:3160:4:HERMITE_CUTOFF_LE_0:0", {miz|forall t. t <= &0 ==> hermite_cutoff t = &1
proof
  let t be real;
  assume t <= &0 [hyp];
qed by (REWRITE_TAC [hermite_cutoff] THEN ASM_REWRITE_TAC []), hyp;
|miz}));;

let HERMITE_CUTOFF_GE_1 = Miz3_inline.prove
 (`!t. &1 <= t ==> hermite_cutoff t = &0`,
  ("@binding:100/green.ml:3166:4:HERMITE_CUTOFF_GE_1:0", {miz|forall t. &1 <= t ==> hermite_cutoff t = &0
proof
  let t be real;
  assume &1 <= t [hyp];
  (if t <= &0
   then &1
   else if &1 <= t then &0 else &2 * t pow 3 - &3 * t pow 2 + &1) =
  &0 [sufficient]
  proof
    cases;
    suppose t <= &0 [case_hyp];
      &1 = &0 [reduced] by ASM_REAL_ARITH_TAC, hyp, case_hyp;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~(t <= &0) [case_hyp2];
    qed by ASM_REWRITE_TAC [], hyp, case_hyp2;
  end;
qed by REWRITE_TAC [hermite_cutoff], sufficient;
|miz}));;

let HERMITE_CUTOFF_NONNEG = Miz3_inline.prove
 (`!t. &0 <= hermite_cutoff t`,
  ("@binding:100/green.ml:3172:4:HERMITE_CUTOFF_NONNEG:0", {miz|forall t. &0 <= hermite_cutoff t
proof
  let t be real;
  cases;
  suppose t <= &0 [case_hyp];
  qed by (ASM_SIMP_TAC [HERMITE_CUTOFF_LE_0] THEN REAL_ARITH_TAC), case_hyp;
  suppose ~(t <= &0) [case_hyp2];
    cases;
    suppose &1 <= t [case_hyp3];
    qed by (ASM_SIMP_TAC [HERMITE_CUTOFF_GE_1] THEN REAL_ARITH_TAC), case_hyp2, case_hyp3;
    suppose ~(&1 <= t) [case_hyp4];
      &2 * t pow 3 - &3 * t pow 2 + &1 = (&1 - t) pow 2 * (&1 + &2 * t) [first] by CONV_TAC REAL_RING, case_hyp2, case_hyp4;
      &0 <= (&1 - t) pow 2 * (&1 + &2 * t) [second]
      proof
        &0 <= (&1 - t) pow 2 /\ &0 <= &1 + &2 * t [sufficient3]
        proof
          thus &0 <= (&1 - t) pow 2
          proof
            &0 <= &1 - t [sufficient4] by ASM_REAL_ARITH_TAC, case_hyp4;
          qed by MATCH_MP_TAC REAL_POW_LE, sufficient4;
          thus &0 <= &1 + &2 * t by ASM_REAL_ARITH_TAC, case_hyp2;
        end;
      qed by MATCH_MP_TAC REAL_LE_MUL, sufficient3;
      &0 <= &2 * t pow 3 - &3 * t pow 2 + &1 [sufficient2] by SUBGOAL_THEN
        `&2 * t pow 3 - &3 * t pow 2 + &1 = (&1 - t) pow 2 * (&1 + &2 * t)`
        SUBST1_TAC, case_hyp2, case_hyp4, first, second;
      &0 <=
      (if t <= &0
       then &1
       else if &1 <= t then &0 else &2 * t pow 3 - &3 * t pow 2 + &1) [sufficient] by ASM_REWRITE_TAC [], case_hyp2, case_hyp4, sufficient2;
    qed by REWRITE_TAC [hermite_cutoff], sufficient;
  end;
end;
|miz}));;

(* ========================================================================= *)
(* C^1 extension from open sets: weaken f differentiable_on (:complex) to    *)
(* f differentiable_on u for an open set u containing the compact set K.     *)
(* Approach: cover K by finitely many balls inside u, build C^1 ball bumps,  *)
(* sum them, compose with hermite_cutoff to get a C^1 cutoff chi = 1 on K    *)
(* with support inside u, then ef = chi * f extends to all of C.             *)
(* ========================================================================= *)

(* Shifted version: derivative of hermite_cutoff((|w-a|^2 - R^2)/c)          *)
let HERMITE_CUTOFF_SHIFTED_HAS_DERIVATIVE = Miz3_inline.prove
 (`!a:complex R c (z:complex).
     &0 < c
     ==> ((\w. lift(hermite_cutoff((norm(w - a) pow 2 - R pow 2) / c)))
          has_derivative
          (\h:complex. lift(hermite_cutoff_deriv
               ((norm(z - a) pow 2 - R pow 2) / c) *
               (&2 * ((z - a) dot h)) / c))) (at z)`,
  ("@binding:100/green.ml:3197:4:HERMITE_CUTOFF_SHIFTED_HAS_DERIVATIVE:0", {miz|!a R c z. (&0 < c
==> ((\w. lift (hermite_cutoff ((norm (w - a) pow 2 - R pow 2) / c))) has_derivative
     (\h.
          lift
          (hermite_cutoff_deriv ((norm (z - a) pow 2 - R pow 2) / c) *
           (&2 * ((z - a) dot h)) / c)))
    (at z))
proof
  let a be real^2;
  let R c be real;
  let z be real^2;
  assume &0 < c [hyp];
  ((\w. w - a) has_derivative (\h. h)) (at z) /\
  ((\w. lift (hermite_cutoff ((norm w pow 2 - R pow 2) / c))) has_derivative
   (\h.
        lift
        (hermite_cutoff_deriv ((norm (z - a) pow 2 - R pow 2) / c) *
         (&2 * ((z - a) dot h)) / c)))
  (at (z - a)) [sufficient3]
  proof
    thus ((\w. w - a) has_derivative (\h. h)) (at z)
    proof
      (\h. h) = (\h. h - vec 0) [first] by REWRITE_TAC [FUN_EQ_THM; VECTOR_SUB_RZERO];
      ((\w. w - a) has_derivative (\h. h - vec 0)) (at z) [second]
      proof
        ((\w. w) has_derivative (\h. h)) (at z) /\
        ((\w. a) has_derivative (\h. vec 0)) (at z) [sufficient5] by REWRITE_TAC [HAS_DERIVATIVE_ID; HAS_DERIVATIVE_CONST];
      qed by MATCH_MP_TAC HAS_DERIVATIVE_SUB, sufficient5;
    qed by SUBGOAL_THEN `(\h:complex. h) = (\h. h - (vec 0):complex)`
      SUBST1_TAC, hyp, first, second;
    thus ((\w. lift (hermite_cutoff ((norm w pow 2 - R pow 2) / c))) has_derivative
     (\h.
          lift
          (hermite_cutoff_deriv ((norm (z - a) pow 2 - R pow 2) / c) *
           (&2 * ((z - a) dot h)) / c)))
    (at (z - a))
    proof
      (&0 < c
       ==> ((\z'. lift (hermite_cutoff ((norm z' pow 2 - R pow 2) / c))) has_derivative
            (\h.
                 lift
                 (hermite_cutoff_deriv ((norm (z - a) pow 2 - R pow 2) / c) *
                  (&2 * ((z - a) dot h)) / c)))
           (at (z - a)))
      ==> ((\w. lift (hermite_cutoff ((norm w pow 2 - R pow 2) / c))) has_derivative
           (\h.
                lift
                (hermite_cutoff_deriv ((norm (z - a) pow 2 - R pow 2) / c) *
                 (&2 * ((z - a) dot h)) / c)))
          (at (z - a)) [sufficient4] by ASM_REWRITE_TAC [], hyp;
    qed by MP_TAC
      (SPECL
         [`R:real`; `c:real`; `z - a:complex`]
         HERMITE_CUTOFF_CHI_HAS_DERIVATIVE), hyp, sufficient4;
  end;
  (((\w. w - a) has_derivative (\h. h)) (at z) /\
   ((\w. lift (hermite_cutoff ((norm w pow 2 - R pow 2) / c))) has_derivative
    (\h.
         lift
         (hermite_cutoff_deriv ((norm (z - a) pow 2 - R pow 2) / c) *
          (&2 * ((z - a) dot h)) / c)))
   (at (z - a))
   ==> ((\x. lift (hermite_cutoff ((norm (x - a) pow 2 - R pow 2) / c))) has_derivative
        (\x.
             lift
             (hermite_cutoff_deriv ((norm (z - a) pow 2 - R pow 2) / c) *
              (&2 * ((z - a) dot x)) / c)))
       (at z))
  ==> ((\w. lift (hermite_cutoff ((norm (w - a) pow 2 - R pow 2) / c))) has_derivative
       (\h.
            lift
            (hermite_cutoff_deriv ((norm (z - a) pow 2 - R pow 2) / c) *
             (&2 * ((z - a) dot h)) / c)))
      (at z) [sufficient2] by DISCH_THEN MATCH_MP_TAC, hyp, sufficient3;
  (((\w. w - a) has_derivative (\h. h)) (at z) /\
   ((\w. lift (hermite_cutoff ((norm w pow 2 - R pow 2) / c))) has_derivative
    (\h.
         lift
         (hermite_cutoff_deriv ((norm (z - a) pow 2 - R pow 2) / c) *
          (&2 * ((z - a) dot h)) / c)))
   (at ((\w. w - a) z))
   ==> ((\w. lift (hermite_cutoff ((norm w pow 2 - R pow 2) / c))) o
        (\w. w - a) has_derivative
        (\h.
             lift
             (hermite_cutoff_deriv ((norm (z - a) pow 2 - R pow 2) / c) *
              (&2 * ((z - a) dot h)) / c)) o
        (\h. h))
       (at z))
  ==> ((\w. lift (hermite_cutoff ((norm (w - a) pow 2 - R pow 2) / c))) has_derivative
       (\h.
            lift
            (hermite_cutoff_deriv ((norm (z - a) pow 2 - R pow 2) / c) *
             (&2 * ((z - a) dot h)) / c)))
      (at z) [sufficient] by REWRITE_TAC [o_DEF], sufficient2;
qed by MP_TAC
  (ISPECL
     [`\w:complex. w - a`;
     `\w:complex. lift(hermite_cutoff((norm w pow 2 - R pow 2) / c))`;
     `\h:complex. h`;
     `\h:complex. lift(hermite_cutoff_deriv
          ((norm(z - a:complex) pow 2 - R pow 2) / c) *
          (&2 * ((z - a) dot h)) / c)`;
     `z:complex`] DIFF_CHAIN_AT), hyp, sufficient;
|miz}));;

(* Continuity of shifted phi                                                 *)
let PHI_SHIFTED_CONTINUOUS_ON = Miz3_inline.prove
 (`!a:complex c R s. &0 < c ==>
    (\z. lift((norm(z - a) pow 2 - R pow 2) / c)) continuous_on s`,
  ("@binding:100/green.ml:3227:4:PHI_SHIFTED_CONTINUOUS_ON:0", {miz|forall a c R s.
    &0 < c
    ==> (\z. lift ((norm (z - a) pow 2 - R pow 2) / c)) continuous_on s
proof
  let a be real^2;
  let c R be real;
  let s be real^2->bool;
  assume &0 < c [hyp];
  (\z. lift ((norm (z - a) pow 2 - R pow 2) / c)) =
  (\z. inv c % lift ((z - a) dot (z - a)) + lift (--(R pow 2 / c))) [first]
  proof
    forall x.
        lift (((x - a) dot (x - a) - R pow 2) / c) =
        inv c % lift ((x - a) dot (x - a)) + lift (--(R pow 2 / c)) [sufficient]
    proof
      let x be real^2;
      &0 < c
      ==> ((x - a) dot (x - a) - R pow 2) / c =
          inv c * ((x - a) dot (x - a)) + --(R pow 2 / c) [sufficient3] by CONV_TAC REAL_FIELD;
      ((x - a) dot (x - a) - R pow 2) / c =
      inv c * ((x - a) dot (x - a)) + --(R pow 2 / c) [sufficient2] by MATCH_MP_TAC, sufficient3, hyp;
    qed by SIMP_TAC
      [CART_EQ;
      DIMINDEX_1;
      FORALL_1;
      VECTOR_ADD_COMPONENT;
      VECTOR_MUL_COMPONENT;
      lift;
      LAMBDA_BETA;
      LE_REFL], hyp, sufficient2;
  qed by REWRITE_TAC [FUN_EQ_THM; NORM_POW_2], sufficient;
  (\z. inv c % lift ((z - a) dot (z - a)) + lift (--(R pow 2 / c))) continuous_on
  s [second]
  proof
    (\z. inv c % lift ((z - a) dot (z - a))) continuous_on s /\
    (\z. lift (--(R pow 2 / c))) continuous_on s [sufficient4]
    proof
      thus (\z. inv c % lift ((z - a) dot (z - a))) continuous_on s
      proof
        (\z. z - a) continuous_on s /\ (\z. z - a) continuous_on s [sufficient6]
        proof
          thus (\z. z - a) continuous_on s
          proof
            (\z. z) continuous_on s /\ (\z. a) continuous_on s [sufficient8] by REWRITE_TAC [CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST];
          qed by MATCH_MP_TAC CONTINUOUS_ON_SUB, sufficient8;
          thus (\z. z - a) continuous_on s
          proof
            (\z. z) continuous_on s /\ (\z. a) continuous_on s [sufficient7] by REWRITE_TAC [CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST];
          qed by MATCH_MP_TAC CONTINUOUS_ON_SUB, sufficient7;
        end;
        (\z. lift ((z - a) dot (z - a))) continuous_on s [sufficient5] by MATCH_MP_TAC CONTINUOUS_ON_LIFT_DOT2, sufficient6;
      qed by MATCH_MP_TAC CONTINUOUS_ON_CMUL, sufficient5;
      thus (\z. lift (--(R pow 2 / c))) continuous_on s by REWRITE_TAC [CONTINUOUS_ON_CONST];
    end;
  qed by MATCH_MP_TAC CONTINUOUS_ON_ADD, sufficient4;
qed by SUBGOAL_THEN
  `(\z:complex. lift((norm(z - a) pow 2 - R pow 2) / c)) =
     (\z. inv(c) % lift((z - a) dot (z - a)) + lift(--(R pow 2 / c)))`
  SUBST1_TAC, hyp, first, second;
|miz}));;

(* Continuity of hcd(shifted phi) and hc(shifted phi)                        *)
let HCD_SHIFTED_CONTINUOUS_ON = Miz3_inline.prove
 (`!a:complex c R s. &0 < c ==>
    (\z. lift(hermite_cutoff_deriv((norm(z - a) pow 2 - R pow 2) / c)))
    continuous_on s`,
  ("@binding:100/green.ml:3247:4:HCD_SHIFTED_CONTINUOUS_ON:0", {miz|forall a c R s.
    &0 < c
    ==> (\z.
             lift
             (hermite_cutoff_deriv
             ((norm (z - a) pow 2 - R pow 2) / c))) continuous_on
        s
proof
  let a be real^2;
  let c R be real;
  let s be real^2->bool;
  assume &0 < c [hyp];
  (\z. lift (hermite_cutoff_deriv ((norm (z - a) pow 2 - R pow 2) / c))) =
  (lift o hermite_cutoff_deriv o drop) o
  (\z. lift ((norm (z - a) pow 2 - R pow 2) / c)) [first] by REWRITE_TAC [FUN_EQ_THM; o_THM; LIFT_DROP];
  (lift o hermite_cutoff_deriv o drop) o
  (\z. lift ((norm (z - a) pow 2 - R pow 2) / c)) continuous_on
  s [second]
  proof
    (\z. lift ((norm (z - a) pow 2 - R pow 2) / c)) continuous_on s /\
    lift o hermite_cutoff_deriv o drop continuous_on
    IMAGE (\z. lift ((norm (z - a) pow 2 - R pow 2) / c)) s [sufficient]
    proof
      thus (\z. lift ((norm (z - a) pow 2 - R pow 2) / c)) continuous_on s by ASM_SIMP_TAC [PHI_SHIFTED_CONTINUOUS_ON], hyp;
      thus lift o hermite_cutoff_deriv o drop continuous_on
      IMAGE (\z. lift ((norm (z - a) pow 2 - R pow 2) / c)) s
      proof
        exists s'.
            lift o hermite_cutoff_deriv o drop continuous_on s' /\
            IMAGE (\z. lift ((norm (z - a) pow 2 - R pow 2) / c)) s SUBSET s' [sufficient2]
        proof
          take (:real^1);
        qed by REWRITE_TAC [SUBSET_UNIV; HERMITE_CUTOFF_DERIV_CONTINUOUS];
      qed by MATCH_MP_TAC CONTINUOUS_ON_SUBSET, sufficient2;
    end;
  qed by MATCH_MP_TAC CONTINUOUS_ON_COMPOSE, sufficient;
qed by SUBGOAL_THEN
  `(\z:complex. lift(hermite_cutoff_deriv
        ((norm(z - a) pow 2 - R pow 2) / c))) =
     (lift o hermite_cutoff_deriv o drop) o
     (\z. lift((norm(z - a) pow 2 - R pow 2) / c))`
  SUBST1_TAC, hyp, first, second;
|miz}));;

let HC_SHIFTED_CONTINUOUS_ON = Miz3_inline.prove
 (`!a:complex c R s. &0 < c ==>
    (\z. lift(hermite_cutoff((norm(z - a) pow 2 - R pow 2) / c)))
    continuous_on s`,
  ("@binding:100/green.ml:3265:4:HC_SHIFTED_CONTINUOUS_ON:0", {miz|forall a c R s.
    &0 < c
    ==> (\z.
             lift (hermite_cutoff ((norm (z - a) pow 2 - R pow 2) / c))) continuous_on
        s
proof
  let a be real^2;
  let c R be real;
  let s be real^2->bool;
  assume &0 < c [hyp];
  (\z. lift (hermite_cutoff ((norm (z - a) pow 2 - R pow 2) / c))) =
  (lift o hermite_cutoff o drop) o
  (\z. lift ((norm (z - a) pow 2 - R pow 2) / c)) [first] by REWRITE_TAC [FUN_EQ_THM; o_THM; LIFT_DROP];
  (lift o hermite_cutoff o drop) o
  (\z. lift ((norm (z - a) pow 2 - R pow 2) / c)) continuous_on
  s [second]
  proof
    (\z. lift ((norm (z - a) pow 2 - R pow 2) / c)) continuous_on s /\
    lift o hermite_cutoff o drop continuous_on
    IMAGE (\z. lift ((norm (z - a) pow 2 - R pow 2) / c)) s [sufficient]
    proof
      thus (\z. lift ((norm (z - a) pow 2 - R pow 2) / c)) continuous_on s by ASM_SIMP_TAC [PHI_SHIFTED_CONTINUOUS_ON], hyp;
      thus lift o hermite_cutoff o drop continuous_on
      IMAGE (\z. lift ((norm (z - a) pow 2 - R pow 2) / c)) s
      proof
        exists s'.
            lift o hermite_cutoff o drop continuous_on s' /\
            IMAGE (\z. lift ((norm (z - a) pow 2 - R pow 2) / c)) s SUBSET s' [sufficient2]
        proof
          take (:real^1);
        qed by REWRITE_TAC [SUBSET_UNIV; HERMITE_CUTOFF_CONTINUOUS];
      qed by MATCH_MP_TAC CONTINUOUS_ON_SUBSET, sufficient2;
    end;
  qed by MATCH_MP_TAC CONTINUOUS_ON_COMPOSE, sufficient;
qed by SUBGOAL_THEN
  `(\z:complex. lift(hermite_cutoff
        ((norm(z - a) pow 2 - R pow 2) / c))) =
     (lift o hermite_cutoff o drop) o
     (\z. lift((norm(z - a) pow 2 - R pow 2) / c))`
  SUBST1_TAC, hyp, first, second;
|miz}));;

(* ========================================================================= *)
(* C^1 extension from open sets.                                             *)
(* Given compact K in open u, extend C^1 function on u to C^1 on all of C    *)
(* with compact support inside u. Uses finite ball cover + hermite cutoff.   *)
(* ========================================================================= *)

let SMOOTH_EXTENSION_FROM_OPEN = Miz3_inline.prove
 (`!f:complex->complex u (K:complex->bool).
    compact K /\ open u /\ K SUBSET u /\
    f differentiable_on u /\
    (!h:complex. (\z. frechet_derivative f (at z) h) continuous_on u)
    ==> ?ef:complex->complex.
        ef differentiable_on (:complex) /\
        (!h:complex. (\z. frechet_derivative ef (at z) h)
          continuous_on (:complex)) /\
        bounded(support (+) ef (:complex)) /\
        (!z. z IN K ==> ef z = f z)`,
  ("@binding:100/green.ml:3289:4:SMOOTH_EXTENSION_FROM_OPEN:0", {miz|!f u K. (compact K /\
open u /\
K SUBSET u /\
f differentiable_on u /\
(forall h. (\z. frechet_derivative f (at z) h) continuous_on u)
==> (exists ef.
         ef differentiable_on (:real^2) /\
         (forall h.
              (\z. frechet_derivative ef (at z) h) continuous_on
              (:real^2)) /\
         bounded (support (+) ef (:real^2)) /\
         (forall z. z IN K ==> ef z = f z))) by thenl_
  (then_
     (then_
        (then_
           (thenl_
              (then_
                 (thenl_
                    (then_
                       (thenl_
                          (then_
                             (thenl_
                                (then_
                                   (thenl_
                                      (then_
                                         (thenl_
                                            (then_
                                               (thenl_
                                                  (then_
                                                     (thenl_
                                                        (then_
                                                           (then_
                                                              (thenl_
                                                                 (then_
                                                                    (
                                                                    thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REPEAT
                                                                    STRIP_TAC)
                                                                    (MP_TAC
                                                                    (ISPEC
                                                                    `K:complex->bool`
                                                                    HEINE_BOREL_LEMMA)))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `{u:complex->bool}`))))
                                                                    (REWRITE_TAC
                                                                    [IN_SING;
                                                                    UNIONS_1;
                                                                    UNWIND_THM2]))
                                                                    ANTS_TAC)
                                                                    [
                                                                    ASM_MESON_TAC
                                                                    [];
                                                                    ALL_TAC])
                                                                    (DISCH_THEN
                                                                    (X_CHOOSE_THEN
                                                                    `e:real`
                                                                    STRIP_ASSUME_TAC)))
                                                                    (MP_TAC
                                                                    (ISPEC
                                                                    `K:complex->bool`
                                                                    COMPACT_IMP_TOTALLY_BOUNDED)))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `e / &3`))))
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_LT_DIV;
                                                                    REAL_OF_NUM_LT;
                                                                    ARITH]))
                                                                    (DISCH_THEN
                                                                    (X_CHOOSE_THEN
                                                                    `A:complex->bool`
                                                                    STRIP_ASSUME_TAC)))
                                                                    (ABBREV_TAC
                                                                    `r = e / &3`))
                                                                    (ABBREV_TAC
                                                                    `cc = &3 * r pow 2`))
                                                                    (SUBGOAL_THEN
                                                                    `&0 < r`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (EXPAND_TAC
                                                                    "r")
                                                                    ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `&0 < cc`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (EXPAND_TAC
                                                                    "cc")
                                                                    (MATCH_MP_TAC
                                                                    REAL_LT_MUL))
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_POW_LT]))
                                                                    REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `r pow 2 + cc = (&2 * r) pow 2`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (EXPAND_TAC
                                                                    "cc")
                                                                    (REWRITE_TAC
                                                                    [REAL_POW_MUL;
                                                                    REAL_POW_2]))
                                                                    REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (
                                                                    SUBGOAL_THEN
                                                                    `!a:complex. a IN A ==> cball(a, &2 * r) SUBSET u`
                                                                    ASSUME_TAC))
                                                                 [thenl_
                                                                    (
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (X_GEN_TAC
                                                                    `a:complex`)
                                                                    DISCH_TAC)
                                                                    (MATCH_MP_TAC
                                                                    SUBSET_TRANS))
                                                                    (EXISTS_TAC
                                                                    `ball(a:complex, e)`))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [SUBSET;
                                                                    IN_CBALL;
                                                                    IN_BALL])
                                                                    GEN_TAC)
                                                                    (MATCH_MP_TAC
                                                                    (REAL_ARITH
                                                                    `t < e ==> x <= t ==> x < e`)))
                                                                    (EXPAND_TAC
                                                                    "r"))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    then_
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC)
                                                                    (ASM
                                                                    SET_TAC
                                                                    [])];
                                                                 ALL_TAC])
                                                              (ABBREV_TAC
                                                                 `W = UNIONS(IMAGE (\a:complex. cball(a, &2 * r)) A)`))
                                                           (SUBGOAL_THEN
                                                              `(W:complex->bool) SUBSET u`
                                                              ASSUME_TAC))
                                                        [then_
                                                           (then_
                                                              (EXPAND_TAC "W")
                                                              (REWRITE_TAC
                                                                 [UNIONS_SUBSET;
                                                                 FORALL_IN_IMAGE]))
                                                           (ASM_REWRITE_TAC
                                                              []);
                                                        ALL_TAC])
                                                     (SUBGOAL_THEN
                                                        `compact(W:complex->bool)`
                                                        ASSUME_TAC))
                                                  [then_
                                                     (then_ (EXPAND_TAC "W")
                                                        (MATCH_MP_TAC
                                                           COMPACT_UNIONS))
                                                     (ASM_SIMP_TAC
                                                        [FINITE_IMAGE;
                                                        FORALL_IN_IMAGE;
                                                        COMPACT_CBALL]);
                                                  ALL_TAC])
                                               (SUBGOAL_THEN
                                                  `open((:complex) DIFF W)`
                                                  ASSUME_TAC))
                                            [then_
                                               (then_
                                                  (MATCH_MP_TAC OPEN_DIFF)
                                                  (REWRITE_TAC [OPEN_UNIV]))
                                               (ASM_MESON_TAC
                                                  [COMPACT_IMP_CLOSED]);
                                            ALL_TAC])
                                         (SUBGOAL_THEN
                                            `!z:complex a:complex.
      &2 * r <= norm(z - a)
      ==> hermite_cutoff((norm(z - a) pow 2 - r pow 2) / cc) = &0`
                                            ASSUME_TAC))
                                      [then_
                                         (thenl_
                                            (then_
                                               (then_
                                                  (then_ (REPEAT STRIP_TAC)
                                                     (MATCH_MP_TAC
                                                        HERMITE_CUTOFF_GE_1))
                                                  (ASM_SIMP_TAC
                                                     [REAL_LE_RDIV_EQ;
                                                     REAL_MUL_LID]))
                                               (SUBGOAL_THEN
                                                  `(&2 * r) pow 2 <= norm(z - a:complex) pow 2`
                                                  MP_TAC))
                                            [then_
                                               (MATCH_MP_TAC REAL_POW_LE2)
                                               ASM_REAL_ARITH_TAC;
                                            ALL_TAC]) ASM_REAL_ARITH_TAC;
                                      ALL_TAC])
                                   (SUBGOAL_THEN
                                      `!z:complex a:complex.
      norm(z - a) <= r
      ==> hermite_cutoff((norm(z - a) pow 2 - r pow 2) / cc) = &1`
                                      ASSUME_TAC))
                                [then_
                                   (then_
                                      (then_
                                         (then_
                                            (then_
                                               (thenl_
                                                  (then_
                                                     (then_
                                                        (REPEAT STRIP_TAC)
                                                        (MATCH_MP_TAC
                                                           HERMITE_CUTOFF_LE_0))
                                                     (SUBGOAL_THEN
                                                        `norm(z - a:complex) pow 2 <= r pow 2`
                                                        MP_TAC))
                                                  [then_
                                                     (MATCH_MP_TAC
                                                        REAL_POW_LE2)
                                                     (ASM_SIMP_TAC
                                                        [NORM_POS_LE]);
                                                  ALL_TAC])
                                               (REWRITE_TAC
                                                  [real_div;
                                                  REAL_ARITH
                                                    `x * y <= &0 <=> &0 <= --(x * y)`;
                                                  GSYM REAL_MUL_LNEG]))
                                            DISCH_TAC)
                                         (MATCH_MP_TAC REAL_LE_MUL))
                                      (ASM_REWRITE_TAC [REAL_LE_INV_EQ]))
                                   ASM_REAL_ARITH_TAC;
                                ALL_TAC])
                             (SUBGOAL_THEN
                                `!z:complex a:complex.
      &0 <= hermite_cutoff((norm(z - a) pow 2 - r pow 2) / cc)`
                                ASSUME_TAC))
                          [REWRITE_TAC [HERMITE_CUTOFF_NONNEG]; ALL_TAC])
                       (SUBGOAL_THEN
                          `!z:complex. ~(z IN W)
     ==> hermite_cutoff(&1 - sum A (\a:complex.
           hermite_cutoff((norm(z - a) pow 2 - r pow 2) / cc))) %
         (f:complex->complex) z = vec 0`
                          ASSUME_TAC))
                    [then_
                       (thenl_
                          (then_
                             (thenl_
                                (then_
                                   (thenl_
                                      (then_
                                         (then_
                                            (X_GEN_TAC
                                               `z:complex`)
                                            DISCH_TAC)
                                         (SUBGOAL_THEN
                                            `!b:complex. b IN A ==> cball(b, &2 * r) SUBSET W`
                                            ASSUME_TAC))
                                      [then_
                                         (then_
                                            (then_
                                               (then_
                                                  (then_
                                                     (then_
                                                        (then_
                                                           (X_GEN_TAC
                                                              `b:complex`)
                                                           DISCH_TAC)
                                                        (EXPAND_TAC "W"))
                                                     (REWRITE_TAC
                                                        [UNIONS_IMAGE;
                                                        SUBSET;
                                                        IN_ELIM_THM]))
                                                  (X_GEN_TAC
                                                     `y:complex`))
                                               DISCH_TAC)
                                            (EXISTS_TAC
                                               `b:complex`))
                                         (ASM_REWRITE_TAC []);
                                      ALL_TAC])
                                   (SUBGOAL_THEN
                                      `sum A (\a:complex. hermite_cutoff(
          (norm(z - a) pow 2 - r pow 2) / cc)) = &0`
                                      (fun th ->
                                         REWRITE_TAC [th; REAL_SUB_RZERO])))
                                [thenl_
                                   (then_
                                      (then_
                                         (then_
                                            (then_
                                               (then_ (MATCH_MP_TAC SUM_EQ_0)
                                                  (X_GEN_TAC
                                                     `a:complex`))
                                               DISCH_TAC) BETA_TAC)
                                         (FIRST_X_ASSUM
                                            (fun bz -> MATCH_MP_TAC bz)))
                                      (SUBGOAL_THEN
                                         `~(z:complex IN cball(a, &2 * r))`
                                         MP_TAC))
                                   [thenl_
                                      (SUBGOAL_THEN
                                         `cball(a:complex, &2 * r) SUBSET W`
                                         MP_TAC)
                                      [then_ (FIRST_X_ASSUM MATCH_MP_TAC)
                                         (ASM_REWRITE_TAC []);
                                      ASM_MESON_TAC [SUBSET]];
                                   then_
                                     (REWRITE_TAC
                                        [IN_CBALL;
                                        dist;
                                        NORM_SUB;
                                        REAL_NOT_LE]) REAL_ARITH_TAC];
                                ALL_TAC])
                             (SUBGOAL_THEN
                                `hermite_cutoff(&1) = &0`
                                SUBST1_TAC))
                          [then_ (MATCH_MP_TAC HERMITE_CUTOFF_GE_1)
                             REAL_ARITH_TAC;
                          ALL_TAC]) (REWRITE_TAC [VECTOR_MUL_LZERO]);
                    ALL_TAC])
                 (SUBGOAL_THEN
                    `!z:complex. z IN K
     ==> &1 <= sum A (\a. hermite_cutoff(
           (norm(z - a) pow 2 - r pow 2) / cc))`
                    ASSUME_TAC))
              [then_
                 (then_
                    (then_
                       (then_
                          (thenl_
                             (then_
                                (then_
                                   (then_
                                      (then_
                                         (thenl_
                                            (then_
                                               (then_
                                                  (X_GEN_TAC
                                                     `z:complex`)
                                                  DISCH_TAC)
                                               (SUBGOAL_THEN
                                                  `?a:complex. a IN A /\ norm(z - a) < r`
                                                  MP_TAC))
                                            [then_
                                               (then_
                                                  (then_
                                                     (thenl_
                                                        (then_
                                                           (EXPAND_TAC "r")
                                                           (SUBGOAL_THEN
                                                              `(z:complex) IN UNIONS(IMAGE (\x:complex. ball(x, e / &3)) A)`
                                                              MP_TAC))
                                                        [ASM_MESON_TAC
                                                           [SUBSET];
                                                        ALL_TAC])
                                                     (REWRITE_TAC
                                                        [UNIONS_IMAGE;
                                                        IN_ELIM_THM]))
                                                  (REWRITE_TAC
                                                     [IN_BALL; dist]))
                                               (MESON_TAC [NORM_SUB]);
                                            ALL_TAC])
                                         (DISCH_THEN
                                            (X_CHOOSE_THEN
                                               `a0:complex`
                                               STRIP_ASSUME_TAC)))
                                      (MATCH_MP_TAC REAL_LE_TRANS))
                                   (EXISTS_TAC
                                      `sum {a0:complex} (\a. hermite_cutoff(
                  (norm(z - a) pow 2 - r pow 2) / cc))`))
                                CONJ_TAC)
                             [then_
                                (then_
                                   (then_
                                      (then_ (REWRITE_TAC [SUM_SING])
                                         BETA_TAC)
                                      (SUBGOAL_THEN
                                         `hermite_cutoff((norm(z - a0:complex) pow 2 - r pow 2) / cc) = &1`
                                         (fun th ->
                                            REWRITE_TAC [th; REAL_LE_REFL])))
                                   (FIRST_X_ASSUM (fun bz -> MATCH_MP_TAC bz)))
                                ASM_REAL_ARITH_TAC;
                             ALL_TAC]) (MATCH_MP_TAC SUM_SUBSET_SIMPLE))
                       (CONV_TAC (DEPTH_CONV BETA_CONV)))
                    (ASM_REWRITE_TAC [IN_DIFF])) (ASM SET_TAC []);
              ALL_TAC])
           (EXISTS_TAC
              `\w:complex.
       hermite_cutoff(&1 - sum A (\a:complex.
         hermite_cutoff((norm(w - a) pow 2 - r pow 2) / cc))) %
       (f:complex->complex) w`))
        (CONV_TAC (DEPTH_CONV BETA_CONV))) (REPEAT CONJ_TAC))
  [thenl_
     (then_
        (then_
           (SIMP_TAC
              [DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV])
           (X_GEN_TAC `z:complex`))
        (ASM_CASES_TAC `(z:complex) IN u`))
     [thenl_ (then_ (MATCH_MP_TAC DIFFERENTIABLE_MUL_AT) CONJ_TAC)
        [thenl_
           (then_
              (then_
                 (thenl_
                    (SUBGOAL_THEN
                       `(lift o (\w:complex. hermite_cutoff(&1 -
              sum A (\a:complex. hermite_cutoff(
                (norm(w - a) pow 2 - r pow 2) / cc))))) =
           (lift o hermite_cutoff o drop) o
           (\w:complex. lift(&1 - sum A (\a:complex. hermite_cutoff(
                (norm(w - a) pow 2 - r pow 2) / cc))))`
                       SUBST1_TAC)
                    [REWRITE_TAC [FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC])
                 (MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT)) CONJ_TAC)
           [thenl_
              (then_
                 (then_
                    (thenl_
                       (SUBGOAL_THEN
                          `(\w:complex. lift(&1 - sum A (\a:complex. hermite_cutoff(
                  (norm(w - a) pow 2 - r pow 2) / cc)))) =
             (\w. lift(&1) - vsum A (\a:complex. lift(hermite_cutoff(
                  (norm(w - a) pow 2 - r pow 2) / cc))))`
                          SUBST1_TAC)
                       [REWRITE_TAC [FUN_EQ_THM; LIFT_SUB; LIFT_SUM; o_DEF];
                       ALL_TAC]) (MATCH_MP_TAC DIFFERENTIABLE_SUB)) CONJ_TAC)
              [REWRITE_TAC [DIFFERENTIABLE_CONST];
              then_
                (then_
                   (then_
                      (then_
                         (then_
                            (then_
                               (then_ (MATCH_MP_TAC DIFFERENTIABLE_VSUM)
                                  (ASM_REWRITE_TAC []))
                               (X_GEN_TAC `a:complex`))
                            DISCH_TAC) (REWRITE_TAC [differentiable]))
                      (EXISTS_TAC
                         `\h:complex. lift(
              hermite_cutoff_deriv(
                (norm(z - a) pow 2 - r pow 2) / cc) *
              (&2 * ((z - a) dot h)) / cc)`))
                   (MATCH_MP_TAC HERMITE_CUTOFF_SHIFTED_HAS_DERIVATIVE))
                (ASM_REWRITE_TAC [])];
           REWRITE_TAC [HERMITE_CUTOFF_DIFFERENTIABLE]];
        then_
          (then_
             (then_
                (UNDISCH_TAC
                   `(f:complex->complex) differentiable_on u`)
                (ASM_SIMP_TAC [DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT]))
             (DISCH_THEN ((o) MP_TAC (SPEC `z:complex`))))
          (ASM_REWRITE_TAC [])];
     thenl_
       (then_
          (then_
             (then_
                (then_
                   (then_
                      (then_
                         (then_
                            (thenl_
                               (SUBGOAL_THEN
                                  `~((z:complex) IN W)`
                                  ASSUME_TAC) [ASM SET_TAC []; ALL_TAC])
                            (REWRITE_TAC [differentiable]))
                         (EXISTS_TAC
                            `(\h:complex. (vec 0):complex)`))
                      (MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN))
                   (EXISTS_TAC `(\w:complex. (vec 0):complex)`))
                (EXISTS_TAC `(:complex) DIFF W`))
             (ASM_REWRITE_TAC [IN_DIFF; IN_UNIV])) CONJ_TAC)
       [then_
          (then_
             (then_
                (then_ (X_GEN_TAC `y:complex`)
                   (REWRITE_TAC [IN_DIFF; IN_UNIV])) DISCH_TAC)
             (CONV_TAC SYM_CONV)) (ASM_MESON_TAC []);
       REWRITE_TAC [HAS_DERIVATIVE_CONST]]];
  thenl_
    (then_
       (then_
          (then_
             (thenl_
                (then_
                   (thenl_
                      (then_
                         (thenl_
                            (then_
                               (thenl_
                                  (then_ GEN_TAC
                                     (SUBGOAL_THEN
                                        `!z':complex.
        ((\w:complex. lift(hermite_cutoff(&1 -
            sum A (\a:complex. hermite_cutoff(
              (norm(w - a) pow 2 - r pow 2) / cc)))))
         has_derivative
         (\h':complex. hermite_cutoff_deriv(&1 -
            sum A (\a:complex. hermite_cutoff(
              (norm(z' - a) pow 2 - r pow 2) / cc))) %
           ((vec 0):real^1 - vsum A (\a:complex. lift(
              hermite_cutoff_deriv(
                (norm(z' - a) pow 2 - r pow 2) / cc) *
              (&2 * ((z' - a) dot h')) / cc)))))
         (at z')`
                                        ASSUME_TAC))
                                  [thenl_
                                     (then_
                                        (then_
                                           (thenl_
                                              (then_
                                                 (thenl_
                                                    (then_
                                                       (X_GEN_TAC
                                                          `z':complex`)
                                                       (SUBGOAL_THEN
                                                          `(\w:complex. lift(hermite_cutoff(&1 -
            sum A (\a:complex. hermite_cutoff(
              (norm(w - a) pow 2 - r pow 2) / cc))))) =
         (lift o hermite_cutoff o drop) o
         (\w. lift(&1 - sum A (\a:complex. hermite_cutoff(
              (norm(w - a) pow 2 - r pow 2) / cc))))`
                                                          SUBST1_TAC))
                                                    [REWRITE_TAC
                                                       [FUN_EQ_THM;
                                                       o_THM;
                                                       LIFT_DROP];
                                                    ALL_TAC])
                                                 (SUBGOAL_THEN
                                                    `(\h':complex. hermite_cutoff_deriv(&1 -
            sum A (\a:complex. hermite_cutoff(
              (norm(z' - a) pow 2 - r pow 2) / cc))) %
           ((vec 0):real^1 - vsum A (\a:complex. lift(
              hermite_cutoff_deriv(
                (norm(z' - a) pow 2 - r pow 2) / cc) *
              (&2 * ((z' - a) dot h')) / cc)))) =
         (\v:real^1. hermite_cutoff_deriv(
            drop(lift(&1 - sum A (\a:complex. hermite_cutoff(
              (norm(z' - a) pow 2 - r pow 2) / cc))))) % v) o
         (\h'. (vec 0):real^1 - vsum A (\a:complex. lift(
              hermite_cutoff_deriv(
                (norm(z' - a) pow 2 - r pow 2) / cc) *
              (&2 * ((z' - a) dot h')) / cc)))`
                                                    SUBST1_TAC))
                                              [REWRITE_TAC
                                                 [FUN_EQ_THM;
                                                 o_THM;
                                                 LIFT_DROP];
                                              ALL_TAC])
                                           (MATCH_MP_TAC DIFF_CHAIN_AT))
                                        CONJ_TAC)
                                     [thenl_
                                        (then_
                                           (then_
                                              (thenl_
                                                 (SUBGOAL_THEN
                                                    `(\w:complex. lift(&1 - sum A (\a:complex. hermite_cutoff(
                (norm(w - a) pow 2 - r pow 2) / cc)))) =
           (\w. lift(&1) - vsum A (\a:complex. lift(hermite_cutoff(
                (norm(w - a) pow 2 - r pow 2) / cc))))`
                                                    SUBST1_TAC)
                                                 [REWRITE_TAC
                                                    [FUN_EQ_THM;
                                                    LIFT_SUB;
                                                    LIFT_SUM;
                                                    o_DEF];
                                                 ALL_TAC])
                                              (MATCH_MP_TAC
                                                 HAS_DERIVATIVE_SUB))
                                           CONJ_TAC)
                                        [REWRITE_TAC [HAS_DERIVATIVE_CONST];
                                        then_
                                          (then_
                                             (then_
                                                (then_
                                                   (then_
                                                      (MATCH_MP_TAC
                                                         HAS_DERIVATIVE_VSUM)
                                                      (ASM_REWRITE_TAC []))
                                                   (X_GEN_TAC
                                                      `a:complex`))
                                                DISCH_TAC)
                                             (MATCH_MP_TAC
                                                HERMITE_CUTOFF_SHIFTED_HAS_DERIVATIVE))
                                          (ASM_REWRITE_TAC [])];
                                     then_
                                       (MP_TAC
                                          (SPEC
                                             `&1 - sum A (\a:complex. hermite_cutoff(
            (norm(z' - a:complex) pow 2 - r pow 2) / cc))`
                                             HAS_REAL_DERIVATIVE_HERMITE_EXPLICIT))
                                       (REWRITE_TAC
                                          [HAS_REAL_FRECHET_DERIVATIVE_AT;
                                          o_DEF;
                                          LIFT_DROP])];
                                  ALL_TAC])
                               (SUBGOAL_THEN
                                  `(\z':complex.
         hermite_cutoff_deriv(&1 -
           sum A (\a:complex. hermite_cutoff(
             (norm(z' - a) pow 2 - r pow 2) / cc))) %
         ((vec 0):real^1 - vsum A (\a:complex. lift(
           hermite_cutoff_deriv(
             (norm(z' - a) pow 2 - r pow 2) / cc) *
           (&2 * ((z' - a) dot h)) / cc))))
       continuous_on (:complex)`
                                  ASSUME_TAC))
                            [thenl_
                               (then_ (MATCH_MP_TAC CONTINUOUS_ON_MUL)
                                  CONJ_TAC)
                               [thenl_
                                  (then_
                                     (then_
                                        (thenl_
                                           (then_ (REWRITE_TAC [o_DEF])
                                              (SUBGOAL_THEN
                                                 `(\z':complex. lift(hermite_cutoff_deriv(&1 -
             sum A (\a:complex. hermite_cutoff(
               (norm(z' - a) pow 2 - r pow 2) / cc))))) =
           (lift o hermite_cutoff_deriv o drop) o
           (\z'. lift(&1 - sum A (\a:complex. hermite_cutoff(
               (norm(z' - a) pow 2 - r pow 2) / cc))))`
                                                 SUBST1_TAC))
                                           [REWRITE_TAC
                                              [FUN_EQ_THM; o_THM; LIFT_DROP];
                                           ALL_TAC])
                                        (MATCH_MP_TAC CONTINUOUS_ON_COMPOSE))
                                     CONJ_TAC)
                                  [thenl_
                                     (then_
                                        (then_
                                           (thenl_
                                              (SUBGOAL_THEN
                                                 `(\z':complex. lift(&1 - sum A (\a:complex. hermite_cutoff(
                  (norm(z' - a) pow 2 - r pow 2) / cc)))) =
             (\z'. lift(&1) - vsum A (\a:complex. lift(hermite_cutoff(
                  (norm(z' - a) pow 2 - r pow 2) / cc))))`
                                                 SUBST1_TAC)
                                              [REWRITE_TAC
                                                 [FUN_EQ_THM;
                                                 LIFT_SUB;
                                                 LIFT_SUM;
                                                 o_DEF];
                                              ALL_TAC])
                                           (MATCH_MP_TAC CONTINUOUS_ON_SUB))
                                        CONJ_TAC)
                                     [REWRITE_TAC [CONTINUOUS_ON_CONST];
                                     then_
                                       (then_
                                          (then_
                                             (then_
                                                (MATCH_MP_TAC
                                                   CONTINUOUS_ON_VSUM)
                                                (ASM_REWRITE_TAC []))
                                             (X_GEN_TAC
                                                `a:complex`))
                                          DISCH_TAC)
                                       (ASM_SIMP_TAC
                                          [HC_SHIFTED_CONTINUOUS_ON])];
                                  then_
                                    (then_
                                       (MATCH_MP_TAC CONTINUOUS_ON_SUBSET)
                                       (EXISTS_TAC `(:real^1)`))
                                    (REWRITE_TAC
                                       [SUBSET_UNIV;
                                       HERMITE_CUTOFF_DERIV_CONTINUOUS])];
                               thenl_
                                 (then_ (MATCH_MP_TAC CONTINUOUS_ON_SUB)
                                    CONJ_TAC)
                                 [REWRITE_TAC [CONTINUOUS_ON_CONST];
                                 thenl_
                                   (then_
                                      (then_
                                         (thenl_
                                            (then_
                                               (then_
                                                  (then_
                                                     (then_
                                                        (MATCH_MP_TAC
                                                           CONTINUOUS_ON_VSUM)
                                                        (ASM_REWRITE_TAC []))
                                                     (X_GEN_TAC
                                                        `a:complex`))
                                                  DISCH_TAC)
                                               (SUBGOAL_THEN
                                                  `(\z':complex. lift(
              hermite_cutoff_deriv(
                (norm(z' - a) pow 2 - r pow 2) / cc) *
              (&2 * ((z' - a) dot h)) / cc)) =
             (\z'. hermite_cutoff_deriv(
                (norm(z' - a) pow 2 - r pow 2) / cc) %
               lift((&2 * ((z' - a) dot h)) / cc))`
                                                  SUBST1_TAC))
                                            [then_
                                               (then_
                                                  (then_
                                                     (REWRITE_TAC
                                                        [FUN_EQ_THM]) GEN_TAC)
                                                  (SIMP_TAC
                                                     [CART_EQ;
                                                     DIMINDEX_1;
                                                     FORALL_1;
                                                     VECTOR_MUL_COMPONENT;
                                                     lift;
                                                     LAMBDA_BETA;
                                                     LE_REFL]))
                                               REAL_ARITH_TAC;
                                            ALL_TAC])
                                         (MATCH_MP_TAC CONTINUOUS_ON_MUL))
                                      CONJ_TAC)
                                   [then_ (REWRITE_TAC [o_DEF])
                                      (ASM_SIMP_TAC
                                         [HCD_SHIFTED_CONTINUOUS_ON]);
                                   thenl_
                                     (SUBGOAL_THEN
                                        `(\z':complex. lift((&2 * ((z' - a) dot h)) / cc)) =
               (\z'. (inv cc * &2) % lift((z' - a) dot h))`
                                        SUBST1_TAC)
                                     [then_
                                        (then_
                                           (then_
                                              (then_
                                                 (REWRITE_TAC [FUN_EQ_THM])
                                                 GEN_TAC)
                                              (SIMP_TAC
                                                 [CART_EQ;
                                                 DIMINDEX_1;
                                                 FORALL_1;
                                                 VECTOR_MUL_COMPONENT;
                                                 lift;
                                                 LAMBDA_BETA;
                                                 LE_REFL]))
                                           (UNDISCH_TAC
                                              `&0 < cc`))
                                        (CONV_TAC REAL_FIELD);
                                     thenl_
                                       (then_
                                          (then_
                                             (MATCH_MP_TAC CONTINUOUS_ON_CMUL)
                                             (MATCH_MP_TAC
                                                CONTINUOUS_ON_LIFT_DOT2))
                                          CONJ_TAC)
                                       [then_
                                          (MATCH_MP_TAC CONTINUOUS_ON_SUB)
                                          (REWRITE_TAC
                                             [CONTINUOUS_ON_ID;
                                             CONTINUOUS_ON_CONST]);
                                       REWRITE_TAC [CONTINUOUS_ON_CONST]]]]]];
                            ALL_TAC])
                         (SUBGOAL_THEN
                            `(\z':complex.
        frechet_derivative
          (\w. hermite_cutoff(&1 -
            sum A (\a:complex. hermite_cutoff(
              (norm(w - a) pow 2 - r pow 2) / cc))) %
           (f:complex->complex) w) (at z') h)
       continuous_on u`
                            ASSUME_TAC))
                      [thenl_
                         (then_
                            (then_ (MATCH_MP_TAC CONTINUOUS_ON_EQ)
                               (EXISTS_TAC
                                  `\z':complex.
          hermite_cutoff(&1 -
            sum A (\a:complex. hermite_cutoff(
              (norm(z' - a) pow 2 - r pow 2) / cc))) %
          frechet_derivative (f:complex->complex) (at z') h +
          drop(hermite_cutoff_deriv(&1 -
            sum A (\a:complex. hermite_cutoff(
              (norm(z' - a) pow 2 - r pow 2) / cc))) %
            ((vec 0):real^1 - vsum A (\a:complex. lift(
              hermite_cutoff_deriv(
                (norm(z' - a) pow 2 - r pow 2) / cc) *
              (&2 * ((z' - a) dot h)) / cc)))) %
          (f:complex->complex) z'`))
                            CONJ_TAC)
                         [thenl_
                            (then_
                               (then_
                                  (then_
                                     (then_
                                        (then_
                                           (X_GEN_TAC
                                              `z':complex`)
                                           DISCH_TAC) (CONV_TAC SYM_CONV))
                                     (MP_TAC
                                        (ISPECL
                                           [`\z'':complex. hermite_cutoff(&1 -
              sum A (\a:complex. hermite_cutoff(
                (norm(z'' - a) pow 2 - r pow 2) / cc))) %
             (f:complex->complex) z''`;
                                           `\h':complex.
              hermite_cutoff(&1 -
                sum A (\a:complex. hermite_cutoff(
                  (norm(z' - a) pow 2 - r pow 2) / cc))) %
              frechet_derivative (f:complex->complex) (at z') h' +
              drop(hermite_cutoff_deriv(&1 -
                sum A (\a:complex. hermite_cutoff(
                  (norm(z' - a) pow 2 - r pow 2) / cc))) %
                ((vec 0):real^1 - vsum A (\a:complex. lift(
                  hermite_cutoff_deriv(
                    (norm(z' - a) pow 2 - r pow 2) / cc) *
                  (&2 * ((z' - a) dot h')) / cc)))) %
              (f:complex->complex) z'`;
                                           `z':complex`]
                                           FRECHET_DERIVATIVE_AT)))
                                  (CONV_TAC (DEPTH_CONV BETA_CONV))) ANTS_TAC)
                            [thenl_
                               (then_
                                  (then_
                                     (then_
                                        (MP_TAC
                                           (ISPECL
                                              [`\z'':complex. hermite_cutoff(&1 -
                sum A (\a:complex. hermite_cutoff(
                  (norm(z'' - a) pow 2 - r pow 2) / cc)))`;
                                              `\h':complex.
                drop(hermite_cutoff_deriv(&1 -
                  sum A (\a:complex. hermite_cutoff(
                    (norm(z' - a) pow 2 - r pow 2) / cc))) %
                  ((vec 0):real^1 - vsum A (\a:complex. lift(
                    hermite_cutoff_deriv(
                      (norm(z' - a) pow 2 - r pow 2) / cc) *
                    (&2 * ((z' - a) dot h')) / cc))))`;
                                              `f:complex->complex`;
                                              `frechet_derivative (f:complex->complex) (at z')`;
                                              `z':complex`]
                                              HAS_DERIVATIVE_MUL_AT))
                                        (REWRITE_TAC [o_DEF]))
                                     (DISCH_THEN MATCH_MP_TAC)) CONJ_TAC)
                               [then_
                                  (then_
                                     (thenl_
                                        (SUBGOAL_THEN
                                           `(\h':complex.
                lift(drop(hermite_cutoff_deriv(&1 -
                  sum A (\a:complex. hermite_cutoff(
                    (norm(z' - a) pow 2 - r pow 2) / cc))) %
                  ((vec 0):real^1 - vsum A (\a:complex. lift(
                    hermite_cutoff_deriv(
                      (norm(z' - a) pow 2 - r pow 2) / cc) *
                    (&2 * ((z' - a) dot h')) / cc)))))) =
               (\h':complex.
                hermite_cutoff_deriv(&1 -
                  sum A (\a:complex. hermite_cutoff(
                    (norm(z' - a) pow 2 - r pow 2) / cc))) %
                  ((vec 0):real^1 - vsum A (\a:complex. lift(
                    hermite_cutoff_deriv(
                      (norm(z' - a) pow 2 - r pow 2) / cc) *
                    (&2 * ((z' - a) dot h')) / cc))))`
                                           SUBST1_TAC)
                                        [REWRITE_TAC [FUN_EQ_THM; LIFT_DROP];
                                        ALL_TAC])
                                     (FIRST_X_ASSUM
                                        ((o) MP_TAC
                                           (SPEC `z':complex`))))
                                  (REWRITE_TAC []);
                               then_
                                 (then_
                                    (then_
                                       (then_
                                          (REWRITE_TAC
                                             [GSYM FRECHET_DERIVATIVE_WORKS])
                                          (UNDISCH_TAC
                                             `(f:complex->complex) differentiable_on u`))
                                       (ASM_SIMP_TAC
                                          [DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT]))
                                    (DISCH_THEN
                                       ((o) MP_TAC
                                          (SPEC `z':complex`))))
                                 (ASM_REWRITE_TAC [])];
                            then_
                              (DISCH_THEN (fun th -> REWRITE_TAC [GSYM th]))
                              REFL_TAC];
                         thenl_
                           (then_ (MATCH_MP_TAC CONTINUOUS_ON_ADD) CONJ_TAC)
                           [thenl_
                              (then_ (MATCH_MP_TAC CONTINUOUS_ON_MUL)
                                 CONJ_TAC)
                              [thenl_
                                 (then_
                                    (then_
                                       (thenl_
                                          (then_
                                             (then_
                                                (then_
                                                   (then_
                                                      (REWRITE_TAC [o_DEF])
                                                      (MATCH_MP_TAC
                                                         CONTINUOUS_ON_SUBSET))
                                                   (EXISTS_TAC
                                                      `(:complex)`))
                                                (REWRITE_TAC [SUBSET_UNIV]))
                                             (SUBGOAL_THEN
                                                `(\z':complex. lift(hermite_cutoff(&1 -
                sum A (\a:complex. hermite_cutoff(
                  (norm(z' - a) pow 2 - r pow 2) / cc))))) =
               (lift o hermite_cutoff o drop) o
               (\z'. lift(&1 - sum A (\a:complex. hermite_cutoff(
                  (norm(z' - a) pow 2 - r pow 2) / cc))))`
                                                SUBST1_TAC))
                                          [REWRITE_TAC
                                             [FUN_EQ_THM; o_THM; LIFT_DROP];
                                          ALL_TAC])
                                       (MATCH_MP_TAC CONTINUOUS_ON_COMPOSE))
                                    CONJ_TAC)
                                 [thenl_
                                    (then_
                                       (then_
                                          (thenl_
                                             (SUBGOAL_THEN
                                                `(\z':complex. lift(&1 - sum A (\a:complex.
                   hermite_cutoff(
                     (norm(z' - a) pow 2 - r pow 2) / cc)))) =
                 (\z'. lift(&1) - vsum A (\a:complex. lift(
                   hermite_cutoff(
                     (norm(z' - a) pow 2 - r pow 2) / cc))))`
                                                SUBST1_TAC)
                                             [REWRITE_TAC
                                                [FUN_EQ_THM;
                                                LIFT_SUB;
                                                LIFT_SUM;
                                                o_DEF];
                                             ALL_TAC])
                                          (MATCH_MP_TAC CONTINUOUS_ON_SUB))
                                       CONJ_TAC)
                                    [REWRITE_TAC [CONTINUOUS_ON_CONST];
                                    then_
                                      (then_
                                         (then_
                                            (then_
                                               (MATCH_MP_TAC
                                                  CONTINUOUS_ON_VSUM)
                                               (ASM_REWRITE_TAC []))
                                            (X_GEN_TAC
                                               `a:complex`))
                                         DISCH_TAC)
                                      (ASM_SIMP_TAC
                                         [HC_SHIFTED_CONTINUOUS_ON])];
                                 then_
                                   (then_ (MATCH_MP_TAC CONTINUOUS_ON_SUBSET)
                                      (EXISTS_TAC `(:real^1)`))
                                   (REWRITE_TAC
                                      [SUBSET_UNIV;
                                      HERMITE_CUTOFF_CONTINUOUS])];
                              ASM_REWRITE_TAC []];
                           thenl_
                             (then_ (MATCH_MP_TAC CONTINUOUS_ON_MUL) CONJ_TAC)
                             [then_
                                (then_
                                   (then_
                                      (then_ (REWRITE_TAC [o_DEF])
                                         (REWRITE_TAC [LIFT_DROP]))
                                      (MATCH_MP_TAC CONTINUOUS_ON_SUBSET))
                                   (EXISTS_TAC `(:complex)`))
                                (ASM_REWRITE_TAC [SUBSET_UNIV]);
                             then_
                               (then_
                                  (then_
                                     (then_
                                        (MATCH_MP_TAC CONTINUOUS_ON_SUBSET)
                                        (EXISTS_TAC
                                           `u:complex->bool`))
                                     (REWRITE_TAC [SUBSET_REFL]))
                                  (MATCH_MP_TAC
                                     DIFFERENTIABLE_IMP_CONTINUOUS_ON))
                               (ASM_REWRITE_TAC [])]]];
                      ALL_TAC])
                   (SUBGOAL_THEN
                      `(\z':complex.
        frechet_derivative
          (\w. hermite_cutoff(&1 -
            sum A (\a:complex. hermite_cutoff(
              (norm(w - a) pow 2 - r pow 2) / cc))) %
           (f:complex->complex) w) (at z') h)
       continuous_on ((:complex) DIFF W)`
                      ASSUME_TAC))
                [thenl_
                   (then_
                      (then_ (MATCH_MP_TAC CONTINUOUS_ON_EQ)
                         (EXISTS_TAC
                            `(\z':complex. (vec 0):complex)`))
                      CONJ_TAC)
                   [thenl_
                      (then_
                         (then_
                            (then_
                               (then_
                                  (then_
                                     (then_
                                        (X_GEN_TAC `z':complex`)
                                        (REWRITE_TAC [IN_DIFF; IN_UNIV]))
                                     DISCH_TAC) (CONV_TAC SYM_CONV))
                               (MP_TAC
                                  (ISPECL
                                     [`\w:complex. hermite_cutoff(&1 -
              sum A (\a:complex. hermite_cutoff(
                (norm(w - a) pow 2 - r pow 2) / cc))) %
             (f:complex->complex) w`;
                                     `\h':complex. (vec 0):complex`;
                                     `z':complex`]
                                     FRECHET_DERIVATIVE_AT)))
                            (CONV_TAC (DEPTH_CONV BETA_CONV))) ANTS_TAC)
                      [thenl_
                         (then_
                            (then_
                               (then_
                                  (then_
                                     (MATCH_MP_TAC
                                        HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN)
                                     (EXISTS_TAC
                                        `(\w:complex. (vec 0):complex)`))
                                  (EXISTS_TAC
                                     `(:complex) DIFF W`))
                               (ASM_REWRITE_TAC [IN_DIFF; IN_UNIV])) CONJ_TAC)
                         [then_
                            (then_
                               (then_
                                  (then_ (X_GEN_TAC `y:complex`)
                                     (REWRITE_TAC [IN_DIFF; IN_UNIV]))
                                  DISCH_TAC) (CONV_TAC SYM_CONV))
                            (ASM_MESON_TAC []);
                         REWRITE_TAC [HAS_DERIVATIVE_CONST]];
                      then_ (DISCH_THEN (fun th -> REWRITE_TAC [GSYM th]))
                        (REWRITE_TAC [])];
                   REWRITE_TAC [CONTINUOUS_ON_CONST]];
                ALL_TAC])
             (SIMP_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV]))
          (X_GEN_TAC `w:complex`))
       (ASM_CASES_TAC `(w:complex) IN u`))
    [ASM_MESON_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_AT];
    then_
      (thenl_
         (SUBGOAL_THEN `(w:complex) IN (:complex) DIFF W`
            ASSUME_TAC)
         [then_ (REWRITE_TAC [IN_DIFF; IN_UNIV]) (ASM SET_TAC []); ALL_TAC])
      (ASM_MESON_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_AT])];
  then_
    (then_
       (thenl_
          (then_
             (then_ (MATCH_MP_TAC BOUNDED_SUBSET)
                (EXISTS_TAC `W:complex->bool`)) CONJ_TAC)
          [ASM_MESON_TAC [COMPACT_IMP_BOUNDED]; ALL_TAC])
       (REWRITE_TAC
          [SUBSET; support; IN_ELIM_THM; NEUTRAL_VECTOR_ADD; IN_UNIV]))
    (ASM_MESON_TAC []);
  then_
    (thenl_
       (then_
          (thenl_
             (then_ (then_ (X_GEN_TAC `z:complex`) DISCH_TAC)
                (SUBGOAL_THEN
                   `&1 <= sum A (\a:complex. hermite_cutoff(
            (norm(z - a) pow 2 - r pow 2) / cc))`
                   ASSUME_TAC))
             [then_ (FIRST_X_ASSUM MATCH_MP_TAC) (ASM_REWRITE_TAC []);
             ALL_TAC])
          (SUBGOAL_THEN
             `hermite_cutoff(&1 - sum A (\a:complex.
         hermite_cutoff((norm(z - a) pow 2 - r pow 2) / cc))) = &1`
             SUBST1_TAC))
       [then_ (MATCH_MP_TAC HERMITE_CUTOFF_LE_0) ASM_REAL_ARITH_TAC; ALL_TAC])
    (REWRITE_TAC [VECTOR_MUL_LID])];
|miz}));;

(* ========================================================================= *)
(* Product-space absolute integrability for the Cauchy kernel integrand.     *)
(* Factored out from FUBINI_PATH_AREA to expose integrability separately.    *)
(* Does NOT need simple_path or pathfinish = pathstart.                      *)
(* ========================================================================= *)

let ABSOLUTELY_INTEGRABLE_CAUCHY_PATH_PRODUCT = Miz3_inline.prove
 (`!u:complex->complex g:real^1->complex.
        u continuous_on (:complex) /\
        bounded (support (+) u (:complex)) /\
        g absolutely_continuous_on interval[vec 0,vec 1]
        ==> (\p:real^(1,2)finite_sum.
                if fstcart p IN interval[vec 0,vec 1]
                then u(sndcart p) / (sndcart p - g(fstcart p)) *
                     vector_derivative g (at (fstcart p))
                else vec 0)
            absolutely_integrable_on (:real^(1,2)finite_sum)`,
  ("@binding:100/green.ml:3889:4:ABSOLUTELY_INTEGRABLE_CAUCHY_PATH_PRODUCT:0", {miz|!u g. (u continuous_on (:real^2) /\
bounded (support (+) u (:real^2)) /\
g absolutely_continuous_on interval [vec 0,vec 1]
==> (\p.
         if fstcart p IN interval [vec 0,vec 1]
         then u (sndcart p) / (sndcart p - g (fstcart p)) *
              vector_derivative g (at (fstcart p))
         else vec 0) absolutely_integrable_on
    (:real^(1,2)finite_sum))
proof
  let u be real^2->real^2;
  let g be real^1->real^2;
  assume (u continuous_on (:real^2) /\
  bounded (support (+) u (:real^2)) /\
  g absolutely_continuous_on interval [vec 0,vec 1]) [hyp];
  forall w. (\z. u z / (z - w)) absolutely_integrable_on (:real^2) [fact]
  proof
    let w be real^2;
    u continuous_on (:real^2) /\ bounded (support (+) u (:real^2)) [sufficient42] by ASM_REWRITE_TAC [], hyp;
  qed by MATCH_MP_TAC CAUCHY_KERNEL_ABSOLUTELY_INTEGRABLE, sufficient42;
  (\p.
       if fstcart p IN interval [vec 0,vec 1]
       then u (sndcart p) / (sndcart p - g (fstcart p)) *
            vector_derivative g (at (fstcart p))
       else vec 0) measurable_on
  (:real^(1,2)finite_sum) [first]
  proof
    (u continuous_on (:real^2) /\
    g absolutely_continuous_on interval [vec 0,vec 1]) [sufficient] by ASM_REWRITE_TAC [], hyp;
  qed by MATCH_MP_TAC MEASURABLE_ON_FUBINI_INTEGRAND, sufficient;
  (\p.
       if fstcart p IN interval [vec 0,vec 1]
       then u (sndcart p) / (sndcart p - g (fstcart p)) *
            vector_derivative g (at (fstcart p))
       else vec 0) measurable_on
  (:real^(1,2)finite_sum)
  ==> (\p.
           if fstcart p IN interval [vec 0,vec 1]
           then u (sndcart p) / (sndcart p - g (fstcart p)) *
                vector_derivative g (at (fstcart p))
           else vec 0) absolutely_integrable_on
      (:real^(1,2)finite_sum) [second]
  proof
    negligible
    {x | ~((\y.
                if x IN interval [vec 0,vec 1]
                then u y / (y - g x) * vector_derivative g (at x)
                else vec 0) absolutely_integrable_on
           (:real^2))} /\
    (\x.
         integral (:real^2)
         (\y.
              lift
              (norm
              (if x IN interval [vec 0,vec 1]
               then u y / (y - g x) * vector_derivative g (at x)
               else vec 0)))) integrable_on
    (:real^1) [sufficient4]
    proof
      thus negligible
      {x | ~((\y.
                  if x IN interval [vec 0,vec 1]
                  then u y / (y - g x) * vector_derivative g (at x)
                  else vec 0) absolutely_integrable_on
             (:real^2))}
      proof
        {x | ~((\y.
                    if x IN interval [vec 0,vec 1]
                    then u y / (y - g x) * vector_derivative g (at x)
                    else vec 0) absolutely_integrable_on
               (:real^2))} =
        {} [first5]
        proof
          now [sufficient38]
            let t be real^1;
            thus (\y.
                 if t IN interval [vec 0,vec 1]
                 then u y / (y - g t) * vector_derivative g (at t)
                 else vec 0) absolutely_integrable_on
            (:real^2)
            proof
              cases;
              suppose (t IN interval [vec 0,vec 1]) [case_hyp3];
                u continuous_on (:real^2) /\ bounded (support (+) u (:real^2)) [sufficient41] by ASM_REWRITE_TAC [], hyp;
                (\y. u y / (y - g t)) absolutely_integrable_on (:real^2) [sufficient40] by MATCH_MP_TAC CAUCHY_KERNEL_ABSOLUTELY_INTEGRABLE, sufficient41;
                (\y. u y / (y - g t) * vector_derivative g (at t)) absolutely_integrable_on
                (:real^2) [sufficient39] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_RMUL, sufficient40;
              qed by ASM_REWRITE_TAC [], hyp, fact, case_hyp3, sufficient39;
              suppose ~(t IN interval [vec 0,vec 1]) [case_hyp4];
              qed by ASM_REWRITE_TAC [absolutely_integrable_on; NORM_0; LIFT_NUM; INTEGRABLE_0], case_hyp4;
            end;
          end;
          forall x.
              (\y.
                   if x IN interval [vec 0,vec 1]
                   then u y / (y - g x) * vector_derivative g (at x)
                   else vec 0) absolutely_integrable_on
              (:real^2) [sufficient37] by X_GEN_TAC `t:real^1`, hyp, fact, sufficient38;
        qed by REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY], sufficient37;
        (negligible :(real^1->bool)->bool) {} [second5] by REWRITE_TAC [NEGLIGIBLE_EMPTY];
      qed by SUBGOAL_THEN
        `{x:real^1 | ~((\y:complex.
                if x IN interval[vec 0,vec 1]
                then u y / (y - g x) * vector_derivative g (at x)
                else vec 0)
                absolutely_integrable_on (:complex))} = {}`
        SUBST1_TAC, hyp, fact, first5, second5;
      thus (\x.
           integral (:real^2)
           (\y.
                lift
                (norm
                (if x IN interval [vec 0,vec 1]
                 then u y / (y - g x) * vector_derivative g (at x)
                 else vec 0)))) integrable_on
      (:real^1)
      proof
        (\x.
             integral (:real^2)
             (\y.
                  lift
                  (norm
                  (if x IN interval [vec 0,vec 1]
                   then u y / (y - g x) * vector_derivative g (at x)
                   else vec 0)))) =
        (\x.
             if x IN interval [vec 0,vec 1]
             then norm (vector_derivative g (at x)) %
                  integral (:real^2) (\y. lift (norm (u y / (y - g x))))
             else vec 0) [first2]
        proof
          forall x.
              integral (:real^2)
              (\y.
                   lift
                   (norm
                   (if x IN interval [vec 0,vec 1]
                    then u y / (y - g x) * vector_derivative g (at x)
                    else vec 0))) =
              (if x IN interval [vec 0,vec 1]
               then norm (vector_derivative g (at x)) %
                    integral (:real^2) (\y. lift (norm (u y / (y - g x))))
               else vec 0) [sufficient5]
          proof
            let x be real^1;
            cases;
            suppose (x IN interval [vec 0,vec 1]) [case_hyp];
              (\y. lift (norm (u y / (y - g x) * vector_derivative g (at x)))) =
              (\y. norm (vector_derivative g (at x)) % lift (norm (u y / (y - g x)))) [first3]
              proof
                now [sufficient8]
                  let x' be real^2;
                  thus lift (norm (u x' / (x' - g x) * vector_derivative g (at x))) =
                  norm (vector_derivative g (at x)) % lift (norm (u x' / (x' - g x)))
                  proof
                    lift (norm (u x' / (x' - g x)) * norm (vector_derivative g (at x))) =
                    norm (vector_derivative g (at x)) % lift (norm (u x' / (x' - g x))) [sufficient9] by (ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN REWRITE_TAC [LIFT_CMUL]), hyp, fact, case_hyp;
                  qed by REWRITE_TAC [COMPLEX_NORM_MUL], sufficient9;
                end;
                forall x'.
                    lift (norm (u x' / (x' - g x) * vector_derivative g (at x))) =
                    norm (vector_derivative g (at x)) % lift (norm (u x' / (x' - g x))) [sufficient7] by GEN_TAC, hyp, fact, case_hyp, sufficient8;
              qed by REWRITE_TAC [FUN_EQ_THM], sufficient7;
              integral (:real^2)
              (\y. norm (vector_derivative g (at x)) % lift (norm (u y / (y - g x)))) =
              norm (vector_derivative g (at x)) %
              integral (:real^2) (\y. lift (norm (u y / (y - g x)))) [second2]
              proof
                u continuous_on (:real^2) /\ bounded (support (+) u (:real^2)) [sufficient13] by ASM_REWRITE_TAC [], hyp;
                (\y. u y / (y - g x)) absolutely_integrable_on (:real^2) [sufficient12] by MATCH_MP_TAC CAUCHY_KERNEL_ABSOLUTELY_INTEGRABLE, sufficient13;
                (\y. lift (norm (u y / (y - g x)))) absolutely_integrable_on (:real^2) [sufficient11] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM, sufficient12;
                (\y. lift (norm (u y / (y - g x)))) integrable_on (:real^2) [sufficient10] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, sufficient11;
              qed by MATCH_MP_TAC INTEGRAL_CMUL, sufficient10;
              integral (:real^2)
              (\y. lift (norm (u y / (y - g x) * vector_derivative g (at x)))) =
              norm (vector_derivative g (at x)) %
              integral (:real^2) (\y. lift (norm (u y / (y - g x)))) [sufficient6] by SUBGOAL_THEN
                `(\y:complex. lift(norm(u y / (y - g(x:real^1)) *
                          vector_derivative g (at x)))) =
                        (\y. norm(vector_derivative g (at x)) %
                             lift(norm(u y / (y - g x))))`
                SUBST1_TAC, hyp, fact, case_hyp, first3, second2;
              integral (:real^2)
              (\y.
                   lift
                   (norm
                   (if true
                    then u y / (y - g x) * vector_derivative g (at x)
                    else vec 0))) =
              norm (vector_derivative g (at x)) %
              integral (:real^2) (\y. lift (norm (u y / (y - g x)))) [reduced] by ASM_REWRITE_TAC [], hyp, fact, case_hyp, sufficient6;
            qed by REWRITE_TAC, case_hyp, reduced;
            suppose ~(x IN interval [vec 0,vec 1]) [case_hyp2];
            qed by ASM_REWRITE_TAC [NORM_0; LIFT_NUM; INTEGRAL_0], case_hyp2;
          end;
        qed by REWRITE_TAC [FUN_EQ_THM], sufficient5;
        (\x.
             if x IN interval [vec 0,vec 1]
             then norm (vector_derivative g (at x)) %
                  integral (:real^2) (\y. lift (norm (u y / (y - g x))))
             else vec 0) integrable_on
        (:real^1) [second3]
        proof
          u continuous_on (:real^2) /\
          bounded (support (+) u (:real^2)) /\
          compact (path_image g) [first4]
          proof
            path g [sufficient17] by ASM_MESON_TAC [ABSOLUTELY_CONTINUOUS_IMP_PATH], hyp, fact;
            compact (path_image g) [sufficient16] by MATCH_MP_TAC COMPACT_PATH_IMAGE, sufficient17;
          qed by ASM_REWRITE_TAC [], hyp, fact, sufficient16;
          ((exists C.
               &0 <= C /\
               (forall w.
                    w IN path_image g
                    ==> drop
                        (integral (:real^2) (\y. lift (norm (u y / (y - w))))) <=
                        C))
          ==> (\x.
                   norm (vector_derivative g (at x)) %
                   integral (:real^2) (\y. lift (norm (u y / (y - g x))))) integrable_on
              interval [vec 0,vec 1]) [second4]
          proof
            now [sufficient18]
              let C be real;
              assume &0 <= C [hyp2];
              assume forall w.
                  w IN path_image g
                  ==> drop (integral (:real^2) (\y. lift (norm (u y / (y - w))))) <=
                      C [hyp3];
              thus ((\x.
                   norm (vector_derivative g (at x)) %
                   integral (:real^2) (\y. lift (norm (u y / (y - g x))))) integrable_on
              interval [vec 0,vec 1])
              proof
                exists g'.
                    (\x.
                         norm (vector_derivative g (at x)) %
                         integral (:real^2) (\y. lift (norm (u y / (y - g x))))) measurable_on
                    interval [vec 0,vec 1] /\
                    g' integrable_on interval [vec 0,vec 1] /\
                    (forall x.
                         x IN interval [vec 0,vec 1]
                         ==> norm
                             ((\x.
                                   norm (vector_derivative g (at x)) %
                                   integral (:real^2)
                                   (\y. lift (norm (u y / (y - g x)))))
                             x) <=
                             drop (g' x)) [sufficient19]
                proof
                  take \x. C % lift (norm (vector_derivative g (at x)));
                  ((\x.
                       norm (vector_derivative g (at x)) %
                       integral (:real^2) (\y. lift (norm (u y / (y - g x))))) measurable_on
                  interval [vec 0,vec 1]) [branch] by MATCH_MP_TAC CAUCHY_KERNEL_WEIGHTED_MEASURABLE, hyp;
                  ((\x. C % lift (norm (vector_derivative g (at x)))) integrable_on
                  interval [vec 0,vec 1]) [branch2]
                  proof
                    ((\t. vector_derivative g (at t)) absolutely_integrable_on
                    interval [vec 0,vec 1]
                    ==> (\x. lift (norm (vector_derivative g (at x)))) integrable_on
                        interval [vec 0,vec 1]) [sufficient22] by (REWRITE_TAC [absolutely_integrable_on] THEN STRIP_TAC), hyp, fact, hyp2, hyp3;
                    ((g absolutely_continuous_on interval [vec 0,vec 1]
                     ==> (\t. vector_derivative g (at t)) absolutely_integrable_on
                         interval [vec 0,vec 1])
                    ==> (\x. lift (norm (vector_derivative g (at x)))) integrable_on
                        interval [vec 0,vec 1]) [sufficient21] by ASM_REWRITE_TAC [], hyp, fact, hyp2, hyp3, sufficient22;
                    ((\x. lift (norm (vector_derivative g (at x)))) integrable_on
                    interval [vec 0,vec 1]) [sufficient20] by MP_TAC
                      (ISPEC `g:real^1->complex`
                         ABSOLUTELY_INTEGRABLE_VECTOR_DERIVATIVE_ABSOLUTELY_CONTINUOUS), hyp, fact, hyp2, hyp3, sufficient21;
                  qed by MATCH_MP_TAC INTEGRABLE_CMUL, sufficient20;
                  forall x.
                      x IN interval [vec 0,vec 1]
                      ==> norm
                          ((\x.
                                norm (vector_derivative g (at x)) %
                                integral (:real^2) (\y. lift (norm (u y / (y - g x)))))
                          x) <=
                          drop ((\x. C % lift (norm (vector_derivative g (at x)))) x) [branch3]
                  proof
                    forall x.
                        x IN interval [vec 0,vec 1]
                        ==> norm
                            (norm (vector_derivative g (at x)) %
                             integral (:real^2) (\y. lift (norm (u y / (y - g x))))) <=
                            drop (C % lift (norm (vector_derivative g (at x)))) [sufficient23]
                    proof
                      let x be real^1;
                      &0 <= drop x /\ drop x <= &1
                      ==> norm
                          (norm (vector_derivative g (at x)) %
                           integral (:real^2) (\y. lift (norm (u y / (y - g x))))) <=
                          drop (C % lift (norm (vector_derivative g (at x)))) [sufficient24]
                      proof
                        assume &0 <= drop x /\ drop x <= &1 [hyp4];
                        &0 <= norm (vector_derivative g (at x)) /\
                        norm (integral (:real^2) (\y. lift (norm (u y / (y - g x))))) <= C [sufficient28]
                        proof
                          thus &0 <= norm (vector_derivative g (at x)) by REWRITE_TAC [NORM_POS_LE];
                          thus norm (integral (:real^2) (\y. lift (norm (u y / (y - g x))))) <= C
                          proof
                            &0 <= drop (integral (:real^2) (\y. lift (norm (u y / (y - g x))))) /\
                            drop (integral (:real^2) (\y. lift (norm (u y / (y - g x))))) <= C [sufficient30]
                            proof
                              thus &0 <= drop (integral (:real^2) (\y. lift (norm (u y / (y - g x)))))
                              proof
                                (\y. lift (norm (u y / (y - g x)))) integrable_on (:real^2) /\
                                (forall x'.
                                     x' IN (:real^2)
                                     ==> &0 <= drop ((\y. lift (norm (u y / (y - g x)))) x')) [sufficient33]
                                proof
                                  thus (\y. lift (norm (u y / (y - g x)))) integrable_on (:real^2)
                                  proof
                                    u continuous_on (:real^2) /\ bounded (support (+) u (:real^2)) [sufficient36] by ASM_REWRITE_TAC [], hyp, fact, hyp2, hyp3, hyp4;
                                    (\y. u y / (y - g x)) absolutely_integrable_on (:real^2) [sufficient35] by MATCH_MP_TAC CAUCHY_KERNEL_ABSOLUTELY_INTEGRABLE, sufficient36;
                                    (\y. lift (norm (u y / (y - g x)))) absolutely_integrable_on (:real^2) [sufficient34] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM, sufficient35;
                                  qed by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, sufficient34;
                                  thus forall x'.
                                      x' IN (:real^2)
                                      ==> &0 <= drop ((\y. lift (norm (u y / (y - g x)))) x') by REWRITE_TAC [LIFT_DROP; NORM_POS_LE];
                                end;
                              qed by MATCH_MP_TAC INTEGRAL_DROP_POS, sufficient33;
                              thus drop (integral (:real^2) (\y. lift (norm (u y / (y - g x))))) <= C
                              proof
                                (exists x'. g x = g x' /\ x' IN interval [vec 0,vec 1]) [sufficient32]
                                proof
                                  take x;
                                qed by ASM_REWRITE_TAC [IN_INTERVAL_1; DROP_VEC], hyp, fact, hyp2, hyp4;
                                g x IN path_image g [sufficient31] by REWRITE_TAC [path_image; IN_IMAGE], sufficient32;
                              qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, fact, hyp2, hyp3, hyp4, sufficient31;
                            end;
                            abs (drop (integral (:real^2) (\y. lift (norm (u y / (y - g x)))))) <=
                            C [sufficient29] by MATCH_MP_TAC (REAL_ARITH `&0 <= x /\ x <= C ==> abs(x) <= C`), sufficient30;
                          qed by REWRITE_TAC [NORM_REAL; GSYM drop], sufficient29;
                        end;
                        norm (vector_derivative g (at x)) *
                        norm (integral (:real^2) (\y. lift (norm (u y / (y - g x))))) <=
                        norm (vector_derivative g (at x)) * C [sufficient27] by MATCH_MP_TAC REAL_LE_LMUL, sufficient28;
                        norm (vector_derivative g (at x)) *
                        norm (integral (:real^2) (\y. lift (norm (u y / (y - g x))))) <=
                        C * norm (vector_derivative g (at x)) [sufficient26] by GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM], hyp, fact, hyp2, hyp3, hyp4, sufficient27;
                        norm (vector_derivative g (at x)) *
                        norm (integral (:real^2) (\y. lift (norm (u y / (y - g x))))) <=
                        drop (C % lift (norm (vector_derivative g (at x)))) [sufficient25] by REWRITE_TAC [DROP_CMUL; LIFT_DROP], sufficient26;
                      qed by REWRITE_TAC [NORM_MUL; real_abs; NORM_POS_LE], sufficient25;
                    qed by REWRITE_TAC [IN_INTERVAL_1; DROP_VEC], sufficient24;
                  qed by BETA_TAC, hyp, fact, hyp2, hyp3, sufficient23;
                qed by REPEAT CONJ_TAC, hyp, fact, hyp2, hyp3, branch, branch2, branch3;
              qed by MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, sufficient19;
            end;
          qed by DISCH_THEN (X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC), hyp, fact, sufficient18;
          ((u continuous_on (:real^2) /\
           bounded (support (+) u (:real^2)) /\
           compact (path_image g)
           ==> (exists C.
                    &0 <= C /\
                    (forall w.
                         w IN path_image g
                         ==> drop
                             (integral (:real^2)
                             (\y. lift (norm (u y / (y - w))))) <=
                             C)))
          ==> (\x.
                   norm (vector_derivative g (at x)) %
                   integral (:real^2) (\y. lift (norm (u y / (y - g x))))) integrable_on
              interval [vec 0,vec 1]) [sufficient15] by ANTS_TAC, hyp, fact, first4, second4;
          ((\x.
               norm (vector_derivative g (at x)) %
               integral (:real^2) (\y. lift (norm (u y / (y - g x))))) integrable_on
          interval [vec 0,vec 1]) [sufficient14] by MP_TAC
            (ISPECL
               [`u:complex->complex`;
               `path_image(g:real^1->complex)`]
               CAUCHY_KERNEL_NORM_UNIFORM_BOUND), hyp, fact, sufficient15;
        qed by REWRITE_TAC [INTEGRABLE_RESTRICT_UNIV], sufficient14;
      qed by SUBGOAL_THEN
        `(\x:real^1. integral (:complex)
               (\y. lift(norm(if x IN interval[vec 0,vec 1]
                      then u y / (y - g x) * vector_derivative g (at x)
                      else vec 0)))) =
             (\x. if x IN interval[vec 0,vec 1]
                  then norm(vector_derivative g (at x)) %
                       integral (:complex)
                         (\y. lift(norm(u y / (y - (g:real^1->complex) x))))
                  else vec 0)`
        SUBST1_TAC, hyp, fact, first2, second3;
    end;
    negligible
    {x | ~((\y.
                if fstcart (pastecart x y) IN interval [vec 0,vec 1]
                then u (sndcart (pastecart x y)) /
                     (sndcart (pastecart x y) -
                      g (fstcart (pastecart x y))) *
                     vector_derivative g (at (fstcart (pastecart x y)))
                else vec 0) absolutely_integrable_on
           (:real^2))} /\
    (\x.
         integral (:real^2)
         (\y.
              lift
              (norm
              (if fstcart (pastecart x y) IN interval [vec 0,vec 1]
               then u (sndcart (pastecart x y)) /
                    (sndcart (pastecart x y) - g (fstcart (pastecart x y))) *
                    vector_derivative g (at (fstcart (pastecart x y)))
               else vec 0)))) integrable_on
    (:real^1) [sufficient3] by REWRITE_TAC [FSTCART_PASTECART; SNDCART_PASTECART], sufficient4;
    ((\p.
          if fstcart p IN interval [vec 0,vec 1]
          then u (sndcart p) / (sndcart p - g (fstcart p)) *
               vector_derivative g (at (fstcart p))
          else vec 0) absolutely_integrable_on
     (:real^(1,2)finite_sum) <=>
     negligible
     {x | ~((\y.
                 (\p.
                      if fstcart p IN interval [vec 0,vec 1]
                      then u (sndcart p) / (sndcart p - g (fstcart p)) *
                           vector_derivative g (at (fstcart p))
                      else vec 0)
                 (pastecart x y)) absolutely_integrable_on
            (:real^2))} /\
     (\x.
          integral (:real^2)
          (\y.
               lift
               (norm
               ((\p.
                     if fstcart p IN interval [vec 0,vec 1]
                     then u (sndcart p) / (sndcart p - g (fstcart p)) *
                          vector_derivative g (at (fstcart p))
                     else vec 0)
               (pastecart x y))))) integrable_on
     (:real^1))
    ==> (\p.
             if fstcart p IN interval [vec 0,vec 1]
             then u (sndcart p) / (sndcart p - g (fstcart p)) *
                  vector_derivative g (at (fstcart p))
             else vec 0) absolutely_integrable_on
        (:real^(1,2)finite_sum) [sufficient2] by DISCH_THEN (fun th -> REWRITE_TAC [th]), hyp, fact, sufficient3;
  qed by DISCH_THEN ((o) MP_TAC (MATCH_MP FUBINI_TONELLI)), hyp, fact, sufficient2;
qed by SUBGOAL_THEN
  `(\p:real^(1,2)finite_sum.
        if fstcart p IN interval[vec 0,vec 1]
        then u(sndcart p:complex) / (sndcart p - g(fstcart p)) *
             vector_derivative g (at (fstcart p))
        else vec 0)
     measurable_on (:real^(1,2)finite_sum)`
  MP_TAC, hyp, fact, first, second;
|miz}));;

(* ========================================================================= *)
(* Integrability of winding_number * dbar f without simple_path.             *)
(* Derived from the Fubini product-space integrability via:                  *)
(*   Fubini abs integ -> has_integral -> integrable ->                       *)
(*   INTEGRABLE_SPIKE -> INTEGRABLE_COMPLEX_LMUL_EQ                          *)
(* ========================================================================= *)

let INTEGRABLE_WINDING_DBAR_PRODUCT = Miz3_inline.prove
 (`!f:complex->complex g:real^1->complex.
        (\z. wirtinger_dbar f z) continuous_on (:complex) /\
        bounded (support (+) (wirtinger_dbar f) (:complex)) /\
        g absolutely_continuous_on interval[vec 0,vec 1] /\
        pathfinish g = pathstart g
        ==> (\z. Cx(Re(winding_number(g,z))) *
              wirtinger_dbar f z) integrable_on (:complex)`,
  ("@binding:100/green.ml:4021:4:INTEGRABLE_WINDING_DBAR_PRODUCT:0", {miz|!f g.
    (\z. wirtinger_dbar f z) continuous_on (:real^2) /\
    bounded (support vector_add (wirtinger_dbar f) (:real^2)) /\
    g absolutely_continuous_on closed_interval [vec 0,vec 1] /\
    pathfinish g = pathstart g
    ==> (\z.
             complex_mul (Cx (Re (winding_number (g,z))))
             (wirtinger_dbar f z)) integrable_on
        (:real^2) [1]
proof
  !g f.
      pathfinish g = pathstart g
      ==> g absolutely_continuous_on closed_interval [vec 0,vec 1]
      ==> bounded (support vector_add (wirtinger_dbar f) (:real^2))
      ==> (\z. wirtinger_dbar f z) continuous_on (:real^2)
      ==> (\z.
               complex_mul (Cx (Re (winding_number (g,z))))
               (wirtinger_dbar f z)) integrable_on
          (:real^2) [2]
  proof
    let g be real^1->real^2;
    let f be real^2->real^2;
    assume pathfinish g = pathstart g [3];
    assume (g absolutely_continuous_on closed_interval [vec 0,vec 1]) [4];
    assume bounded (support vector_add (wirtinger_dbar f) (:real^2)) [5];
    assume (\z. wirtinger_dbar f z) continuous_on (:real^2) [6];
    pathfinish g = pathstart g
    ==> g absolutely_continuous_on closed_interval [vec 0,vec 1]
    ==> bounded (support vector_add (wirtinger_dbar f) (:real^2))
    ==> wirtinger_dbar f continuous_on (:real^2)
    ==> ((\z. wirtinger_dbar f z) continuous_on (:real^2) /\
    bounded (support vector_add (\z. wirtinger_dbar f z) (:real^2)) /\
    g absolutely_continuous_on closed_interval [vec 0,vec 1]
    ==> (\p.
        if fstcart p IN closed_interval [vec 0,vec 1]
        then complex_mul
             (complex_div ((\z. wirtinger_dbar f z) (sndcart p))
             (vector_sub (sndcart p) (g (fstcart p))))
             (vector_derivative g (at (fstcart p)))
        else vec 0) absolutely_integrable_on
    (:real^(1,2)finite_sum))
    ==> (\z. complex_mul (Cx (Re (winding_number (g,z)))) (wirtinger_dbar f z)) integrable_on
    (:real^2) [7]
    proof
      assume pathfinish g = pathstart g [8];
      assume (g absolutely_continuous_on closed_interval [vec 0,vec 1]) [9];
      assume bounded (support vector_add (wirtinger_dbar f) (:real^2)) [10];
      assume wirtinger_dbar f continuous_on (:real^2) [11];
      (\p.
           if fstcart p IN closed_interval [vec 0,vec 1]
           then complex_mul
                (complex_div (wirtinger_dbar f (sndcart p))
                (vector_sub (sndcart p) (g (fstcart p))))
                (vector_derivative g (at (fstcart p)))
           else vec 0) absolutely_integrable_on
      (:real^(1,2)finite_sum)
      ==> (\z.
               complex_mul (Cx (Re (winding_number (g,z))))
               (wirtinger_dbar f z)) integrable_on
          (:real^2) [12]
      proof
        assume (\p.
                    if fstcart p IN closed_interval [vec 0,vec 1]
                    then complex_mul
                         (complex_div (wirtinger_dbar f (sndcart p))
                         (vector_sub (sndcart p) (g (fstcart p))))
                         (vector_derivative g (at (fstcart p)))
                    else vec 0) absolutely_integrable_on
               (:real^(1,2)finite_sum) [13];
        negligible
        {y | ~((\x.
                    if x IN closed_interval [vec 0,vec 1]
                    then complex_mul
                         (complex_div (wirtinger_dbar f y)
                         (vector_sub y (g x)))
                         (vector_derivative g (at x))
                    else vec 0) absolutely_integrable_on
               (:real^1))}
        ==> ((\y.
                  integral (:real^1)
                  (\x.
                       if x IN closed_interval [vec 0,vec 1]
                       then complex_mul
                            (complex_div (wirtinger_dbar f y)
                            (vector_sub y (g x)))
                            (vector_derivative g (at x))
                       else vec 0)) has_integral
             integral (:real^(1,2)finite_sum)
             (\p.
                  if fstcart p IN closed_interval [vec 0,vec 1]
                  then complex_mul
                       (complex_div (wirtinger_dbar f (sndcart p))
                       (vector_sub (sndcart p) (g (fstcart p))))
                       (vector_derivative g (at (fstcart p)))
                  else vec 0))
            (:real^2)
        ==> (\z.
                 complex_mul (Cx (Re (winding_number (g,z))))
                 (wirtinger_dbar f z)) integrable_on
            (:real^2) [14]
        proof
          assume negligible
                 {y | ~((\x.
                             if x IN closed_interval [vec 0,vec 1]
                             then complex_mul
                                  (complex_div (wirtinger_dbar f y)
                                  (vector_sub y (g x)))
                                  (vector_derivative g (at x))
                             else vec 0) absolutely_integrable_on
                        (:real^1))} [15];
          (\y.
               integral (closed_interval [vec 0,vec 1])
               (\x.
                    complex_mul
                    (complex_div (wirtinger_dbar f y)
                    (vector_sub y (g x)))
                    (vector_derivative g (at x)))) integrable_on
          (:real^2)
          ==> (\z.
                   complex_mul (Cx (Re (winding_number (g,z))))
                   (wirtinger_dbar f z)) integrable_on
              (:real^2) [16]
          proof
            assume (\y.
                        integral (closed_interval [vec 0,vec 1])
                        (\x.
                             complex_mul
                             (complex_div (wirtinger_dbar f y)
                             (vector_sub y (g x)))
                             (vector_derivative g (at x)))) integrable_on
                   (:real^2) [17];
            negligible (path_image g) [18]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NEGLIGIBLE_ABSOLUTELY_CONTINUOUS_PATH_IMAGE]),11,10,9,8,13,15,17;
            !z.
                z IN (:real^2) DIFF path_image g
                ==> complex_mul
                    (vector_neg
                    (complex_mul (Cx (real_of_num 2))
                    (complex_mul (Cx pi) ii)))
                    (complex_mul (Cx (Re (winding_number (g,z))))
                    (wirtinger_dbar f z)) =
                    integral (closed_interval [vec 0,vec 1])
                    (\t.
                         complex_mul
                         (complex_div (wirtinger_dbar f z)
                         (vector_sub z (g t)))
                         (vector_derivative g (at t))) [19]
            proof
              let z be real^2;
              ~(z IN path_image g)
              ==> complex_mul
                  (vector_neg
                  (complex_mul (Cx (real_of_num 2))
                  (complex_mul (Cx pi) ii)))
                  (complex_mul (Cx (Re (winding_number (g,z))))
                  (wirtinger_dbar f z)) =
                  integral (closed_interval [vec 0,vec 1])
                  (\t.
                       complex_mul
                       (complex_div (wirtinger_dbar f z)
                       (vector_sub z (g t)))
                       (vector_derivative g (at t))) [20]
              proof
                assume ~(z IN path_image g) [21];
                ((\w.
                      complex_div (Cx (real_of_num 1)) (vector_sub w z)) has_path_integral
                 complex_mul (Cx (real_of_num 2))
                 (complex_mul (Cx pi)
                 (complex_mul ii (winding_number (g,z)))))
                g
                ==> integral (closed_interval [vec 0,vec 1])
                    (\t.
                         complex_mul
                         (complex_div (wirtinger_dbar f z)
                         (vector_sub z (g t)))
                         (vector_derivative g (at t))) =
                    complex_mul
                    (vector_neg
                    (complex_mul (Cx (real_of_num 2))
                    (complex_mul (Cx pi) ii)))
                    (complex_mul (Cx (Re (winding_number (g,z))))
                    (wirtinger_dbar f z)) [22]
                proof
                  assume ((\w.
                               complex_div (Cx (real_of_num 1))
                               (vector_sub w z)) has_path_integral
                          complex_mul (Cx (real_of_num 2))
                          (complex_mul (Cx pi)
                          (complex_mul ii (winding_number (g,z)))))
                         g [23];
                  (\w.
                       complex_div (Cx (real_of_num 1))
                       (vector_sub w z)) path_integrable_on
                  g
                  ==> integral (closed_interval [vec 0,vec 1])
                      (\t.
                           complex_mul
                           (complex_div (wirtinger_dbar f z)
                           (vector_sub z (g t)))
                           (vector_derivative g (at t))) =
                      complex_mul
                      (vector_neg
                      (complex_mul (Cx (real_of_num 2))
                      (complex_mul (Cx pi) ii)))
                      (complex_mul (Cx (Re (winding_number (g,z))))
                      (wirtinger_dbar f z)) [24]
                  proof
                    assume (\w.
                                complex_div (Cx (real_of_num 1))
                                (vector_sub w z)) path_integrable_on
                           g [25];
                    path_integral g
                    (\w.
                         complex_div (Cx (real_of_num 1))
                         (vector_sub w z)) =
                    complex_mul (Cx (real_of_num 2))
                    (complex_mul (Cx pi)
                    (complex_mul ii (winding_number (g,z))))
                    ==> integral (closed_interval [vec 0,vec 1])
                        (\t.
                             complex_mul
                             (complex_div (wirtinger_dbar f z)
                             (vector_sub z (g t)))
                             (vector_derivative g (at t))) =
                        complex_mul
                        (vector_neg
                        (complex_mul (Cx (real_of_num 2))
                        (complex_mul (Cx pi) ii)))
                        (complex_mul (Cx (Re (winding_number (g,z))))
                        (wirtinger_dbar f z)) [26]
                    proof
                      assume path_integral g
                             (\w.
                                  complex_div (Cx (real_of_num 1))
                                  (vector_sub w z)) =
                             complex_mul (Cx (real_of_num 2))
                             (complex_mul (Cx pi)
                             (complex_mul ii (winding_number (g,z)))) [27];
                      ((\w.
                           complex_div (Cx (real_of_num 1))
                           (vector_sub w z)) path_integrable_on
                      g
                      ==> (\t.
                               complex_mul
                               (complex_div (Cx (real_of_num 1))
                               (vector_sub (g t) z))
                               (vector_derivative g (at t))) integrable_on
                          closed_interval [vec 0,vec 1]) [28]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [PATH_INTEGRABLE_ON]),11,10,9,8,13,15,17,21,23,27;
                      ((\t.
                           complex_mul
                           (complex_div (Cx (real_of_num 1))
                           (vector_sub (g t) z))
                           (vector_derivative g (at t))) integrable_on
                      closed_interval [vec 0,vec 1]) [29]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(\\w:complex. Cx(&1) / (w - z))\n                     path_integrable_on (g:real^1->complex)")),11,10,9,8,13,15,17,21,23,25,27,28;
                      (\t.
                           complex_mul
                           (complex_div (Cx (real_of_num 1))
                           (vector_sub (g t) z))
                           (vector_derivative g (at t))) integrable_on
                      closed_interval [vec 0,vec 1]
                      ==> integral (closed_interval [vec 0,vec 1])
                          (\t.
                               complex_mul
                               (complex_div (wirtinger_dbar f z)
                               (vector_sub z (g t)))
                               (vector_derivative g (at t))) =
                          complex_mul
                          (vector_neg
                          (complex_mul (Cx (real_of_num 2))
                          (complex_mul (Cx pi) ii)))
                          (complex_mul (Cx (Re (winding_number (g,z))))
                          (wirtinger_dbar f z)) [30]
                      proof
                        assume ((\t.
                                    complex_mul
                                    (complex_div (Cx (real_of_num 1))
                                    (vector_sub (g t) z))
                                    (vector_derivative g (at t))) integrable_on
                               closed_interval [vec 0,vec 1]) [31];
                        !t.
                            complex_mul
                            (complex_inv (vector_sub z (g t)))
                            (vector_derivative g (at t)) =
                            vector_neg
                            (complex_mul
                             (complex_inv (vector_sub (g t) z))
                            (vector_derivative g (at t))) [32]
                        proof
                          let t be real^1;
                          complex_mul
                          (complex_inv
                          (vector_neg (vector_sub (g t) z)))
                          (vector_derivative g (at t)) =
                          vector_neg
                          (complex_mul
                           (complex_inv (vector_sub (g t) z))
                          (vector_derivative g (at t))) [33]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [COMPLEX_INV_NEG; COMPLEX_MUL_LNEG]),11,10,9,8,13,15,17,21,23,25,27,31;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [GSYM COMPLEX_NEG_SUB]),11,10,9,8,13,15,17,21,23,25,27,31,33;
                        !x.
                            complex_mul
                            (complex_inv (vector_sub z (g x)))
                            (vector_derivative g (at x)) =
                            vector_neg
                            (complex_mul
                             (complex_inv (vector_sub (g x) z))
                            (vector_derivative g (at x))) [34]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "t:real^1")),11,10,9,8,13,15,17,21,23,25,27,31,32;
                        (\t.
                             complex_mul
                             (complex_div (Cx (real_of_num 1))
                             (vector_sub z (g t)))
                             (vector_derivative g (at t))) =
                        (\t.
                             vector_neg
                             (complex_mul
                              (complex_div (Cx (real_of_num 1))
                              (vector_sub (g t) z))
                             (vector_derivative g (at t)))) [35]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; complex_div; COMPLEX_MUL_LID]),11,10,9,8,13,15,17,21,23,25,27,31,34;
                        (\t.
                             complex_mul
                             (complex_div (Cx (real_of_num 1))
                             (vector_sub z (g t)))
                             (vector_derivative g (at t))) =
                        (\t.
                             vector_neg
                             (complex_mul
                              (complex_div (Cx (real_of_num 1))
                              (vector_sub (g t) z))
                             (vector_derivative g (at t))))
                        ==> integral (closed_interval [vec 0,vec 1])
                            (\t.
                                 complex_mul
                                 (complex_div (wirtinger_dbar f z)
                                 (vector_sub z (g t)))
                                 (vector_derivative g (at t))) =
                            complex_mul
                            (vector_neg
                            (complex_mul (Cx (real_of_num 2))
                            (complex_mul (Cx pi) ii)))
                            (complex_mul
                             (Cx (Re (winding_number (g,z))))
                            (wirtinger_dbar f z)) [36]
                        proof
                          assume (\t.
                                      complex_mul
                                      (complex_div (Cx (real_of_num 1))
                                      (vector_sub z (g t)))
                                      (vector_derivative g (at t))) =
                                 (\t.
                                      vector_neg
                                      (complex_mul
                                       (complex_div
                                        (Cx (real_of_num 1))
                                       (vector_sub (g t) z))
                                      (vector_derivative g (at t)))) [37];
                          !t.
                              complex_mul
                              (complex_div (wirtinger_dbar f z)
                              (vector_sub z (g t)))
                              (vector_derivative g (at t)) =
                              complex_mul (wirtinger_dbar f z)
                              (complex_mul
                               (complex_div (Cx (real_of_num 1))
                               (vector_sub z (g t)))
                              (vector_derivative g (at t))) [38]
                          proof
                            let t be real^1;
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [complex_div; COMPLEX_MUL_LID; COMPLEX_MUL_ASSOC]),11,10,9,8,13,15,17,21,23,25,27,31,37;
                          ((\t.
                               vector_neg
                               (complex_mul
                                (complex_div (Cx (real_of_num 1))
                                (vector_sub (g t) z))
                               (vector_derivative g (at t)))) integrable_on
                          closed_interval [vec 0,vec 1]) [39]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_NEG),11,10,9,8,13,15,17,21,23,25,27,31,37,31;
                          ((\t.
                               complex_mul
                               (complex_div (Cx (real_of_num 1))
                               (vector_sub z (g t)))
                               (vector_derivative g (at t))) integrable_on
                          closed_interval [vec 0,vec 1]) [40]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,9,8,13,15,17,21,23,25,27,31,37,39;
                          integral (closed_interval [vec 0,vec 1])
                          (\t.
                               complex_mul (wirtinger_dbar f z)
                               (complex_mul
                                (complex_div (Cx (real_of_num 1))
                                (vector_sub z (g t)))
                               (vector_derivative g (at t)))) =
                          complex_mul (wirtinger_dbar f z)
                          (integral (closed_interval [vec 0,vec 1])
                          (\t.
                               complex_mul
                               (complex_div (Cx (real_of_num 1))
                               (vector_sub z (g t)))
                               (vector_derivative g (at t)))) [41]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRAL_COMPLEX_LMUL),11,10,9,8,13,15,17,21,23,25,27,31,37,40;
                          (path_integral:(real^1->real^2)->(real^2->real^2)->real^2)
                          (g:real^1->real^2)
                          (\(_4319344:real^2).
                               (complex_div:real^2->real^2->real^2)
                               ((Cx:real->real^2)
                               ((real_of_num:num->real) 1))
                               ((vector_sub:real^2->real^2->real^2)
                                (_4319344:real^2)
                               (z:real^2))) =
                          (complex_mul:real^2->real^2->real^2)
                          ((Cx:real->real^2)
                          ((real_of_num:num->real) 2))
                          ((complex_mul:real^2->real^2->real^2)
                           ((Cx:real->real^2) (pi:real))
                          ((complex_mul:real^2->real^2->real^2)
                           (ii:real^2)
                          ((winding_number:(real^1->real^2)#real^2->real^2)
                          ((g:real^1->real^2),(z:real^2))))) [42]
                            by ACCEPT_TAC,27;
                          integral (closed_interval [vec 0,vec 1])
                          (\t.
                               complex_mul
                               (complex_div (Cx (real_of_num 1))
                               (vector_sub (g t) z))
                               (vector_derivative g (at t))) =
                          complex_mul (Cx (real_of_num 2))
                          (complex_mul (Cx pi)
                          (complex_mul ii (winding_number (g,z)))) [43]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM PATH_INTEGRAL_INTEGRAL]),11,10,9,8,13,15,17,21,23,25,27,31,37,42;
                          vector_neg
                          (integral (closed_interval [vec 0,vec 1])
                          (\t.
                               complex_mul
                               (complex_div (Cx (real_of_num 1))
                               (vector_sub (g t) z))
                               (vector_derivative g (at t)))) =
                          vector_neg
                          (complex_mul (Cx (real_of_num 2))
                          (complex_mul (Cx pi)
                          (complex_mul ii (winding_number (g,z))))) [44]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),11,10,9,8,13,15,17,21,23,25,27,31,37,43;
                          integral (closed_interval [vec 0,vec 1])
                          (\t.
                               vector_neg
                               (complex_mul
                                (complex_div (Cx (real_of_num 1))
                                (vector_sub (g t) z))
                               (vector_derivative g (at t)))) =
                          vector_neg
                          (complex_mul (Cx (real_of_num 2))
                          (complex_mul (Cx pi)
                          (complex_mul ii (winding_number (g,z))))) [45]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INTEGRAL_NEG]),11,10,9,8,13,15,17,21,23,25,27,31,37,44;
                          integral (closed_interval [vec 0,vec 1])
                          (\t.
                               complex_mul
                               (complex_div (Cx (real_of_num 1))
                               (vector_sub z (g t)))
                               (vector_derivative g (at t))) =
                          vector_neg
                          (complex_mul (Cx (real_of_num 2))
                          (complex_mul (Cx pi)
                          (complex_mul ii (winding_number (g,z))))) [46]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,9,8,13,15,17,21,23,25,27,31,37,45;
                          path g /\
                          pathfinish g = pathstart g /\
                          ~(z IN path_image g) [47]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ABSOLUTELY_CONTINUOUS_IMP_PATH]),11,10,9,8,13,15,17,21,23,25,27,31,37;
                          complex_integer (winding_number (g,z)) [48]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGER_WINDING_NUMBER),11,10,9,8,13,15,17,21,23,25,27,31,37,47;
                          integer (Re (winding_number (g,z))) /\
                          Im (winding_number (g,z)) = (real_of_num 0)
                          ==> winding_number (g,z) =
                              Cx (Re (winding_number (g,z))) [49]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMPLE_COMPLEX_ARITH_TAC),11,10,9,8,13,15,17,21,23,25,27,31,37;
                          complex_integer (winding_number (g,z))
                          ==> winding_number (g,z) =
                              Cx (Re (winding_number (g,z))) [50]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [complex_integer]),11,10,9,8,13,15,17,21,23,25,27,31,37,49;
                          winding_number (g,z) =
                          Cx (Re (winding_number (g,z))) [51]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "complex_integer(winding_number(g:real^1->complex,z))") MP_TAC),11,10,9,8,13,15,17,21,23,25,27,31,37,48,50;
                          complex_mul (wirtinger_dbar f z)
                          (vector_neg
                          (complex_mul (Cx (real_of_num 2))
                          (complex_mul (Cx pi)
                          (complex_mul ii
                          (Cx (Re (winding_number (g,z)))))))) =
                          complex_mul
                          (vector_neg
                          (complex_mul (Cx (real_of_num 2))
                          (complex_mul (Cx pi) ii)))
                          (complex_mul
                           (Cx (Re (Cx (Re (winding_number (g,z))))))
                          (wirtinger_dbar f z)) [52]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMPLE_COMPLEX_ARITH_TAC),11,10,9,8,13,15,17,21,23,25,27,31,37;
                          complex_mul (wirtinger_dbar f z)
                          (vector_neg
                          (complex_mul (Cx (real_of_num 2))
                          (complex_mul (Cx pi)
                          (complex_mul ii (winding_number (g,z)))))) =
                          complex_mul
                          (vector_neg
                          (complex_mul (Cx (real_of_num 2))
                          (complex_mul (Cx pi) ii)))
                          (complex_mul (Cx (Re (winding_number (g,z))))
                          (wirtinger_dbar f z)) [53] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "winding_number(g:real^1->complex,z) =\n         Cx(Re(winding_number(g,z)))")
  SUBST1_TAC),11,10,9,8,13,15,17,21,23,25,27,31,37,51,52;
                          complex_mul (wirtinger_dbar f z)
                          (integral (closed_interval [vec 0,vec 1])
                          (\t.
                               complex_mul
                               (complex_div (Cx (real_of_num 1))
                               (vector_sub z (g t)))
                               (vector_derivative g (at t)))) =
                          complex_mul
                          (vector_neg
                          (complex_mul (Cx (real_of_num 2))
                          (complex_mul (Cx pi) ii)))
                          (complex_mul (Cx (Re (winding_number (g,z))))
                          (wirtinger_dbar f z)) [54] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "integral (interval[vec 0,vec 1])\n           (\\t:real^1. Cx(&1) / (z - (g:real^1->complex) t) *\n                       vector_derivative g (at t)) =\n         --(Cx(&2) * Cx pi * ii *\n            winding_number(g:real^1->complex,z))")
  SUBST1_TAC),11,10,9,8,13,15,17,21,23,25,27,31,37,46,53;
                          integral (closed_interval [vec 0,vec 1])
                          (\t.
                               complex_mul (wirtinger_dbar f z)
                               (complex_mul
                                (complex_div (Cx (real_of_num 1))
                                (vector_sub z (g t)))
                               (vector_derivative g (at t)))) =
                          complex_mul
                          (vector_neg
                          (complex_mul (Cx (real_of_num 2))
                          (complex_mul (Cx pi) ii)))
                          (complex_mul (Cx (Re (winding_number (g,z))))
                          (wirtinger_dbar f z)) [55] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "integral (interval[vec 0,vec 1])\n           (\\t:real^1. wirtinger_dbar (f:complex->complex) z *\n             (Cx(&1) / (z - (g:real^1->complex) t) *\n                 vector_derivative g (at t))) =\n         wirtinger_dbar f z *\n           integral (interval[vec 0,vec 1])\n             (\\t. Cx(&1) / (z - g t) * vector_derivative g (at t))")
  SUBST1_TAC),11,10,9,8,13,15,17,21,23,25,27,31,37,41,54;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!t:real^1. wirtinger_dbar (f:complex->complex) z /\n           (z - (g:real^1->complex) t) * vector_derivative g (at t) =\n         wirtinger_dbar f z *\n           (Cx(&1) / (z - g t) * vector_derivative g (at t))")
  (fun th -> REWRITE_TAC [th])),11,10,9,8,13,15,17,21,23,25,27,31,37,38,55;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(\\t:real^1. Cx(&1) / (z - (g:real^1->complex) t) *\n                     vector_derivative g (at t)) =\n         (\\t. --(Cx(&1) / (g t - z) * vector_derivative g (at t)))")
  ASSUME_TAC),11,10,9,8,13,15,17,21,23,25,27,31,35,36;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(\\t:real^1. Cx(&1) / ((g:real^1->complex) t - z) *\n                     vector_derivative g (at t))\n         integrable_on interval[vec 0,vec 1]")
  ASSUME_TAC),11,10,9,8,13,15,17,21,23,25,27,29,30;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP PATH_INTEGRAL_UNIQUE))),11,10,9,8,13,15,17,21,23,25,26;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP HAS_PATH_INTEGRAL_INTEGRABLE))),11,10,9,8,13,15,17,21,23,24;
                (g absolutely_continuous_on
                 closed_interval [vec 0,vec 1] /\
                 pathfinish g = pathstart g /\
                 ~(z IN path_image g)
                 ==> ((\w.
                           complex_div (Cx (real_of_num 1))
                           (vector_sub w z)) has_path_integral
                      complex_mul (Cx (real_of_num 2))
                      (complex_mul (Cx pi)
                      (complex_mul ii (winding_number (g,z)))))
                     g)
                ==> integral (closed_interval [vec 0,vec 1])
                    (\t.
                         complex_mul
                         (complex_div (wirtinger_dbar f z)
                         (vector_sub z (g t)))
                         (vector_derivative g (at t))) =
                    complex_mul
                    (vector_neg
                    (complex_mul (Cx (real_of_num 2))
                    (complex_mul (Cx pi) ii)))
                    (complex_mul (Cx (Re (winding_number (g,z))))
                    (wirtinger_dbar f z)) [56]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,9,8,13,15,17,21,22;
                integral (closed_interval [vec 0,vec 1])
                (\t.
                     complex_mul
                     (complex_div (wirtinger_dbar f z)
                     (vector_sub z (g t)))
                     (vector_derivative g (at t))) =
                complex_mul
                (vector_neg
                (complex_mul (Cx (real_of_num 2))
                (complex_mul (Cx pi) ii)))
                (complex_mul (Cx (Re (winding_number (g,z))))
                (wirtinger_dbar f z)) [57] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "g:real^1->complex"; parse_term "z:complex"]
     HAS_PATH_INTEGRAL_WINDING_NUMBER_AC)),11,10,9,8,13,15,17,21,56;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),11,10,9,8,13,15,17,21,57;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DIFF; IN_UNIV]),11,10,9,8,13,15,17,20;
            !x.
                x IN (:real^2) DIFF path_image g
                ==> complex_mul
                    (vector_neg
                    (complex_mul (Cx (real_of_num 2))
                    (complex_mul (Cx pi) ii)))
                    (complex_mul (Cx (Re (winding_number (g,x))))
                    (wirtinger_dbar f x)) =
                    integral (closed_interval [vec 0,vec 1])
                    (\t.
                         complex_mul
                         (complex_div (wirtinger_dbar f x)
                         (vector_sub x (g t)))
                         (vector_derivative g (at t))) [58]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:complex")),11,10,9,8,13,15,17,19;
            (\z.
                 integral (closed_interval [vec 0,vec 1])
                 (\t.
                      complex_mul
                      (complex_div (wirtinger_dbar f z)
                      (vector_sub z (g t)))
                      (vector_derivative g (at t)))) integrable_on
            (:real^2) [59] by ACCEPT_TAC,17;
            (negligible (path_image g) /\
             (!x.
                  x IN (:real^2) DIFF path_image g
                  ==> complex_mul
                      (vector_neg
                      (complex_mul (Cx (real_of_num 2))
                      (complex_mul (Cx pi) ii)))
                      (complex_mul (Cx (Re (winding_number (g,x))))
                      (wirtinger_dbar f x)) =
                      integral (closed_interval [vec 0,vec 1])
                      (\t.
                           complex_mul
                           (complex_div (wirtinger_dbar f x)
                           (vector_sub x (g t)))
                           (vector_derivative g (at t))))) /\
            (\z.
                 integral (closed_interval [vec 0,vec 1])
                 (\t.
                      complex_mul
                      (complex_div (wirtinger_dbar f z)
                      (vector_sub z (g t)))
                      (vector_derivative g (at t)))) integrable_on
            (:real^2) [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),11,10,9,8,13,15,17,18,58,59;
            ((negligible (path_image g) /\
              (!x.
                   x IN (:real^2) DIFF path_image g
                   ==> complex_mul
                       (vector_neg
                       (complex_mul (Cx (real_of_num 2))
                       (complex_mul (Cx pi) ii)))
                       (complex_mul (Cx (Re (winding_number (g,x))))
                       (wirtinger_dbar f x)) =
                       integral (closed_interval [vec 0,vec 1])
                       (\t.
                            complex_mul
                            (complex_div (wirtinger_dbar f x)
                            (vector_sub x (g t)))
                            (vector_derivative g (at t))))) /\
             (\z.
                  integral (closed_interval [vec 0,vec 1])
                  (\t.
                       complex_mul
                       (complex_div (wirtinger_dbar f z)
                       (vector_sub z (g t)))
                       (vector_derivative g (at t)))) integrable_on
             (:real^2)
             ==> (\z.
                      complex_mul
                      (vector_neg
                      (complex_mul (Cx (real_of_num 2))
                      (complex_mul (Cx pi) ii)))
                      (complex_mul (Cx (Re (winding_number (g,z))))
                      (wirtinger_dbar f z))) integrable_on
                 (:real^2))
            ==> (\z.
                     complex_mul
                     (vector_neg
                     (complex_mul (Cx (real_of_num 2))
                     (complex_mul (Cx pi) ii)))
                     (complex_mul (Cx (Re (winding_number (g,z))))
                     (wirtinger_dbar f z))) integrable_on
                (:real^2) [61]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),11,10,9,8,13,15,17,60;
            (\z.
                 complex_mul
                 (vector_neg
                 (complex_mul (Cx (real_of_num 2))
                 (complex_mul (Cx pi) ii)))
                 (complex_mul (Cx (Re (winding_number (g,z))))
                 (wirtinger_dbar f z))) integrable_on
            (:real^2) [62]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (REWRITE_RULE [IMP_IMP]
     (ISPECL
        [parse_term
           "(\\z:complex. integral (interval[vec 0,vec 1])\n        (\\t:real^1. wirtinger_dbar (f:complex->complex) z /\n                     (z - (g:real^1->complex) t) *\n                     vector_derivative g (at t)))";
        parse_term
          "(\\z:complex. --(Cx(&2) * Cx pi * ii) *\n         (Cx(Re(winding_number(g:real^1->complex,z))) *\n          wirtinger_dbar (f:complex->complex) z))";
        parse_term "path_image(g:real^1->complex)";
        parse_term "(:complex)"] INTEGRABLE_SPIKE))),11,10,9,8,13,15,17,61;
            (\z.
                 complex_mul
                 (vector_neg
                 (complex_mul (Cx (real_of_num 2))
                 (complex_mul (Cx pi) ii)))
                 (complex_mul (Cx (Re (winding_number (g,z))))
                 (wirtinger_dbar f z))) integrable_on
            (:real^2)
            ==> (\z.
                     complex_mul (Cx (Re (winding_number (g,z))))
                     (wirtinger_dbar f z)) integrable_on
                (:real^2) [63]
            proof
              assume (\z.
                          complex_mul
                          (vector_neg
                          (complex_mul (Cx (real_of_num 2))
                          (complex_mul (Cx pi) ii)))
                          (complex_mul (Cx (Re (winding_number (g,z))))
                          (wirtinger_dbar f z))) integrable_on
                     (:real^2) [64];
              vector_neg
              (complex_mul (Cx (real_of_num 2))
              (complex_mul (Cx pi) ii)) =
              Cx (real_of_num 0)
              ==> (\z.
                       complex_mul (Cx (Re (winding_number (g,z))))
                       (wirtinger_dbar f z)) integrable_on
                  (:real^2) [65]
              proof
                assume vector_neg
                       (complex_mul (Cx (real_of_num 2))
                       (complex_mul (Cx pi) ii)) =
                       Cx (real_of_num 0) [66];
                ~(complex_mul (Cx (real_of_num 2))
                  (complex_mul (Cx pi) ii) =
                  Cx (real_of_num 0))
                ==> complex_mul (Cx (real_of_num 2))
                    (complex_mul (Cx pi) ii) =
                    Cx (real_of_num 0)
                ==> (\z.
                         complex_mul (Cx (Re (winding_number (g,z))))
                         (wirtinger_dbar f z)) integrable_on
                    (:real^2) [67]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),11,10,9,8,13,15,17;
                complex_mul (Cx (real_of_num 2))
                (complex_mul (Cx pi) ii) =
                Cx (real_of_num 0)
                ==> (\z.
                         complex_mul (Cx (Re (winding_number (g,z))))
                         (wirtinger_dbar f z)) integrable_on
                    (:real^2) [68]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC CX_2PII_NZ),11,10,9,8,13,15,17,67;
                vector_neg
                (complex_mul (Cx (real_of_num 2))
                (complex_mul (Cx pi) ii)) =
                Cx (real_of_num 0)
                ==> (\z.
                         complex_mul (Cx (Re (winding_number (g,z))))
                         (wirtinger_dbar f z)) integrable_on
                    (:real^2) [69]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NEG_EQ_0]),11,10,9,8,13,15,17,68;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "--(Cx(&2) * Cx pi * ii) = Cx(&0)")),11,10,9,8,13,15,17,66,69;
              (\z.
                   complex_mul (Cx (Re (winding_number (g,z))))
                   (wirtinger_dbar f z)) integrable_on
              (:real^2)
              ==> (\z.
                       complex_mul (Cx (Re (winding_number (g,z))))
                       (wirtinger_dbar f z)) integrable_on
                  (:real^2) [70]
              proof
                assume (\z.
                            complex_mul
                            (Cx (Re (winding_number (g,z))))
                            (wirtinger_dbar f z)) integrable_on
                       (:real^2) [71];
              qed by ACCEPT_TAC,71;
              vector_neg
              (complex_mul (Cx (real_of_num 2))
              (complex_mul (Cx pi) ii)) =
              Cx (real_of_num 0) \/
              (\z.
                   complex_mul (Cx (Re (winding_number (g,z))))
                   (wirtinger_dbar f z)) integrable_on
              (:real^2)
              ==> (\z.
                       complex_mul (Cx (Re (winding_number (g,z))))
                       (wirtinger_dbar f z)) integrable_on
                  (:real^2) [72]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN DISJ_CASES_TAC),11,10,9,8,13,15,17,65,70;
              (\z.
                   complex_mul
                   (vector_neg
                   (complex_mul (Cx (real_of_num 2))
                   (complex_mul (Cx pi) ii)))
                   (complex_mul (Cx (Re (winding_number (g,z))))
                   (wirtinger_dbar f z))) integrable_on
              (:real^2)
              ==> (\z.
                       complex_mul (Cx (Re (winding_number (g,z))))
                       (wirtinger_dbar f z)) integrable_on
                  (:real^2) [73]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INTEGRABLE_COMPLEX_LMUL_EQ]),11,10,9,8,13,15,17,72;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(\\z:complex. --(Cx(&2) * Cx pi * ii) *\n       (Cx(Re(winding_number(g:real^1->complex,z))) *\n        wirtinger_dbar (f:complex->complex) z))\n     integrable_on (:complex)")),11,10,9,8,13,15,17,64,73;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(\\z:complex. --(Cx(&2) * Cx pi * ii) *\n       (Cx(Re(winding_number(g:real^1->complex,z))) *\n        wirtinger_dbar (f:complex->complex) z))\n     integrable_on (:complex)")
  ASSUME_TAC),11,10,9,8,13,15,17,62,63;
          ((\y.
                integral (closed_interval [vec 0,vec 1])
                (\x.
                     complex_mul
                     (complex_div (wirtinger_dbar f y)
                     (vector_sub y (g x)))
                     (vector_derivative g (at x)))) has_integral
           integral (:real^(1,2)finite_sum)
           (\p.
                if fstcart p IN closed_interval [vec 0,vec 1]
                then complex_mul
                     (complex_div (wirtinger_dbar f (sndcart p))
                     (vector_sub (sndcart p) (g (fstcart p))))
                     (vector_derivative g (at (fstcart p)))
                else vec 0))
          (:real^2)
          ==> (\z.
                   complex_mul (Cx (Re (winding_number (g,z))))
                   (wirtinger_dbar f z)) integrable_on
              (:real^2) [74]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> MP_TAC (MATCH_MP HAS_INTEGRAL_INTEGRABLE th))),11,10,9,8,13,15,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INTEGRAL_IF_CONST; INTEGRAL_RESTRICT_UNIV]),11,10,9,8,13,15,74;
        negligible
        {y | ~((\x.
                    if x IN closed_interval [vec 0,vec 1]
                    then complex_mul
                         (complex_div (wirtinger_dbar f y)
                         (vector_sub y (g x)))
                         (vector_derivative g (at x))
                    else vec 0) absolutely_integrable_on
               (:real^1))} /\
        ((\y.
              integral (:real^1)
              (\x.
                   if x IN closed_interval [vec 0,vec 1]
                   then complex_mul
                        (complex_div (wirtinger_dbar f y)
                        (vector_sub y (g x)))
                        (vector_derivative g (at x))
                   else vec 0)) has_integral
         integral (:real^(1,2)finite_sum)
         (\p.
              if fstcart p IN closed_interval [vec 0,vec 1]
              then complex_mul
                   (complex_div (wirtinger_dbar f (sndcart p))
                   (vector_sub (sndcart p) (g (fstcart p))))
                   (vector_derivative g (at (fstcart p)))
              else vec 0))
        (:real^2)
        ==> (\z.
                 complex_mul (Cx (Re (winding_number (g,z))))
                 (wirtinger_dbar f z)) integrable_on
            (:real^2) [75]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),11,10,9,8,13,14;
        negligible
        {y | ~((\x.
                    (\p.
                         if fstcart p IN closed_interval [vec 0,vec 1]
                         then complex_mul
                              (complex_div
                               (wirtinger_dbar f (sndcart p))
                              (vector_sub (sndcart p) (g (fstcart p))))
                              (vector_derivative g (at (fstcart p)))
                         else vec 0)
                    (pastecart x y)) absolutely_integrable_on
               (:real^1))} /\
        ((\y.
              integral (:real^1)
              (\x.
                   (\p.
                        if fstcart p IN closed_interval [vec 0,vec 1]
                        then complex_mul
                             (complex_div
                              (wirtinger_dbar f (sndcart p))
                             (vector_sub (sndcart p) (g (fstcart p))))
                             (vector_derivative g (at (fstcart p)))
                        else vec 0)
                   (pastecart x y))) has_integral
         integral (:real^(1,2)finite_sum)
         (\p.
              if fstcart p IN closed_interval [vec 0,vec 1]
              then complex_mul
                   (complex_div (wirtinger_dbar f (sndcart p))
                   (vector_sub (sndcart p) (g (fstcart p))))
                   (vector_derivative g (at (fstcart p)))
              else vec 0))
        (:real^2)
        ==> (\z.
                 complex_mul (Cx (Re (winding_number (g,z))))
                 (wirtinger_dbar f z)) integrable_on
            (:real^2) [76]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FSTCART_PASTECART; SNDCART_PASTECART])),11,10,9,8,13,75;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP FUBINI_ABSOLUTELY_INTEGRABLE_ALT))),11,10,9,8,13,76;
      (wirtinger_dbar f continuous_on (:real^2) /\
       bounded (support vector_add (wirtinger_dbar f) (:real^2)) /\
       g absolutely_continuous_on closed_interval [vec 0,vec 1]
       ==> (\p.
                if fstcart p IN closed_interval [vec 0,vec 1]
                then complex_mul
                     (complex_div (wirtinger_dbar f (sndcart p))
                     (vector_sub (sndcart p) (g (fstcart p))))
                     (vector_derivative g (at (fstcart p)))
                else vec 0) absolutely_integrable_on
           (:real^(1,2)finite_sum))
      ==> (\z.
               complex_mul (Cx (Re (winding_number (g,z))))
               (wirtinger_dbar f z)) integrable_on
          (:real^2) [77]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,9,8,12;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX])),11,10,9,8,77;
    ((\z. wirtinger_dbar f z) continuous_on (:real^2) /\
    bounded (support vector_add (\z. wirtinger_dbar f z) (:real^2)) /\
    g absolutely_continuous_on closed_interval [vec 0,vec 1]
    ==> (\p.
    if fstcart p IN closed_interval [vec 0,vec 1]
     then complex_mul
         (complex_div ((\z. wirtinger_dbar f z) (sndcart p))
         (vector_sub (sndcart p) (g (fstcart p))))
         (vector_derivative g (at (fstcart p)))
     else vec 0) absolutely_integrable_on
    (:real^(1,2)finite_sum))
    ==> (\z. complex_mul (Cx (Re (winding_number (g,z)))) (wirtinger_dbar f z)) integrable_on
    (:real^2) [78]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [ETA_AX]))),6,5,4,3,7;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\z:complex. wirtinger_dbar (f:complex->complex) z";
     parse_term "g:real^1->complex"]
     ABSOLUTELY_INTEGRABLE_CAUCHY_PATH_PRODUCT)),6,5,4,3,78;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ========================================================================= *)
(* Most general Gauss-Green formula: no simple_path, local C^1.              *)
(* Uses smooth extension + Cauchy transform + Fubini.                        *)
(* ========================================================================= *)

let COMPLEX_GREEN_ALT = (fun (goal, (_:tactic)) -> Miz3_inline.prove (goal, ("@binding:100/green.ml:4163:4:COMPLEX_GREEN_ALT:0", {miz|!f g u. (g absolutely_continuous_on interval [vec 0,vec 1] /\
pathfinish g = pathstart g /\
open u /\
inside (path_image g) UNION path_image g SUBSET u /\
f differentiable_on u /\
(forall h. (\z. frechet_derivative f (at z) h) continuous_on u)
==> (\z. Cx (Re (winding_number (g,z))) * wirtinger_dbar f z) integrable_on
    (:real^2) /\
    f path_integrable_on g /\
    Cx (inv (&2)) / ii * path_integral g f =
    integral (:real^2)
    (\z. Cx (Re (winding_number (g,z))) * wirtinger_dbar f z)) by exec_tactic "REPEAT GEN_TAC THEN STRIP_TAC THEN\n  (* Local lemma: Gauss-Green for globally C^1 functions *)\n  let complex_green_univ = (Miz3_import_facts.get \"@binding:100/green.ml:4180:27:__miz3_local_195173:0\") in\n  (* Use smooth extension + local lemma to prove the result *)\n  MP_TAC(ISPECL [`f:complex->complex`; `u:complex->bool`;\n                  `path_image g UNION inside(path_image g):complex->bool`]\n    SMOOTH_EXTENSION_FROM_OPEN) THEN\n  ANTS_TAC THENL\n   [CONJ_TAC THENL\n     [MATCH_MP_TAC COMPACT_WITH_INSIDE THEN\n      MATCH_MP_TAC COMPACT_PATH_IMAGE THEN\n      ASM_MESON_TAC[ABSOLUTELY_CONTINUOUS_IMP_PATH]; ALL_TAC] THEN\n    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN\n    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN\n    ASM_REWRITE_TAC[];\n    ALL_TAC] THEN\n  DISCH_THEN(X_CHOOSE_THEN `ef:complex->complex` STRIP_ASSUME_TAC) THEN\n  SUBGOAL_THEN `open(inside(path_image(g:real^1->complex)))` ASSUME_TAC THENL\n   [MATCH_MP_TAC OPEN_INSIDE THEN MATCH_MP_TAC COMPACT_IMP_CLOSED THEN\n    MATCH_MP_TAC COMPACT_PATH_IMAGE THEN\n    ASM_MESON_TAC[ABSOLUTELY_CONTINUOUS_IMP_PATH]; ALL_TAC] THEN\n  SUBGOAL_THEN\n    `!z. z IN inside(path_image g) ==>\n     frechet_derivative (ef:complex->complex) (at z) =\n     frechet_derivative f (at z)` ASSUME_TAC THENL\n   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN\n    CONV_TAC SYM_CONV THEN\n    MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT THEN\n    MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN\n    EXISTS_TAC `ef:complex->complex` THEN\n    EXISTS_TAC `inside(path_image(g:real^1->complex))` THEN\n    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL\n     [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN\n      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_UNION];\n      ASM_MESON_TAC[FRECHET_DERIVATIVE_WORKS;\n                    differentiable_on; IN_UNIV; WITHIN_UNIV]];\n    ALL_TAC] THEN\n  (* Get integrability, path_integrable and equality from complex_green_univ *)\n  SUBGOAL_THEN\n    `(\\z. Cx(Re(winding_number(g:real^1->complex,z))) *\n          wirtinger_dbar (ef:complex->complex) z)\n     integrable_on (:complex) /\\\n     ef path_integrable_on g /\\\n     Cx(inv(&2)) / ii * path_integral g ef =\n     integral (:complex)\n       (\\z. Cx(Re(winding_number(g:real^1->complex,z))) *\n            wirtinger_dbar ef z)` STRIP_ASSUME_TAC THENL\n   [MATCH_MP_TAC complex_green_univ THEN ASM_REWRITE_TAC[];\n    ALL_TAC] THEN\n  (* Pointwise equality off path: Cx(Re(wn))*dbar ef = Cx(Re(wn))*dbar f *)\n  SUBGOAL_THEN\n    `!z. ~(z IN path_image(g:real^1->complex)) ==>\n         Cx(Re(winding_number(g,z))) *\n         wirtinger_dbar (ef:complex->complex) z =\n         Cx(Re(winding_number(g,z))) * wirtinger_dbar f z`\n    ASSUME_TAC THENL\n   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN\n    SUBGOAL_THEN\n      `z IN inside(path_image(g:real^1->complex)) \\/\n       z IN outside(path_image g)` MP_TAC THENL\n     [MP_TAC(ISPEC `path_image(g:real^1->complex)` INSIDE_UNION_OUTSIDE) THEN\n      REWRITE_TAC[EXTENSION; IN_UNION; IN_DIFF; IN_UNIV] THEN\n      DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[];\n      ALL_TAC] THEN\n    DISCH_THEN DISJ_CASES_TAC THENL\n     [AP_TERM_TAC THEN REWRITE_TAC[wirtinger_dbar; jacobian] THEN\n      ASM_SIMP_TAC[];\n      SUBGOAL_THEN `winding_number(g:real^1->complex,z) = Cx(&0)`\n        SUBST1_TAC THENL\n       [MATCH_MP_TAC WINDING_NUMBER_ZERO_IN_OUTSIDE THEN\n        ASM_MESON_TAC[ABSOLUTELY_CONTINUOUS_IMP_PATH];\n        REWRITE_TAC[RE_CX; COMPLEX_MUL_LZERO]]];\n    ALL_TAC] THEN\n  (* Transfer integrability: Cx(Re(wn))*dbar ef -> Cx(Re(wn))*dbar f *)\n  CONJ_TAC THENL\n   [MP_TAC(CONV_RULE (DEPTH_CONV BETA_CONV) (ISPECL\n      [`\\z:complex. Cx(Re(winding_number(g:real^1->complex,z))) *\n            wirtinger_dbar (ef:complex->complex) z`;\n       `\\z:complex. Cx(Re(winding_number(g:real^1->complex,z))) *\n            wirtinger_dbar (f:complex->complex) z`;\n       `path_image(g:real^1->complex)`;\n       `(:complex)`]\n      INTEGRABLE_SPIKE)) THEN\n    DISCH_THEN(fun th -> MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] th)) THEN\n    REWRITE_TAC[IN_DIFF; IN_UNIV] THEN\n    ASM_MESON_TAC[NEGLIGIBLE_ABSOLUTELY_CONTINUOUS_PATH_IMAGE];\n    ALL_TAC] THEN\n  (* Transfer path_integrable from ef to f *)\n  CONJ_TAC THENL\n   [MATCH_MP_TAC PATH_INTEGRABLE_EQ THEN\n    EXISTS_TAC `ef:complex->complex` THEN ASM_REWRITE_TAC[] THEN\n    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN\n    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_UNION];\n    ALL_TAC] THEN\n  (* Bring equation with ef back as antecedent for SUBST1_TAC flow *)\n  UNDISCH_TAC\n    `Cx(inv(&2)) / ii * path_integral g (ef:complex->complex) =\n     integral (:complex)\n       (\\z. Cx(Re(winding_number(g:real^1->complex,z))) *\n            wirtinger_dbar ef z)` THEN\n  SUBGOAL_THEN\n    `path_integral g (ef:complex->complex) = path_integral g f`\n    SUBST1_TAC THENL\n   [MATCH_MP_TAC PATH_INTEGRAL_EQ THEN\n    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN\n    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_UNION];\n    ALL_TAC] THEN\n  SUBGOAL_THEN\n    `integral (:complex)\n              (\\z. Cx(Re(winding_number(g:real^1->complex,z))) *\n                   wirtinger_dbar (ef:complex->complex) z) =\n     integral (:complex)\n              (\\z. Cx(Re(winding_number(g,z))) *\n                   wirtinger_dbar f z)`\n    SUBST1_TAC THENL\n   [MATCH_MP_TAC INTEGRAL_SPIKE THEN\n    EXISTS_TAC `path_image(g:real^1->complex)` THEN\n    REWRITE_TAC[IN_DIFF; IN_UNIV] THEN\n    ASM_MESON_TAC[NEGLIGIBLE_ABSOLUTELY_CONTINUOUS_PATH_IMAGE];\n    ALL_TAC] THEN\n  DISCH_THEN ACCEPT_TAC";
|miz})))
 (`!f:complex->complex g u.
        g absolutely_continuous_on interval[vec 0,vec 1] /\
        pathfinish g = pathstart g /\
        open u /\
        inside(path_image g) UNION path_image g SUBSET u /\
        f differentiable_on u /\
        (!h:complex. (\z. frechet_derivative f (at z) h) continuous_on u)
        ==> (\z. Cx(Re(winding_number(g,z))) *
                 wirtinger_dbar f z) integrable_on (:complex) /\
            f path_integrable_on g /\
            Cx(inv(&2)) / ii * path_integral g f =
            integral (:complex)
              (\z. Cx(Re(winding_number(g,z))) *
                   wirtinger_dbar f z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* Local lemma: Gauss-Green for globally C^1 functions *)
  let complex_green_univ = Miz3_inline.prove
   (`!f:complex->complex g.
          f differentiable_on (:complex) /\
          (!h. (\z. frechet_derivative f (at z) h) continuous_on (:complex)) /\
          bounded (support (+) f (:complex)) /\
          g absolutely_continuous_on interval[vec 0,vec 1] /\
          pathfinish g = pathstart g
          ==> (\z. Cx(Re(winding_number(g,z))) *
                   wirtinger_dbar f z) integrable_on (:complex) /\
              f path_integrable_on g /\
              Cx(inv(&2)) / ii * path_integral g f =
              integral (:complex)
                (\z. Cx(Re(winding_number(g,z))) *
                     wirtinger_dbar f z)`,
  ("@binding:100/green.ml:4180:27:__miz3_local_195173:0", {miz|!f g.
    f differentiable_on (:real^2) /\
    (!h. (\z. frechet_derivative f (at z) h) continuous_on (:real^2)) /\
    bounded (support vector_add f (:real^2)) /\
    g absolutely_continuous_on closed_interval [vec 0,vec 1] /\
    pathfinish g = pathstart g
    ==> (\z.
             complex_mul (Cx (Re (winding_number (g,z))))
             (wirtinger_dbar f z)) integrable_on
        (:real^2) /\
        f path_integrable_on g /\
        complex_mul (complex_div (Cx (real_inv (real_of_num 2))) ii)
        (path_integral g f) =
        integral (:real^2)
        (\z.
             complex_mul (Cx (Re (winding_number (g,z))))
             (wirtinger_dbar f z)) [1]
proof
  !g f.
      f differentiable_on (:real^2) /\
      (!h. (\z. frechet_derivative f (at z) h) continuous_on (:real^2)) /\
      bounded (support vector_add f (:real^2)) /\
      g absolutely_continuous_on closed_interval [vec 0,vec 1] /\
      pathfinish g = pathstart g
      ==> (\z.
               complex_mul (Cx (Re (winding_number (g,z))))
               (wirtinger_dbar f z)) integrable_on
          (:real^2) /\
          f path_integrable_on g /\
          complex_mul (complex_div (Cx (real_inv (real_of_num 2))) ii)
          (path_integral g f) =
          integral (:real^2)
          (\z.
               complex_mul (Cx (Re (winding_number (g,z))))
               (wirtinger_dbar f z)) [2]
  proof
    let g be real^1->real^2;
    let f be real^2->real^2;
    pathfinish g = pathstart g
    ==> g absolutely_continuous_on closed_interval [vec 0,vec 1]
    ==> bounded (support vector_add f (:real^2))
    ==> (!h. (\z. frechet_derivative f (at z) h) continuous_on (:real^2))
    ==> f differentiable_on (:real^2)
    ==> (\z. complex_mul (Cx (Re (winding_number (g,z)))) (wirtinger_dbar f z)) integrable_on
    (:real^2) /\
    f path_integrable_on g /\
    complex_mul (complex_div (Cx (real_inv (real_of_num 2))) ii)
    (path_integral g f) =
    integral (:real^2)
    (\z. complex_mul (Cx (Re (winding_number (g,z)))) (wirtinger_dbar f z)) [3]
    proof
      assume pathfinish g = pathstart g [4];
      assume (g absolutely_continuous_on closed_interval [vec 0,vec 1]) [5];
      assume bounded (support vector_add f (:real^2)) [6];
      assume !h.
                 (\z. frechet_derivative f (at z) h) continuous_on
                 (:real^2) [7];
      assume f differentiable_on (:real^2) [8];
      (\z. wirtinger_dbar f z) continuous_on (:real^2) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC WIRTINGER_DBAR_CONTINUOUS),8,7,6,5,4,7;
      (\z. wirtinger_dbar f z) continuous_on (:real^2)
      ==> (\z.
               complex_mul (Cx (Re (winding_number (g,z))))
               (wirtinger_dbar f z)) integrable_on
          (:real^2) /\
          f path_integrable_on g /\
          complex_mul (complex_div (Cx (real_inv (real_of_num 2))) ii)
          (path_integral g f) =
          integral (:real^2)
          (\z.
               complex_mul (Cx (Re (winding_number (g,z))))
               (wirtinger_dbar f z)) [10]
      proof
        assume (\z. wirtinger_dbar f z) continuous_on (:real^2) [11];
        f differentiable_on (:real^2) /\
        bounded (support vector_add f (:real^2)) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,11;
        bounded (support vector_add (wirtinger_dbar f) (:real^2)) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC WIRTINGER_DBAR_BOUNDED_SUPPORT),8,7,6,5,4,11,12;
        bounded (support vector_add (wirtinger_dbar f) (:real^2))
        ==> (\z.
                 complex_mul (Cx (Re (winding_number (g,z))))
                 (wirtinger_dbar f z)) integrable_on
            (:real^2) /\
            f path_integrable_on g /\
            complex_mul
            (complex_div (Cx (real_inv (real_of_num 2))) ii)
            (path_integral g f) =
            integral (:real^2)
            (\z.
                 complex_mul (Cx (Re (winding_number (g,z))))
                 (wirtinger_dbar f z)) [14]
        proof
          assume bounded
                 (support vector_add (wirtinger_dbar f) (:real^2)) [15];
          !w.
              integral (:real^2)
              (\z. complex_div (wirtinger_dbar f z) (vector_sub z w)) =
              vector_neg (complex_mul (Cx pi) (f w)) [16]
          proof
            let w be real^2;
            f differentiable_on (:real^2) /\
            (!h.
                 (\z. frechet_derivative f (at z) h) continuous_on
                 (:real^2)) /\
            bounded (support vector_add f (:real^2)) [17]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,11,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CAUCHY_TRANSFORM_INVERTS_DBAR),8,7,6,5,4,11,15,17;
          (!w.
               integral (:real^2)
               (\z. complex_div (wirtinger_dbar f z) (vector_sub z w)) =
               vector_neg (complex_mul (Cx pi) (f w)))
          ==> (\z.
                   complex_mul (Cx (Re (winding_number (g,z))))
                   (wirtinger_dbar f z)) integrable_on
              (:real^2) /\
              f path_integrable_on g /\
              complex_mul
              (complex_div (Cx (real_inv (real_of_num 2))) ii)
              (path_integral g f) =
              integral (:real^2)
              (\z.
                   complex_mul (Cx (Re (winding_number (g,z))))
                   (wirtinger_dbar f z)) [18]
          proof
            assume !w.
                       integral (:real^2)
                       (\z.
                            complex_div (wirtinger_dbar f z)
                            (vector_sub z w)) =
                       vector_neg (complex_mul (Cx pi) (f w)) [19];
            (\z. wirtinger_dbar f z) continuous_on (:real^2) /\
            bounded (support vector_add (wirtinger_dbar f) (:real^2)) /\
            g absolutely_continuous_on closed_interval [vec 0,vec 1] /\
            pathfinish g = pathstart g [20]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,11,15,19;
            (\z.
                 complex_mul (Cx (Re (winding_number (g,z))))
                 (wirtinger_dbar f z)) integrable_on
            (:real^2) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_WINDING_DBAR_PRODUCT),8,7,6,5,4,11,15,19,20;
            (\z.
                 complex_mul (Cx (Re (winding_number (g,z))))
                 (wirtinger_dbar f z)) integrable_on
            (:real^2)
            ==> (\z.
                     complex_mul (Cx (Re (winding_number (g,z))))
                     (wirtinger_dbar f z)) integrable_on
                (:real^2) /\
                f path_integrable_on g /\
                complex_mul
                (complex_div (Cx (real_inv (real_of_num 2))) ii)
                (path_integral g f) =
                integral (:real^2)
                (\z.
                     complex_mul (Cx (Re (winding_number (g,z))))
                     (wirtinger_dbar f z)) [22]
            proof
              assume (\z.
                          complex_mul (Cx (Re (winding_number (g,z))))
                          (wirtinger_dbar f z)) integrable_on
                     (:real^2) [23];
              f continuous_on (:real^2) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_ON),8,7,6,5,4,11,15,19,23,8;
              f continuous_on (:real^2) /\
              path_image g SUBSET (:real^2) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET_UNIV]),8,7,6,5,4,11,15,19,23,24;
              ?s. f continuous_on s /\ path_image g SUBSET s [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(:complex)")),8,7,6,5,4,11,15,19,23,25;
              f continuous_on path_image g [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONTINUOUS_ON_SUBSET),8,7,6,5,4,11,15,19,23,26;
              (f continuous_on path_image g /\
              g absolutely_continuous_on closed_interval [vec 0,vec 1]) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,5,4,11,15,19,23,27,5;
              f path_integrable_on g [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_ABSOLUTELY_CONTINUOUS),8,7,6,5,4,11,15,19,23,28;
              f path_integrable_on g
              ==> (\z.
                       complex_mul (Cx (Re (winding_number (g,z))))
                       (wirtinger_dbar f z)) integrable_on
                  (:real^2) /\
                  f path_integrable_on g /\
                  complex_mul
                  (complex_div (Cx (real_inv (real_of_num 2))) ii)
                  (path_integral g f) =
                  integral (:real^2)
                  (\z.
                       complex_mul (Cx (Re (winding_number (g,z))))
                       (wirtinger_dbar f z)) [30]
              proof
                assume f path_integrable_on g [31];
                path_integral g
                (\w. complex_mul (vector_neg (Cx pi)) (f w)) =
                complex_mul (vector_neg (Cx pi)) (path_integral g f) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PATH_INTEGRAL_COMPLEX_LMUL),8,7,6,5,4,11,15,19,23,31,31;
                path_integral g
                (\w. complex_mul (vector_neg (Cx pi)) (f w)) =
                complex_mul (vector_neg (Cx pi)) (path_integral g f)
                ==> complex_mul (vector_neg (Cx pi))
                    (path_integral g f) =
                    integral (:real^2)
                    (\z.
                         complex_mul (wirtinger_dbar f z)
                         (path_integral g
                         (\w.
                              complex_div (Cx (real_of_num 1))
                              (vector_sub z w)))) [33]
                proof
                  assume path_integral g
                         (\w. complex_mul (vector_neg (Cx pi)) (f w)) =
                         complex_mul (vector_neg (Cx pi))
                         (path_integral g f) [34];
                  path_integral g
                  (\w. complex_mul (vector_neg (Cx pi)) (f w)) =
                  complex_mul (vector_neg (Cx pi)) (path_integral g f)
                  ==> f path_integrable_on g
                  ==> (\z.
                           complex_mul (Cx (Re (winding_number (g,z))))
                           (wirtinger_dbar f z)) integrable_on
                      (:real^2)
                  ==> (!w.
                           integral (:real^2)
                           (\z.
                                complex_div (wirtinger_dbar f z)
                                (vector_sub z w)) =
                           vector_neg (complex_mul (Cx pi) (f w)))
                  ==> bounded
                      (support vector_add (wirtinger_dbar f) (:real^2))
                  ==> wirtinger_dbar f continuous_on (:real^2)
                  ==> (\z. wirtinger_dbar f z) continuous_on (:real^2) /\
                      bounded
                      (support vector_add (\z. wirtinger_dbar f z)
                      (:real^2)) /\
                      g absolutely_continuous_on
                      closed_interval [vec 0,vec 1] /\
                      pathfinish g = pathstart g [35]
                  proof
                    assume path_integral g
                           (\w. complex_mul (vector_neg (Cx pi)) (f w)) =
                           complex_mul (vector_neg (Cx pi))
                           (path_integral g f) [36];
                    assume f path_integrable_on g [37];
                    assume (\z.
                                complex_mul
                                (Cx (Re (winding_number (g,z))))
                                (wirtinger_dbar f z)) integrable_on
                           (:real^2) [38];
                    assume !w.
                               integral (:real^2)
                               (\z.
                                    complex_div (wirtinger_dbar f z)
                                    (vector_sub z w)) =
                               vector_neg (complex_mul (Cx pi) (f w)) [39];
                    assume bounded
                           (support vector_add (wirtinger_dbar f)
                           (:real^2)) [40];
                    assume wirtinger_dbar f continuous_on (:real^2) [41];
                    wirtinger_dbar f continuous_on (:real^2) /\
                    bounded
                    (support vector_add (wirtinger_dbar f) (:real^2)) /\
                    g absolutely_continuous_on
                    closed_interval [vec 0,vec 1] /\
                    pathfinish g = pathstart g [42]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,41,40,39,38,37,36;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),8,7,6,5,4,41,40,39,38,37,36,42;
                  (\z. wirtinger_dbar f z) continuous_on (:real^2) /\
                  bounded
                  (support vector_add (\z. wirtinger_dbar f z)
                  (:real^2)) /\
                  g absolutely_continuous_on
                  closed_interval [vec 0,vec 1] /\
                  pathfinish g = pathstart g [43]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [ETA_AX])),8,7,6,5,4,11,15,19,23,31,34,35;
                  path_integral g
                  (\w.
                       integral (:real^2)
                       (\z.
                            complex_div (wirtinger_dbar f z)
                            (vector_sub z w))) =
                  integral (:real^2)
                  (\z.
                       complex_mul (wirtinger_dbar f z)
                       (path_integral g
                       (\w.
                            complex_div (Cx (real_of_num 1))
                            (vector_sub z w)))) [44]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FUBINI_PATH_AREA),8,7,6,5,4,11,15,19,23,31,34,43;
                  path_integral g
                  (\w.
                       integral (:real^2)
                       (\z.
                            complex_div (wirtinger_dbar f z)
                            (vector_sub z w))) =
                  integral (:real^2)
                  (\z.
                       complex_mul (wirtinger_dbar f z)
                       (path_integral g
                       (\w.
                            complex_div (Cx (real_of_num 1))
                            (vector_sub z w))))
                  ==> complex_mul (vector_neg (Cx pi))
                      (path_integral g f) =
                      integral (:real^2)
                      (\z.
                           complex_mul (wirtinger_dbar f z)
                           (path_integral g
                           (\w.
                                complex_div (Cx (real_of_num 1))
                                (vector_sub z w)))) [45]
                  proof
                    assume path_integral g
                           (\w.
                                integral (:real^2)
                                (\z.
                                     complex_div (wirtinger_dbar f z)
                                     (vector_sub z w))) =
                           integral (:real^2)
                           (\z.
                                complex_mul (wirtinger_dbar f z)
                                (path_integral g
                                (\w.
                                     complex_div (Cx (real_of_num 1))
                                     (vector_sub z w)))) [46];
                    !x.
                        integral (:real^2)
                        (\z.
                             complex_div (wirtinger_dbar f z)
                             (vector_sub z x)) =
                        complex_mul (vector_neg (Cx pi)) (f x) [47]
                    proof
                      let x be real^2;
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COMPLEX_MUL_LNEG]),8,7,6,5,4,11,15,19,23,31,34,46;
                    (\w.
                         integral (:real^2)
                         (\z.
                              complex_div (wirtinger_dbar f z)
                              (vector_sub z w))) =
                    (\w. complex_mul (vector_neg (Cx pi)) (f w)) [48]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),8,7,6,5,4,11,15,19,23,31,34,46,47;
                    (\w.
                         integral (:real^2)
                         (\z.
                              complex_div (wirtinger_dbar f z)
                              (vector_sub z w))) =
                    (\w. complex_mul (vector_neg (Cx pi)) (f w))
                    ==> complex_mul (vector_neg (Cx pi))
                        (path_integral g f) =
                        integral (:real^2)
                        (\z.
                             complex_mul (wirtinger_dbar f z)
                             (path_integral g
                             (\w.
                                  complex_div (Cx (real_of_num 1))
                                  (vector_sub z w)))) [49]
                    proof
                      assume (\w.
                                  integral (:real^2)
                                  (\z.
                                       complex_div (wirtinger_dbar f z)
                                       (vector_sub z w))) =
                             (\w.
                                  complex_mul (vector_neg (Cx pi))
                                  (f w)) [50];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),8,7,6,5,4,11,15,19,23,31,34,46,50;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(\\w. integral (:complex)\n              (\\z. wirtinger_dbar (f:complex->complex) z / (z - w))) =\n       (\\w. --(Cx pi) * f w)")
  ASSUME_TAC),8,7,6,5,4,11,15,19,23,31,34,46,48,49;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "path_integral g\n         (\\w. integral (:complex)\n                (\\z. wirtinger_dbar (f:complex->complex) z / (z - w))) =\n       integral (:complex)\n         (\\z. wirtinger_dbar f z *\n              path_integral g (\\w. Cx(&1) / (z - w)))")
  ASSUME_TAC),8,7,6,5,4,11,15,19,23,31,34,44,45;
                complex_mul (vector_neg (Cx pi)) (path_integral g f) =
                integral (:real^2)
                (\z.
                     complex_mul (wirtinger_dbar f z)
                     (path_integral g
                     (\w.
                          complex_div (Cx (real_of_num 1))
                          (vector_sub z w)))) [51] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "path_integral g (\\w. --(Cx pi) * (f:complex->complex) w) =\n       --(Cx pi) * path_integral g f")
  ASSUME_TAC),8,7,6,5,4,11,15,19,23,31,32,33;
                complex_mul (vector_neg (Cx pi)) (path_integral g f) =
                integral (:real^2)
                (\z.
                     complex_mul (wirtinger_dbar f z)
                     (path_integral g
                     (\w.
                          complex_div (Cx (real_of_num 1))
                          (vector_sub z w))))
                ==> complex_mul
                    (complex_div (Cx (real_inv (real_of_num 2))) ii)
                    (path_integral g f) =
                    integral (:real^2)
                    (\z.
                         complex_mul (Cx (Re (winding_number (g,z))))
                         (wirtinger_dbar f z)) [52]
                proof
                  assume complex_mul (vector_neg (Cx pi))
                         (path_integral g f) =
                         integral (:real^2)
                         (\z.
                              complex_mul (wirtinger_dbar f z)
                              (path_integral g
                              (\w.
                                   complex_div (Cx (real_of_num 1))
                                   (vector_sub z w)))) [53];
                  negligible (path_image g) [54]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NEGLIGIBLE_ABSOLUTELY_CONTINUOUS_PATH_IMAGE]),8,7,6,5,4,11,15,19,23,31,53;
                  !z.
                      z IN (:real^2) DIFF path_image g
                      ==> (\z.
                               complex_mul (wirtinger_dbar f z)
                               (vector_neg
                               (complex_mul (Cx (real_of_num 2))
                               (complex_mul (Cx pi)
                               (complex_mul ii
                               (Cx (Re (winding_number (g,z)))))))))
                          z =
                          (\z.
                               complex_mul (wirtinger_dbar f z)
                               (path_integral g
                               (\w.
                                    complex_div (Cx (real_of_num 1))
                                    (vector_sub z w))))
                          z [55]
                  proof
                    let z be real^2;
                    ~(z IN path_image g)
                    ==> complex_mul (wirtinger_dbar f z)
                        (vector_neg
                        (complex_mul (Cx (real_of_num 2))
                        (complex_mul (Cx pi)
                        (complex_mul ii
                        (Cx (Re (winding_number (g,z)))))))) =
                        complex_mul (wirtinger_dbar f z)
                        (path_integral g
                        (\w.
                             complex_div (Cx (real_of_num 1))
                             (vector_sub z w))) [56]
                    proof
                      assume ~(z IN path_image g) [57];
                      ((\w.
                            complex_div (Cx (real_of_num 1))
                            (vector_sub w z)) has_path_integral
                       complex_mul (Cx (real_of_num 2))
                       (complex_mul (Cx pi)
                       (complex_mul ii (winding_number (g,z)))))
                      g
                      ==> path_integral g
                          (\w.
                               complex_div (Cx (real_of_num 1))
                               (vector_sub z w)) =
                          vector_neg
                          (complex_mul (Cx (real_of_num 2))
                          (complex_mul (Cx pi)
                          (complex_mul ii (winding_number (g,z))))) [58]
                      proof
                        assume ((\w.
                                     complex_div (Cx (real_of_num 1))
                                     (vector_sub w z)) has_path_integral
                                complex_mul (Cx (real_of_num 2))
                                (complex_mul (Cx pi)
                                (complex_mul ii (winding_number (g,z)))))
                               g [59];
                        (\w.
                             complex_div (Cx (real_of_num 1))
                             (vector_sub w z)) path_integrable_on
                        g
                        ==> path_integral g
                            (\w.
                                 complex_div (Cx (real_of_num 1))
                                 (vector_sub z w)) =
                            vector_neg
                            (complex_mul (Cx (real_of_num 2))
                            (complex_mul (Cx pi)
                            (complex_mul ii (winding_number (g,z))))) [60]
                        proof
                          assume (\w.
                                      complex_div (Cx (real_of_num 1))
                                      (vector_sub w z)) path_integrable_on
                                 g [61];
                          path_integral g
                          (\w.
                               complex_div (Cx (real_of_num 1))
                               (vector_sub w z)) =
                          complex_mul (Cx (real_of_num 2))
                          (complex_mul (Cx pi)
                          (complex_mul ii (winding_number (g,z))))
                          ==> path_integral g
                              (\w.
                                   complex_div (Cx (real_of_num 1))
                                   (vector_sub z w)) =
                              vector_neg
                              (complex_mul (Cx (real_of_num 2))
                              (complex_mul (Cx pi)
                              (complex_mul ii (winding_number (g,z))))) [62]
                          proof
                            assume path_integral g
                                   (\w.
                                        complex_div
                                        (Cx (real_of_num 1))
                                        (vector_sub w z)) =
                                   complex_mul (Cx (real_of_num 2))
                                   (complex_mul (Cx pi)
                                   (complex_mul ii
                                   (winding_number (g,z)))) [63];
                            !w.
                                complex_inv (vector_sub z w) =
                                vector_neg
                                (complex_inv (vector_sub w z)) [64]
                            proof
                              let w be real^2;
                              complex_inv (vector_neg (vector_sub w z)) =
                              vector_neg (complex_inv (vector_sub w z)) [65]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [COMPLEX_INV_NEG]),8,7,6,5,4,11,15,19,23,31,53,57,59,61,63;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [GSYM COMPLEX_NEG_SUB]),8,7,6,5,4,11,15,19,23,31,53,57,59,61,63,65;
                            !x.
                                complex_inv (vector_sub z x) =
                                vector_neg
                                (complex_inv (vector_sub x z)) [66]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "w:complex")),8,7,6,5,4,11,15,19,23,31,53,57,59,61,63,64;
                            (\w.
                                 complex_div (Cx (real_of_num 1))
                                 (vector_sub z w)) =
                            (\w.
                                 vector_neg
                                 (complex_div (Cx (real_of_num 1))
                                 (vector_sub w z))) [67]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; complex_div; COMPLEX_MUL_LID]),8,7,6,5,4,11,15,19,23,31,53,57,59,61,63,66;
                            path_integral g
                            (\w.
                                 vector_neg
                                 (complex_div (Cx (real_of_num 1))
                                 (vector_sub w z))) =
                            vector_neg
                            (complex_mul (Cx (real_of_num 2))
                            (complex_mul (Cx pi)
                            (complex_mul ii (winding_number (g,z))))) [68]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [PATH_INTEGRAL_NEG]),8,7,6,5,4,11,15,19,23,31,53,57,59,61,63;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(\\w:complex. Cx(&1) / (z - w)) =\n           (\\w. --(Cx(&1) / (w - z)))")
  SUBST1_TAC),8,7,6,5,4,11,15,19,23,31,53,57,59,61,63,67,68;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP PATH_INTEGRAL_UNIQUE))),8,7,6,5,4,11,15,19,23,31,53,57,59,61,62;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP HAS_PATH_INTEGRAL_INTEGRABLE))),8,7,6,5,4,11,15,19,23,31,53,57,59,60;
                      (g absolutely_continuous_on
                       closed_interval [vec 0,vec 1] /\
                       pathfinish g = pathstart g /\
                       ~(z IN path_image g)
                       ==> ((\w.
                                 complex_div (Cx (real_of_num 1))
                                 (vector_sub w z)) has_path_integral
                            complex_mul (Cx (real_of_num 2))
                            (complex_mul (Cx pi)
                            (complex_mul ii (winding_number (g,z)))))
                           g)
                      ==> path_integral g
                          (\w.
                               complex_div (Cx (real_of_num 1))
                               (vector_sub z w)) =
                          vector_neg
                          (complex_mul (Cx (real_of_num 2))
                          (complex_mul (Cx pi)
                          (complex_mul ii (winding_number (g,z))))) [69]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,11,15,19,23,31,53,57,58;
                      path_integral g
                      (\w.
                           complex_div (Cx (real_of_num 1))
                           (vector_sub z w)) =
                      vector_neg
                      (complex_mul (Cx (real_of_num 2))
                      (complex_mul (Cx pi)
                      (complex_mul ii (winding_number (g,z))))) [70]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "g:real^1->complex"; parse_term "z:complex"]
     HAS_PATH_INTEGRAL_WINDING_NUMBER_AC)),8,7,6,5,4,11,15,19,23,31,53,57,69;
                      path g /\
                      pathfinish g = pathstart g /\
                      ~(z IN path_image g) [71]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ABSOLUTELY_CONTINUOUS_IMP_PATH]),8,7,6,5,4,11,15,19,23,31,53,57;
                      complex_integer (winding_number (g,z)) [72]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGER_WINDING_NUMBER),8,7,6,5,4,11,15,19,23,31,53,57,71;
                      integer (Re (winding_number (g,z))) /\
                      Im (winding_number (g,z)) = (real_of_num 0)
                      ==> Im (winding_number (g,z)) = (real_of_num 0) [73]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),8,7,6,5,4,11,15,19,23,31,53,57;
                      complex_integer (winding_number (g,z))
                      ==> Im (winding_number (g,z)) = (real_of_num 0) [74]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [complex_integer]),8,7,6,5,4,11,15,19,23,31,53,57,73;
                      Im (winding_number (g,z)) = (real_of_num 0) [75]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "complex_integer(winding_number(g:real^1->complex,z))") MP_TAC),8,7,6,5,4,11,15,19,23,31,53,57,72,74;
                      Cx (Re (winding_number (g,z))) =
                      winding_number (g,z) [76]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL; real]),8,7,6,5,4,11,15,19,23,31,53,57,75;
                      vector_neg
                      (complex_mul (Cx (real_of_num 2))
                      (complex_mul (Cx pi)
                      (complex_mul ii (Cx (Re (winding_number (g,z))))))) =
                      vector_neg
                      (complex_mul (Cx (real_of_num 2))
                      (complex_mul (Cx pi)
                      (complex_mul ii (winding_number (g,z))))) [77]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT AP_TERM_TAC),8,7,6,5,4,11,15,19,23,31,53,57,76;
                      vector_neg
                      (complex_mul (Cx (real_of_num 2))
                      (complex_mul (Cx pi)
                      (complex_mul ii (Cx (Re (winding_number (g,z))))))) =
                      path_integral g
                      (\w.
                           complex_div (Cx (real_of_num 1))
                           (vector_sub z w)) [78] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "path_integral g (\\w. Cx(&1) / (z - w)) =\n         --(Cx(&2) * Cx pi * ii * winding_number(g:real^1->complex,z))")
  SUBST1_TAC),8,7,6,5,4,11,15,19,23,31,53,57,70,77;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),8,7,6,5,4,11,15,19,23,31,53,57,78;
                  qed
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DIFF; IN_UNIV])),8,7,6,5,4,11,15,19,23,31,53,56;
                  !x.
                      x IN (:real^2) DIFF path_image g
                      ==> (\z.
                               complex_mul (wirtinger_dbar f z)
                               (vector_neg
                               (complex_mul (Cx (real_of_num 2))
                               (complex_mul (Cx pi)
                               (complex_mul ii
                               (Cx (Re (winding_number (g,z)))))))))
                          x =
                          (\z.
                               complex_mul (wirtinger_dbar f z)
                               (path_integral g
                               (\w.
                                    complex_div (Cx (real_of_num 1))
                                    (vector_sub z w))))
                          x [79]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:complex"))),8,7,6,5,4,11,15,19,23,31,53,55;
                  negligible (path_image g) /\
                  (!x.
                       x IN (:real^2) DIFF path_image g
                       ==> (\z.
                                complex_mul (wirtinger_dbar f z)
                                (vector_neg
                                (complex_mul (Cx (real_of_num 2))
                                (complex_mul (Cx pi)
                                (complex_mul ii
                                (Cx (Re (winding_number (g,z)))))))))
                           x =
                           (\z.
                                complex_mul (wirtinger_dbar f z)
                                (path_integral g
                                (\w.
                                     complex_div (Cx (real_of_num 1))
                                     (vector_sub z w))))
                           x) [80]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC)),8,7,6,5,4,11,15,19,23,31,53,54,79;
                  ?s.
                      negligible s /\
                      (!x.
                           x IN (:real^2) DIFF s
                           ==> (\z.
                                    complex_mul (wirtinger_dbar f z)
                                    (vector_neg
                                    (complex_mul (Cx (real_of_num 2))
                                    (complex_mul (Cx pi)
                                    (complex_mul ii
                                    (Cx (Re (winding_number (g,z)))))))))
                               x =
                               (\z.
                                    complex_mul (wirtinger_dbar f z)
                                    (path_integral g
                                    (\w.
                                         complex_div
                                         (Cx (real_of_num 1))
                                         (vector_sub z w))))
                               x) [81]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "path_image(g:real^1->complex)"))),8,7,6,5,4,11,15,19,23,31,53,80;
                  integral (:real^2)
                  (\z.
                       complex_mul (wirtinger_dbar f z)
                       (path_integral g
                       (\w.
                            complex_div (Cx (real_of_num 1))
                            (vector_sub z w)))) =
                  integral (:real^2)
                  (\z.
                       complex_mul (wirtinger_dbar f z)
                       (vector_neg
                       (complex_mul (Cx (real_of_num 2))
                       (complex_mul (Cx pi)
                       (complex_mul ii
                       (Cx (Re (winding_number (g,z))))))))) [82]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRAL_SPIKE),8,7,6,5,4,11,15,19,23,31,53,81;
                  !x.
                      complex_mul (wirtinger_dbar f x)
                      (vector_neg
                      (complex_mul (Cx (real_of_num 2))
                      (complex_mul (Cx pi)
                      (complex_mul ii (Cx (Re (winding_number (g,x)))))))) =
                      complex_mul
                      (vector_neg
                      (complex_mul (Cx (real_of_num 2))
                      (complex_mul (Cx pi) ii)))
                      (complex_mul (Cx (Re (winding_number (g,x))))
                      (wirtinger_dbar f x)) [83]
                  proof
                    let x be real^2;
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMPLE_COMPLEX_ARITH_TAC),8,7,6,5,4,11,15,19,23,31,53;
                  (\z.
                       complex_mul (wirtinger_dbar f z)
                       (vector_neg
                       (complex_mul (Cx (real_of_num 2))
                       (complex_mul (Cx pi)
                       (complex_mul ii
                       (Cx (Re (winding_number (g,z))))))))) =
                  (\z.
                       complex_mul
                       (vector_neg
                       (complex_mul (Cx (real_of_num 2))
                       (complex_mul (Cx pi) ii)))
                       (complex_mul (Cx (Re (winding_number (g,z))))
                       (wirtinger_dbar f z))) [84]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),8,7,6,5,4,11,15,19,23,31,53,83;
                  integral (:real^2)
                  (\z.
                       complex_mul
                       (vector_neg
                       (complex_mul (Cx (real_of_num 2))
                       (complex_mul (Cx pi) ii)))
                       (complex_mul (Cx (Re (winding_number (g,z))))
                       (wirtinger_dbar f z))) =
                  complex_mul
                  (vector_neg
                  (complex_mul (Cx (real_of_num 2))
                  (complex_mul (Cx pi) ii)))
                  (integral (:real^2)
                  (\z.
                       complex_mul (Cx (Re (winding_number (g,z))))
                       (wirtinger_dbar f z))) [85]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [INTEGRAL_COMPLEX_LMUL]),8,7,6,5,4,11,15,19,23,31,53;
                  integral (:real^2)
                  (\z.
                       complex_mul (wirtinger_dbar f z)
                       (vector_neg
                       (complex_mul (Cx (real_of_num 2))
                       (complex_mul (Cx pi)
                       (complex_mul ii
                       (Cx (Re (winding_number (g,z))))))))) =
                  complex_mul
                  (vector_neg
                  (complex_mul (Cx (real_of_num 2))
                  (complex_mul (Cx pi) ii)))
                  (integral (:real^2)
                  (\z.
                       complex_mul (Cx (Re (winding_number (g,z))))
                       (wirtinger_dbar f z))) [86] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(\\z. wirtinger_dbar (f:complex->complex) z *\n            (--(Cx(&2) * Cx pi * ii *\n                Cx(Re(winding_number(g:real^1->complex,z)))))) =\n       (\\z. --(Cx(&2) * Cx pi * ii) *\n            (Cx(Re(winding_number(g,z))) * wirtinger_dbar f z))")
  SUBST1_TAC),8,7,6,5,4,11,15,19,23,31,53,84,85;
                  integral (:real^2)
                  (\z.
                       complex_mul (wirtinger_dbar f z)
                       (path_integral g
                       (\w.
                            complex_div (Cx (real_of_num 1))
                            (vector_sub z w)))) =
                  complex_mul
                  (vector_neg
                  (complex_mul (Cx (real_of_num 2))
                  (complex_mul (Cx pi) ii)))
                  (integral (:real^2)
                  (\z.
                       complex_mul (Cx (Re (winding_number (g,z))))
                       (wirtinger_dbar f z))) [87] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "integral (:complex)\n         (\\z. wirtinger_dbar (f:complex->complex) z *\n              path_integral g (\\w. Cx(&1) / (z - w))) =\n       integral (:complex)\n         (\\z. wirtinger_dbar f z *\n              (--(Cx(&2) * Cx pi * ii *\n                  Cx(Re(winding_number(g:real^1->complex,z))))))")
  SUBST1_TAC),8,7,6,5,4,11,15,19,23,31,53,82,86;
                  complex_mul (vector_neg (Cx pi)) (path_integral g f) =
                  complex_mul
                  (vector_neg
                  (complex_mul (Cx (real_of_num 2))
                  (complex_mul (Cx pi) ii)))
                  (integral (:real^2)
                  (\z.
                       complex_mul (Cx (Re (winding_number (g,z))))
                       (wirtinger_dbar f z))) [88]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,11,15,19,23,31,53,87;
                  complex_mul (vector_neg (Cx pi)) (path_integral g f) =
                  complex_mul
                  (vector_neg
                  (complex_mul (Cx (real_of_num 2))
                  (complex_mul (Cx pi) ii)))
                  (integral (:real^2)
                  (\z.
                       complex_mul (Cx (Re (winding_number (g,z))))
                       (wirtinger_dbar f z)))
                  ==> complex_mul
                      (complex_div (Cx (real_inv (real_of_num 2))) ii)
                      (path_integral g f) =
                      integral (:real^2)
                      (\z.
                           complex_mul (Cx (Re (winding_number (g,z))))
                           (wirtinger_dbar f z)) [89]
                  proof
                    assume complex_mul (vector_neg (Cx pi))
                           (path_integral g f) =
                           complex_mul
                           (vector_neg
                           (complex_mul (Cx (real_of_num 2))
                           (complex_mul (Cx pi) ii)))
                           (integral (:real^2)
                           (\z.
                                complex_mul
                                (Cx (Re (winding_number (g,z))))
                                (wirtinger_dbar f z))) [90];
                    complex_mul (vector_neg (Cx pi))
                    (path_integral g f) =
                    complex_mul
                    (vector_neg
                    (complex_mul (Cx (real_of_num 2))
                    (complex_mul (Cx pi) ii)))
                    (integral (:real^2)
                    (\z.
                         complex_mul (Cx (Re (winding_number (g,z))))
                         (wirtinger_dbar f z)))
                    ==> ~(Cx pi = Cx (real_of_num 0))
                    ==> ~(complex_mul (Cx (real_of_num 2))
                          (complex_mul (Cx pi) ii) =
                          Cx (real_of_num 0))
                    ==> complex_mul
                        (complex_div (complex_inv (Cx (real_of_num 2)))
                        ii)
                        (path_integral g f) =
                        integral (:real^2)
                        (\z.
                             complex_mul
                             (Cx (Re (winding_number (g,z))))
                             (wirtinger_dbar f z)) [91]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC COMPLEX_FIELD),8,7,6,5,4,11,15,19,23,31,53;
                    complex_mul (vector_neg (Cx pi))
                    (path_integral g f) =
                    complex_mul
                    (vector_neg
                    (complex_mul (Cx (real_of_num 2))
                    (complex_mul (Cx pi) ii)))
                    (integral (:real^2)
                    (\z.
                         complex_mul (Cx (Re (winding_number (g,z))))
                         (wirtinger_dbar f z)))
                    ==> ~(Cx pi = Cx (real_of_num 0))
                    ==> ~(complex_mul (Cx (real_of_num 2))
                          (complex_mul (Cx pi) ii) =
                          Cx (real_of_num 0))
                    ==> complex_mul
                        (complex_div (Cx (real_inv (real_of_num 2)))
                        ii)
                        (path_integral g f) =
                        integral (:real^2)
                        (\z.
                             complex_mul
                             (Cx (Re (winding_number (g,z))))
                             (wirtinger_dbar f z)) [92]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CX_INV]),8,7,6,5,4,11,15,19,23,31,53,91;
                    ~(Cx pi = Cx (real_of_num 0))
                    ==> ~(complex_mul (Cx (real_of_num 2))
                          (complex_mul (Cx pi) ii) =
                          Cx (real_of_num 0))
                    ==> complex_mul
                        (complex_div (Cx (real_inv (real_of_num 2)))
                        ii)
                        (path_integral g f) =
                        integral (:real^2)
                        (\z.
                             complex_mul
                             (Cx (Re (winding_number (g,z))))
                             (wirtinger_dbar f z)) [93]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "--(Cx pi) * path_integral g (f:complex->complex) =\n     --(Cx(&2) * Cx pi * ii) *\n     integral (:complex)\n       (\\z. Cx(Re(winding_number(g:real^1->complex,z))) *\n            wirtinger_dbar f z)")),8,7,6,5,4,11,15,19,23,31,53,90,92;
                    ~(complex_mul (Cx (real_of_num 2))
                      (complex_mul (Cx pi) ii) =
                      Cx (real_of_num 0))
                    ==> complex_mul
                        (complex_div (Cx (real_inv (real_of_num 2)))
                        ii)
                        (path_integral g f) =
                        integral (:real^2)
                        (\z.
                             complex_mul
                             (Cx (Re (winding_number (g,z))))
                             (wirtinger_dbar f z)) [94]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC CX_PI_NZ),8,7,6,5,4,11,15,19,23,31,53,90,93;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC CX_2PII_NZ),8,7,6,5,4,11,15,19,23,31,53,90,94;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "--(Cx pi) * path_integral g (f:complex->complex) =\n     --(Cx(&2) * Cx pi * ii) *\n     integral (:complex)\n       (\\z. Cx(Re(winding_number(g:real^1->complex,z))) *\n            wirtinger_dbar f z)")
  ASSUME_TAC),8,7,6,5,4,11,15,19,23,31,53,88,89;
                complex_mul
                (complex_div (Cx (real_inv (real_of_num 2))) ii)
                (path_integral g f) =
                integral (:real^2)
                (\z.
                     complex_mul (Cx (Re (winding_number (g,z))))
                     (wirtinger_dbar f z)) [95] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "--(Cx pi) * path_integral g (f:complex->complex) =\n     integral (:complex)\n       (\\z. wirtinger_dbar f z *\n            path_integral g (\\w. Cx(&1) / (z - w)))")
  ASSUME_TAC),8,7,6,5,4,11,15,19,23,31,51,52;
                f path_integrable_on g /\
                complex_mul
                (complex_div (Cx (real_inv (real_of_num 2))) ii)
                (path_integral g f) =
                integral (:real^2)
                (\z.
                     complex_mul (Cx (Re (winding_number (g,z))))
                     (wirtinger_dbar f z)) [96]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,5,4,11,15,19,23,31,31,95;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,5,4,11,15,19,23,31,23,96;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(f:complex->complex) path_integrable_on g")
  ASSUME_TAC),8,7,6,5,4,11,15,19,23,29,30;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(\\z. Cx(Re(winding_number(g:real^1->complex,z))) *\n          wirtinger_dbar (f:complex->complex) z) integrable_on (:complex)")
  ASSUME_TAC),8,7,6,5,4,11,15,19,21,22;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!w. integral (:complex)\n           (\\z. wirtinger_dbar (f:complex->complex) z / (z - w)) =\n         --(Cx pi * f w)")
  ASSUME_TAC),8,7,6,5,4,11,15,16,18;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "bounded (support (+) (wirtinger_dbar (f:complex->complex)) (:complex))")
  ASSUME_TAC),8,7,6,5,4,11,13,14;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(\\z. wirtinger_dbar (f:complex->complex) z) continuous_on (:complex)")
  ASSUME_TAC),8,7,6,5,4,9,10;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})) in
  (* Use smooth extension + local lemma to prove the result *)
  MP_TAC(ISPECL [`f:complex->complex`; `u:complex->bool`;
                  `path_image g UNION inside(path_image g):complex->bool`]
    SMOOTH_EXTENSION_FROM_OPEN) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_WITH_INSIDE THEN
      MATCH_MP_TAC COMPACT_PATH_IMAGE THEN
      ASM_MESON_TAC[ABSOLUTELY_CONTINUOUS_IMP_PATH]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ef:complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `open(inside(path_image(g:real^1->complex)))` ASSUME_TAC THENL
   [MATCH_MP_TAC OPEN_INSIDE THEN MATCH_MP_TAC COMPACT_IMP_CLOSED THEN
    MATCH_MP_TAC COMPACT_PATH_IMAGE THEN
    ASM_MESON_TAC[ABSOLUTELY_CONTINUOUS_IMP_PATH]; ALL_TAC] THEN
  SUBGOAL_THEN
    `!z. z IN inside(path_image g) ==>
     frechet_derivative (ef:complex->complex) (at z) =
     frechet_derivative f (at z)` ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT THEN
    MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    EXISTS_TAC `ef:complex->complex` THEN
    EXISTS_TAC `inside(path_image(g:real^1->complex))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_UNION];
      ASM_MESON_TAC[FRECHET_DERIVATIVE_WORKS;
                    differentiable_on; IN_UNIV; WITHIN_UNIV]];
    ALL_TAC] THEN
  (* Get integrability, path_integrable and equality from complex_green_univ *)
  SUBGOAL_THEN
    `(\z. Cx(Re(winding_number(g:real^1->complex,z))) *
          wirtinger_dbar (ef:complex->complex) z)
     integrable_on (:complex) /\
     ef path_integrable_on g /\
     Cx(inv(&2)) / ii * path_integral g ef =
     integral (:complex)
       (\z. Cx(Re(winding_number(g:real^1->complex,z))) *
            wirtinger_dbar ef z)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC complex_green_univ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* Pointwise equality off path: Cx(Re(wn))*dbar ef = Cx(Re(wn))*dbar f *)
  SUBGOAL_THEN
    `!z. ~(z IN path_image(g:real^1->complex)) ==>
         Cx(Re(winding_number(g,z))) *
         wirtinger_dbar (ef:complex->complex) z =
         Cx(Re(winding_number(g,z))) * wirtinger_dbar f z`
    ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
      `z IN inside(path_image(g:real^1->complex)) \/
       z IN outside(path_image g)` MP_TAC THENL
     [MP_TAC(ISPEC `path_image(g:real^1->complex)` INSIDE_UNION_OUTSIDE) THEN
      REWRITE_TAC[EXTENSION; IN_UNION; IN_DIFF; IN_UNIV] THEN
      DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN DISJ_CASES_TAC THENL
     [AP_TERM_TAC THEN REWRITE_TAC[wirtinger_dbar; jacobian] THEN
      ASM_SIMP_TAC[];
      SUBGOAL_THEN `winding_number(g:real^1->complex,z) = Cx(&0)`
        SUBST1_TAC THENL
       [MATCH_MP_TAC WINDING_NUMBER_ZERO_IN_OUTSIDE THEN
        ASM_MESON_TAC[ABSOLUTELY_CONTINUOUS_IMP_PATH];
        REWRITE_TAC[RE_CX; COMPLEX_MUL_LZERO]]];
    ALL_TAC] THEN
  (* Transfer integrability: Cx(Re(wn))*dbar ef -> Cx(Re(wn))*dbar f *)
  CONJ_TAC THENL
   [MP_TAC(CONV_RULE (DEPTH_CONV BETA_CONV) (ISPECL
      [`\z:complex. Cx(Re(winding_number(g:real^1->complex,z))) *
            wirtinger_dbar (ef:complex->complex) z`;
       `\z:complex. Cx(Re(winding_number(g:real^1->complex,z))) *
            wirtinger_dbar (f:complex->complex) z`;
       `path_image(g:real^1->complex)`;
       `(:complex)`]
      INTEGRABLE_SPIKE)) THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] th)) THEN
    REWRITE_TAC[IN_DIFF; IN_UNIV] THEN
    ASM_MESON_TAC[NEGLIGIBLE_ABSOLUTELY_CONTINUOUS_PATH_IMAGE];
    ALL_TAC] THEN
  (* Transfer path_integrable from ef to f *)
  CONJ_TAC THENL
   [MATCH_MP_TAC PATH_INTEGRABLE_EQ THEN
    EXISTS_TAC `ef:complex->complex` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_UNION];
    ALL_TAC] THEN
  (* Bring equation with ef back as antecedent for SUBST1_TAC flow *)
  UNDISCH_TAC
    `Cx(inv(&2)) / ii * path_integral g (ef:complex->complex) =
     integral (:complex)
       (\z. Cx(Re(winding_number(g:real^1->complex,z))) *
            wirtinger_dbar ef z)` THEN
  SUBGOAL_THEN
    `path_integral g (ef:complex->complex) = path_integral g f`
    SUBST1_TAC THENL
   [MATCH_MP_TAC PATH_INTEGRAL_EQ THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_UNION];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `integral (:complex)
              (\z. Cx(Re(winding_number(g:real^1->complex,z))) *
                   wirtinger_dbar (ef:complex->complex) z) =
     integral (:complex)
              (\z. Cx(Re(winding_number(g,z))) *
                   wirtinger_dbar f z)`
    SUBST1_TAC THENL
   [MATCH_MP_TAC INTEGRAL_SPIKE THEN
    EXISTS_TAC `path_image(g:real^1->complex)` THEN
    REWRITE_TAC[IN_DIFF; IN_UNIV] THEN
    ASM_MESON_TAC[NEGLIGIBLE_ABSOLUTELY_CONTINUOUS_PATH_IMAGE];
    ALL_TAC] THEN
  DISCH_THEN ACCEPT_TAC);;

(* Relational form: replaces Cx(Re(winding_number)) with winding_number      *)
(* (they agree a.e. since winding_number is integer off path_image g).       *)
let COMPLEX_GREEN = Miz3_inline.prove
 (`!f:complex->complex g u.
        g absolutely_continuous_on interval[vec 0,vec 1] /\
        pathfinish g = pathstart g /\
        open u /\
        inside(path_image g) UNION path_image g SUBSET u /\
        f differentiable_on u /\
        (!h:complex. (\z. frechet_derivative f (at z) h) continuous_on u)
        ==> (\z. winding_number(g,z) * wirtinger_dbar f z)
            integrable_on (:complex) /\
            f path_integrable_on g /\
            path_integral g f =
            Cx(&2) * ii *
            integral (:complex)
                     (\z. winding_number(g,z) * wirtinger_dbar f z)`,
  ("@binding:100/green.ml:4455:4:COMPLEX_GREEN:0", {miz|!f g u.
    g absolutely_continuous_on closed_interval [vec 0,vec 1] /\
    pathfinish g = pathstart g /\
    open u /\
    inside (path_image g) UNION path_image g SUBSET u /\
    f differentiable_on u /\
    (!h. (\z. frechet_derivative f (at z) h) continuous_on u)
    ==> (\z. complex_mul (winding_number (g,z)) (wirtinger_dbar f z)) integrable_on
        (:real^2) /\
        f path_integrable_on g /\
        path_integral g f =
        complex_mul (Cx (real_of_num 2))
        (complex_mul ii
        (integral (:real^2)
        (\z. complex_mul (winding_number (g,z)) (wirtinger_dbar f z)))) [1]
proof
  !u g f.
      g absolutely_continuous_on closed_interval [vec 0,vec 1] /\
      pathfinish g = pathstart g /\
      open u /\
      inside (path_image g) UNION path_image g SUBSET u /\
      f differentiable_on u /\
      (!h. (\z. frechet_derivative f (at z) h) continuous_on u)
      ==> (\z. complex_mul (winding_number (g,z)) (wirtinger_dbar f z)) integrable_on
          (:real^2) /\
          f path_integrable_on g /\
          path_integral g f =
          complex_mul (Cx (real_of_num 2))
          (complex_mul ii
          (integral (:real^2)
          (\z. complex_mul (winding_number (g,z)) (wirtinger_dbar f z)))) [2]
  proof
    let u be real^2->bool;
    let g be real^1->real^2;
    let f be real^2->real^2;
    g absolutely_continuous_on closed_interval [vec 0,vec 1] /\
    pathfinish g = pathstart g /\
    open u /\
    inside (path_image g) UNION path_image g SUBSET u /\
    f differentiable_on u /\
    (!h. (\z. frechet_derivative f (at z) h) continuous_on u)
    ==> (\z. complex_mul (winding_number (g,z)) (wirtinger_dbar f z)) integrable_on
    (:real^2) /\
    f path_integrable_on g /\
    path_integral g f =
    complex_mul (Cx (real_of_num 2))
    (complex_mul ii
    (integral (:real^2)
    (\z. complex_mul (winding_number (g,z)) (wirtinger_dbar f z)))) [3]
    proof
      assume g absolutely_continuous_on closed_interval [vec 0,vec 1] /\
             pathfinish g = pathstart g /\
             open u /\
             inside (path_image g) UNION path_image g SUBSET u /\
             f differentiable_on u /\
             (!h. (\z. frechet_derivative f (at z) h) continuous_on u) [4];
      (!h. (\z. frechet_derivative f (at z) h) continuous_on u)
      ==> f differentiable_on u
      ==> inside (path_image g) UNION path_image g SUBSET u
      ==> open u
      ==> pathfinish g = pathstart g
      ==> g absolutely_continuous_on closed_interval [vec 0,vec 1]
      ==> (\z.
               complex_mul (Cx (Re (winding_number (g,z))))
               (wirtinger_dbar f z)) integrable_on
          (:real^2) /\
          f path_integrable_on g /\
          complex_mul (complex_div (Cx (real_inv (real_of_num 2))) ii)
          (path_integral g f) =
          integral (:real^2)
          (\z.
               complex_mul (Cx (Re (winding_number (g,z))))
               (wirtinger_dbar f z))
      ==> (\z. complex_mul (winding_number (g,z)) (wirtinger_dbar f z)) integrable_on
          (:real^2) /\
          f path_integrable_on g /\
          path_integral g f =
          complex_mul (Cx (real_of_num 2))
          (complex_mul ii
          (integral (:real^2)
          (\z. complex_mul (winding_number (g,z)) (wirtinger_dbar f z)))) [5]
      proof
        assume !h. (\z. frechet_derivative f (at z) h) continuous_on u [6];
        assume f differentiable_on u [7];
        assume inside (path_image g) UNION path_image g SUBSET u [8];
        assume open u [9];
        assume pathfinish g = pathstart g [10];
        assume (g absolutely_continuous_on closed_interval [vec 0,vec 1]) [11];
        path_integral g f =
        complex_mul (Cx (real_of_num 2))
        (complex_mul ii
        (integral (:real^2)
        (\z.
             complex_mul (Cx (Re (winding_number (g,z))))
             (wirtinger_dbar f z))))
        ==> f path_integrable_on g
        ==> (\z.
                 complex_mul (Cx (Re (winding_number (g,z))))
                 (wirtinger_dbar f z)) integrable_on
            (:real^2)
        ==> (\z.
                 complex_mul (winding_number (g,z))
                 (wirtinger_dbar f z)) integrable_on
            (:real^2) /\
            f path_integrable_on g /\
            path_integral g f =
            complex_mul (Cx (real_of_num 2))
            (complex_mul ii
            (integral (:real^2)
            (\z.
                 complex_mul (winding_number (g,z))
                 (wirtinger_dbar f z)))) [12]
        proof
          assume path_integral g f =
                 complex_mul (Cx (real_of_num 2))
                 (complex_mul ii
                 (integral (:real^2)
                 (\z.
                      complex_mul (Cx (Re (winding_number (g,z))))
                      (wirtinger_dbar f z)))) [13];
          assume f path_integrable_on g [14];
          assume (\z.
                      complex_mul (Cx (Re (winding_number (g,z))))
                      (wirtinger_dbar f z)) integrable_on
                 (:real^2) [15];
          path g [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ABSOLUTELY_CONTINUOUS_IMP_PATH]),11,10,9,8,7,6,15,14,13;
          path g
          ==> (\z.
                   complex_mul (winding_number (g,z))
                   (wirtinger_dbar f z)) integrable_on
              (:real^2) /\
              f path_integrable_on g /\
              path_integral g f =
              complex_mul (Cx (real_of_num 2))
              (complex_mul ii
              (integral (:real^2)
              (\z.
                   complex_mul (winding_number (g,z))
                   (wirtinger_dbar f z)))) [17]
          proof
            assume path g [18];
            negligible (path_image g) [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NEGLIGIBLE_ABSOLUTELY_CONTINUOUS_PATH_IMAGE]),11,10,9,8,7,6,15,14,13,18;
            !x.
                ~(x IN path_image g)
                ==> complex_mul (winding_number (g,x))
                    (wirtinger_dbar f x) =
                    complex_mul (Cx (Re (winding_number (g,x))))
                    (wirtinger_dbar f x) [20]
            proof
              let x be real^2;
              assume ~(x IN path_image g) [21];
              Im (winding_number (g,x)) = (real_of_num 0) [22]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [INTEGER_WINDING_NUMBER; complex_integer]),11,10,9,8,7,6,15,14,13,18,21;
              Cx (Re (winding_number (g,x))) = winding_number (g,x) [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL; real]),11,10,9,8,7,6,15,14,13,18,21,22;
              winding_number (g,x) = Cx (Re (winding_number (g,x))) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),11,10,9,8,7,6,15,14,13,18,21,23;
              complex_mul (winding_number (g,x)) =
              complex_mul (Cx (Re (winding_number (g,x)))) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),11,10,9,8,7,6,15,14,13,18,21,24;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),11,10,9,8,7,6,15,14,13,18,21,25;
            negligible (path_image g) /\
            (!x.
                 ~(x IN path_image g)
                 ==> complex_mul (winding_number (g,x))
                     (wirtinger_dbar f x) =
                     complex_mul (Cx (Re (winding_number (g,x))))
                     (wirtinger_dbar f x)) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),11,10,9,8,7,6,15,14,13,18,19,20;
            (negligible (path_image g) /\
             (!x.
                  ~(x IN path_image g)
                  ==> complex_mul (winding_number (g,x))
                      (wirtinger_dbar f x) =
                      complex_mul (Cx (Re (winding_number (g,x))))
                      (wirtinger_dbar f x))) /\
            (\z.
                 complex_mul (Cx (Re (winding_number (g,z))))
                 (wirtinger_dbar f z)) integrable_on
            (:real^2) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),11,10,9,8,7,6,15,14,13,18,26,15;
            (negligible (path_image g) /\
             (!x.
                  x IN (:real^2) DIFF path_image g
                  ==> complex_mul (winding_number (g,x))
                      (wirtinger_dbar f x) =
                      complex_mul (Cx (Re (winding_number (g,x))))
                      (wirtinger_dbar f x))) /\
            (\z.
                 complex_mul (Cx (Re (winding_number (g,z))))
                 (wirtinger_dbar f z)) integrable_on
            (:real^2) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DIFF; IN_UNIV]),11,10,9,8,7,6,15,14,13,18,27;
            (negligible (path_image g) /\
             (!x.
                  x IN (:real^2) DIFF path_image g
                  ==> complex_mul (winding_number (g,x))
                      (wirtinger_dbar f x) =
                      complex_mul (Cx (Re (winding_number (g,x))))
                      (wirtinger_dbar f x))
             ==> (\z.
                      complex_mul (Cx (Re (winding_number (g,z))))
                      (wirtinger_dbar f z)) integrable_on
                 (:real^2)
             ==> (\z.
                      complex_mul (winding_number (g,z))
                      (wirtinger_dbar f z)) integrable_on
                 (:real^2))
            ==> (\z.
                     complex_mul (winding_number (g,z))
                     (wirtinger_dbar f z)) integrable_on
                (:real^2) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> MATCH_MP_TAC (REWRITE_RULE [IMP_IMP] th))),11,10,9,8,7,6,15,14,13,18,28;
            (\z.
                 complex_mul (winding_number (g,z))
                 (wirtinger_dbar f z)) integrable_on
            (:real^2) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (CONV_RULE (DEPTH_CONV BETA_CONV)
     (ISPECL
        [parse_term
           "\\z:complex. Cx(Re(winding_number(g:real^1->complex,z))) *\n            wirtinger_dbar (f:complex->complex) z";
        parse_term
          "\\z:complex. winding_number(g:real^1->complex,z) *\n            wirtinger_dbar (f:complex->complex) z";
        parse_term "path_image(g:real^1->complex)";
        parse_term "(:complex)"] INTEGRABLE_SPIKE))),11,10,9,8,7,6,15,14,13,18,29;
            negligible (path_image g) /\
            (!x.
                 x IN (:real^2) DIFF path_image g
                 ==> (\z.
                          complex_mul (winding_number (g,z))
                          (wirtinger_dbar f z))
                     x =
                     (\z.
                          complex_mul (Cx (Re (winding_number (g,z))))
                          (wirtinger_dbar f z))
                     x) [31]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [NEGLIGIBLE_ABSOLUTELY_CONTINUOUS_PATH_IMAGE; IN_DIFF; IN_UNIV])),11,10,9,8,7,6,15,14,13,18,20;
            ?s.
                negligible s /\
                (!x.
                     x IN (:real^2) DIFF s
                     ==> (\z.
                              complex_mul (winding_number (g,z))
                              (wirtinger_dbar f z))
                         x =
                         (\z.
                              complex_mul
                              (Cx (Re (winding_number (g,z))))
                              (wirtinger_dbar f z))
                         x) [32]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "path_image g:complex->bool"))),11,10,9,8,7,6,15,14,13,18,31;
            integral (:real^2)
            (\z.
                 complex_mul (Cx (Re (winding_number (g,z))))
                 (wirtinger_dbar f z)) =
            integral (:real^2)
            (\z.
                 complex_mul (winding_number (g,z))
                 (wirtinger_dbar f z)) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRAL_SPIKE),11,10,9,8,7,6,15,14,13,18,32;
            complex_mul (Cx (real_of_num 2))
            (complex_mul ii
            (integral (:real^2)
            (\z.
                 complex_mul (Cx (Re (winding_number (g,z))))
                 (wirtinger_dbar f z)))) =
            complex_mul (Cx (real_of_num 2))
            (complex_mul ii
            (integral (:real^2)
            (\z.
                 complex_mul (winding_number (g,z))
                 (wirtinger_dbar f z)))) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 2 AP_TERM_TAC),11,10,9,8,7,6,15,14,13,18,33;
            path_integral g f =
            complex_mul (Cx (real_of_num 2))
            (complex_mul ii
            (integral (:real^2)
            (\z.
                 complex_mul (winding_number (g,z))
                 (wirtinger_dbar f z)))) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,9,8,7,6,15,14,13,18,34;
            f path_integrable_on g /\
            path_integral g f =
            complex_mul (Cx (real_of_num 2))
            (complex_mul ii
            (integral (:real^2)
            (\z.
                 complex_mul (winding_number (g,z))
                 (wirtinger_dbar f z)))) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),11,10,9,8,7,6,15,14,13,18,14,35;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),11,10,9,8,7,6,15,14,13,18,30,36;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "path(g:real^1->complex)") ASSUME_TAC),11,10,9,8,7,6,15,14,13,16,17;
        (\z.
             complex_mul (Cx (Re (winding_number (g,z))))
             (wirtinger_dbar f z)) integrable_on
        (:real^2) /\
        f path_integrable_on g /\
        path_integral g f =
        complex_mul (Cx (real_of_num 2))
        (complex_mul ii
        (integral (:real^2)
        (\z.
             complex_mul (Cx (Re (winding_number (g,z))))
             (wirtinger_dbar f z))))
        ==> (\z.
                 complex_mul (winding_number (g,z))
                 (wirtinger_dbar f z)) integrable_on
            (:real^2) /\
            f path_integrable_on g /\
            path_integral g f =
            complex_mul (Cx (real_of_num 2))
            (complex_mul ii
            (integral (:real^2)
            (\z.
                 complex_mul (winding_number (g,z))
                 (wirtinger_dbar f z)))) [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),11,10,9,8,7,6,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [CX_INV;
  COMPLEX_FIELD
    (parse_term "inv(Cx(&2)) / ii * x = y <=> x = Cx(&2) * ii * y")]),11,10,9,8,7,6,37;
      (\z.
           complex_mul (Cx (Re (winding_number (g,z))))
           (wirtinger_dbar f z)) integrable_on
      (:real^2) /\
      f path_integrable_on g /\
      complex_mul (complex_div (Cx (real_inv (real_of_num 2))) ii)
      (path_integral g f) =
      integral (:real^2)
      (\z.
           complex_mul (Cx (Re (winding_number (g,z))))
           (wirtinger_dbar f z))
      ==> (\z. complex_mul (winding_number (g,z)) (wirtinger_dbar f z)) integrable_on
          (:real^2) /\
          f path_integrable_on g /\
          path_integral g f =
          complex_mul (Cx (real_of_num 2))
          (complex_mul ii
          (integral (:real^2)
          (\z. complex_mul (winding_number (g,z)) (wirtinger_dbar f z)))) [38]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM STRIP_ASSUME_TAC),4,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP COMPLEX_GREEN_ALT))),4,38;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}))

(* Restrict integral to inside(path_image g): winding_number = 0 outside.    *)
let COMPLEX_GREEN_INSIDE = Miz3_inline.prove
 (`!f:complex->complex g u.
        g absolutely_continuous_on interval[vec 0,vec 1] /\
        pathfinish g = pathstart g /\
        open u /\
        inside(path_image g) UNION path_image g SUBSET u /\
        f differentiable_on u /\
        (!h:complex. (\z. frechet_derivative f (at z) h) continuous_on u)
        ==> (\z. winding_number(g,z) * wirtinger_dbar f z)
            integrable_on inside(path_image g) /\
            f path_integrable_on g /\
            path_integral g f =
            Cx(&2) * ii *
            integral (inside(path_image g))
                     (\z. winding_number(g,z) * wirtinger_dbar f z)`,
  ("@binding:100/green.ml:4508:4:COMPLEX_GREEN_INSIDE:0", {miz|!f g u. (g absolutely_continuous_on interval [vec 0,vec 1] /\
pathfinish g = pathstart g /\
open u /\
inside (path_image g) UNION path_image g SUBSET u /\
f differentiable_on u /\
(forall h. (\z. frechet_derivative f (at z) h) continuous_on u)
==> (\z. winding_number (g,z) * wirtinger_dbar f z) integrable_on
    inside (path_image g) /\
    f path_integrable_on g /\
    path_integral g f =
    Cx (&2) *
    ii *
    integral (inside (path_image g))
    (\z. winding_number (g,z) * wirtinger_dbar f z))
proof
  let f be real^2->real^2;
  let g be real^1->real^2;
  let u be real^2->bool;
  assume g absolutely_continuous_on interval [vec 0,vec 1] /\
  pathfinish g = pathstart g /\
  open u /\
  inside (path_image g) UNION path_image g SUBSET u /\
  f differentiable_on u /\
  (forall h. (\z. frechet_derivative f (at z) h) continuous_on u) [hyp];
  thus (\z. winding_number (g,z) * wirtinger_dbar f z) integrable_on
  inside (path_image g)
  proof
    (\z. winding_number (g,z) * wirtinger_dbar f z) integrable_on (:real^2)
    ==> (\z. winding_number (g,z) * wirtinger_dbar f z) integrable_on
        inside (path_image g) [sufficient13]
    proof
      assume (\z. winding_number (g,z) * wirtinger_dbar f z) integrable_on (:real^2) [hyp6];
      (\z.
           if z IN inside (path_image g)
           then winding_number (g,z) * wirtinger_dbar f z
           else vec 0) integrable_on
      (:real^2) [first]
      proof
        (negligible (path_image g) /\
         (forall x.
              x IN (:real^2) DIFF path_image g
              ==> (if x IN inside (path_image g)
                   then winding_number (g,x) * wirtinger_dbar f x
                   else vec 0) =
                  winding_number (g,x) * wirtinger_dbar f x)) /\
        (\z. winding_number (g,z) * wirtinger_dbar f z) integrable_on (:real^2) [sufficient15]
        proof
          thus negligible (path_image g) /\
          (forall x.
               x IN (:real^2) DIFF path_image g
               ==> (if x IN inside (path_image g)
                    then winding_number (g,x) * wirtinger_dbar f x
                    else vec 0) =
                   winding_number (g,x) * wirtinger_dbar f x)
          proof
            thus negligible (path_image g)
            proof
              (g absolutely_continuous_on interval [vec 0,vec 1]) [sufficient20] by ASM_REWRITE_TAC [], hyp;
            qed by MATCH_MP_TAC NEGLIGIBLE_ABSOLUTELY_CONTINUOUS_PATH_IMAGE, sufficient20;
            thus forall x.
                x IN (:real^2) DIFF path_image g
                ==> (if x IN inside (path_image g)
                     then winding_number (g,x) * wirtinger_dbar f x
                     else vec 0) =
                    winding_number (g,x) * wirtinger_dbar f x
            proof
              now [sufficient16]
                let z be real^2;
                thus z IN (:real^2) DIFF path_image g
                ==> (if z IN inside (path_image g)
                     then winding_number (g,z) * wirtinger_dbar f z
                     else vec 0) =
                    winding_number (g,z) * wirtinger_dbar f z
                proof
                  ~(z IN path_image g)
                  ==> (if z IN inside (path_image g)
                       then winding_number (g,z) * wirtinger_dbar f z
                       else vec 0) =
                      winding_number (g,z) * wirtinger_dbar f z [sufficient17]
                  proof
                    assume ~(z IN path_image g) [hyp7];
                    cases;
                    suppose z IN inside (path_image g) [case_hyp3];
                    qed by REWRITE_TAC, case_hyp3;
                    suppose ~(z IN inside (path_image g)) [case_hyp4];
                      winding_number (g,z) = Cx (&0) [first2]
                      proof
                        path g /\ pathfinish g = pathstart g /\ z IN outside (path_image g) [sufficient19] by (ASM_SIMP_TAC [ABSOLUTELY_CONTINUOUS_IMP_PATH] THEN ASM_REWRITE_TAC [OUTSIDE_INSIDE; IN_DIFF; IN_UNIV; IN_UNION]), hyp, hyp6, hyp7, case_hyp4;
                      qed by MATCH_MP_TAC WINDING_NUMBER_ZERO_IN_OUTSIDE, sufficient19;
                      Cx (&0) = Cx (&0) * wirtinger_dbar f z [second] by REWRITE_TAC [COMPLEX_MUL_LZERO];
                      Cx (&0) = winding_number (g,z) * wirtinger_dbar f z [sufficient18] by SUBGOAL_THEN `winding_number(g:real^1->complex,z) = Cx(&0)`
                        SUBST1_TAC, hyp, hyp6, hyp7, case_hyp4, first2, second;
                      vec 0 = winding_number (g,z) * wirtinger_dbar f z [reduced2] by REWRITE_TAC [COMPLEX_VEC_0], sufficient18;
                    qed by REWRITE_TAC, case_hyp4, reduced2;
                  end;
                qed by REWRITE_TAC [IN_DIFF; IN_UNIV], sufficient17;
              end;
            qed by X_GEN_TAC `z:complex`, hyp, hyp6, sufficient16;
          end;
          thus (\z. winding_number (g,z) * wirtinger_dbar f z) integrable_on (:real^2) by ASM_REWRITE_TAC [], hyp6;
        end;
        (negligible (path_image g) /\
         (forall x.
              x IN (:real^2) DIFF path_image g
              ==> (if x IN inside (path_image g)
                   then winding_number (g,x) * wirtinger_dbar f x
                   else vec 0) =
                  winding_number (g,x) * wirtinger_dbar f x)
         ==> (\z. winding_number (g,z) * wirtinger_dbar f z) integrable_on
             (:real^2)
         ==> (\z.
                  if z IN inside (path_image g)
                  then winding_number (g,z) * wirtinger_dbar f z
                  else vec 0) integrable_on
             (:real^2))
        ==> (\z.
                 if z IN inside (path_image g)
                 then winding_number (g,z) * wirtinger_dbar f z
                 else vec 0) integrable_on
            (:real^2) [sufficient14] by DISCH_THEN (fun th -> MATCH_MP_TAC (REWRITE_RULE [IMP_IMP] th)), hyp, hyp6, sufficient15;
      qed by MP_TAC
        (CONV_RULE (DEPTH_CONV BETA_CONV)
           (ISPECL
              [`\z:complex. winding_number(g:real^1->complex,z) *
                    wirtinger_dbar (f:complex->complex) z`;
              `\z:complex. if z IN inside(path_image(g:real^1->complex))
                            then winding_number(g,z) *
                                 wirtinger_dbar (f:complex->complex) z
                            else vec 0`;
              `path_image(g:real^1->complex)`;
              `(:complex)`] INTEGRABLE_SPIKE)), hyp, hyp6, sufficient14;
      (\z.
           if z IN inside (path_image g)
           then winding_number (g,z) * wirtinger_dbar f z
           else vec 0) integrable_on
      (:real^2)
      ==> (\z. winding_number (g,z) * wirtinger_dbar f z) integrable_on
          inside (path_image g) [second2] by REWRITE_TAC [INTEGRABLE_RESTRICT_UNIV];
    qed by SUBGOAL_THEN
      `(\z:complex. if z IN inside(path_image(g:real^1->complex))
                        then winding_number(g,z) *
                             wirtinger_dbar (f:complex->complex) z
                        else vec 0)
           integrable_on (:complex)`
      MP_TAC, hyp, hyp6, first, second2;
  qed by FIRST_ASSUM ((o) ((o) MP_TAC CONJUNCT1) (MATCH_MP COMPLEX_GREEN)), hyp, sufficient13;
  thus f path_integrable_on g /\
  path_integral g f =
  Cx (&2) *
  ii *
  integral (inside (path_image g))
  (\z. winding_number (g,z) * wirtinger_dbar f z)
  proof
    now [sufficient]
      assume (\z. winding_number (g,z) * wirtinger_dbar f z) integrable_on (:real^2) [hyp2];
      assume f path_integrable_on g [hyp3];
      assume path_integral g f =
      Cx (&2) *
      ii *
      integral (:real^2) (\z. winding_number (g,z) * wirtinger_dbar f z) [hyp4];
      thus f path_integrable_on g /\
      path_integral g f =
      Cx (&2) *
      ii *
      integral (inside (path_image g))
      (\z. winding_number (g,z) * wirtinger_dbar f z)
      proof
        thus f path_integrable_on g by ASM_REWRITE_TAC [], hyp3;
        thus path_integral g f =
        Cx (&2) *
        ii *
        integral (inside (path_image g))
        (\z. winding_number (g,z) * wirtinger_dbar f z)
        proof
          exists s.
              negligible s /\
              (forall x.
                   x IN (:real^2) DIFF s
                   ==> (\x.
                            if x IN inside (path_image g)
                            then (\z. winding_number (g,z) * wirtinger_dbar f z)
                                 x
                            else vec 0)
                       x =
                       (\z. winding_number (g,z) * wirtinger_dbar f z) x) [sufficient5]
          proof
            take path_image g;
            now [sufficient7]
              let z be real^2;
              thus ~(z IN path_image g)
              ==> (if z IN inside (path_image g)
                   then winding_number (g,z) * wirtinger_dbar f z
                   else vec 0) =
                  winding_number (g,z) * wirtinger_dbar f z
              proof
                assume ~(z IN path_image g) [hyp5];
                cases;
                suppose z IN inside (path_image g) [case_hyp];
                qed by REWRITE_TAC, case_hyp;
                suppose ~(z IN inside (path_image g)) [case_hyp2];
                  path g /\ pathfinish g = pathstart g /\ z IN outside (path_image g) [sufficient12] by (ASM_SIMP_TAC [ABSOLUTELY_CONTINUOUS_IMP_PATH] THEN ASM_REWRITE_TAC [OUTSIDE_INSIDE; IN_DIFF; IN_UNIV; IN_UNION]), hyp, hyp2, hyp3, hyp4, hyp5, case_hyp2;
                  winding_number (g,z) = Cx (&0) [sufficient11] by MATCH_MP_TAC WINDING_NUMBER_ZERO_IN_OUTSIDE, sufficient12;
                  winding_number (g,z) = Cx (&0) \/ wirtinger_dbar f z = Cx (&0) [sufficient10] by DISJ1_TAC, hyp, hyp2, hyp3, hyp4, hyp5, case_hyp2, sufficient11;
                  winding_number (g,z) * wirtinger_dbar f z = Cx (&0) [sufficient9] by REWRITE_TAC [COMPLEX_ENTIRE], sufficient10;
                  Cx (&0) = winding_number (g,z) * wirtinger_dbar f z [sufficient8] by CONV_TAC SYM_CONV, hyp, hyp2, hyp3, hyp4, hyp5, case_hyp2, sufficient9;
                  vec 0 = winding_number (g,z) * wirtinger_dbar f z [reduced] by REWRITE_TAC [COMPLEX_VEC_0], sufficient8;
                qed by REWRITE_TAC, case_hyp2, reduced;
              end;
            end;
            forall x.
                ~(x IN path_image g)
                ==> (if x IN inside (path_image g)
                     then winding_number (g,x) * wirtinger_dbar f x
                     else vec 0) =
                    winding_number (g,x) * wirtinger_dbar f x [sufficient6] by X_GEN_TAC `z:complex`, hyp, hyp2, hyp3, hyp4, sufficient7;
          qed by ASM_SIMP_TAC [NEGLIGIBLE_ABSOLUTELY_CONTINUOUS_PATH_IMAGE; IN_DIFF; IN_UNIV], hyp, hyp2, hyp3, hyp4, sufficient6;
          integral (:real^2) (\z. winding_number (g,z) * wirtinger_dbar f z) =
          integral (:real^2)
          (\x.
               if x IN inside (path_image g)
               then (\z. winding_number (g,z) * wirtinger_dbar f z) x
               else vec 0) [sufficient4] by MATCH_MP_TAC INTEGRAL_SPIKE, sufficient5;
          integral (:real^2) (\z. winding_number (g,z) * wirtinger_dbar f z) =
          integral (inside (path_image g))
          (\z. winding_number (g,z) * wirtinger_dbar f z) [sufficient3] by GEN_REWRITE_TAC RAND_CONV [GSYM INTEGRAL_RESTRICT_UNIV], hyp, hyp2, hyp3, hyp4, sufficient4;
          Cx (&2) *
          ii *
          integral (:real^2) (\z. winding_number (g,z) * wirtinger_dbar f z) =
          Cx (&2) *
          ii *
          integral (inside (path_image g))
          (\z. winding_number (g,z) * wirtinger_dbar f z) [sufficient2] by REPLICATE_TAC 2 AP_TERM_TAC, hyp, hyp2, hyp3, hyp4, sufficient3;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, sufficient2;
      end;
    end;
  qed by FIRST_ASSUM ((o) STRIP_ASSUME_TAC (MATCH_MP COMPLEX_GREEN)), hyp, sufficient;
end;
|miz}));;

(* Path integral of cnj for absolutely continuous closed curves.              *)
(* General form: path_integral = Cx(&2)*ii * integral_inside(wn).            *)
let HAS_PATH_INTEGRAL_CNJ = Miz3_inline.prove
 (`!g:real^1->complex.
        g absolutely_continuous_on interval[vec 0,vec 1] /\
        pathfinish g = pathstart g
        ==> cnj path_integrable_on g /\
            path_integral g cnj =
            Cx(&2) * ii *
            integral (inside(path_image g))
                     (\z. winding_number(g,z))`,
  ("@binding:100/green.ml:4577:4:HAS_PATH_INTEGRAL_CNJ:0", {miz|!g. (g absolutely_continuous_on interval [vec 0,vec 1] /\
pathfinish g = pathstart g
==> cnj path_integrable_on g /\
    path_integral g cnj =
    Cx (&2) *
    ii *
    integral (inside (path_image g)) (\z. winding_number (g,z)))
proof
  let g be real^1->real^2;
  assume g absolutely_continuous_on interval [vec 0,vec 1] /\
  pathfinish g = pathstart g [hyp];
  g absolutely_continuous_on interval [vec 0,vec 1] /\
  pathfinish g = pathstart g /\
  open (:real^2) /\
  inside (path_image g) UNION path_image g SUBSET (:real^2) /\
  cnj differentiable_on (:real^2) /\
  (forall h.
       (\z. frechet_derivative cnj (at z) h) continuous_on (:real^2)) [first]
  proof
    cnj differentiable_on (:real^2) /\
    (forall h.
         (\z. frechet_derivative cnj (at z) h) continuous_on (:real^2)) [sufficient2]
    proof
      thus cnj differentiable_on (:real^2)
      proof
        forall x. x IN (:real^2) ==> cnj differentiable at x [sufficient3]
        proof
          let x be real^2;
          assume x IN (:real^2) [hyp2];
          exists f'. (cnj has_derivative f') (at x) [sufficient4]
          proof
            take cnj;
          qed by REWRITE_TAC [HAS_DERIVATIVE_CNJ];
        qed by MATCH_MP_TAC HAS_DERIVATIVE_IMP_DIFFERENTIABLE, sufficient4;
      qed by MATCH_MP_TAC DIFFERENTIABLE_AT_IMP_DIFFERENTIABLE_ON, sufficient3;
      thus forall h. (\z. frechet_derivative cnj (at z) h) continuous_on (:real^2)
      proof
        let h be real^2;
      qed by REWRITE_TAC [MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT (SPEC_ALL HAS_DERIVATIVE_CNJ); CONTINUOUS_ON_CONST];
    end;
  qed by ASM_REWRITE_TAC [OPEN_UNIV; SUBSET_UNIV], hyp, sufficient2;
  (\z. winding_number (g,z) * wirtinger_dbar cnj z) integrable_on
  inside (path_image g) /\
  cnj path_integrable_on g /\
  path_integral g cnj =
  Cx (&2) *
  ii *
  integral (inside (path_image g))
  (\z. winding_number (g,z) * wirtinger_dbar cnj z)
  ==> cnj path_integrable_on g /\
      path_integral g cnj =
      Cx (&2) *
      ii *
      integral (inside (path_image g)) (\z. winding_number (g,z)) [second]
  proof
    assume (\z. winding_number (g,z) * wirtinger_dbar cnj z) integrable_on
    inside (path_image g) /\
    cnj path_integrable_on g /\
    path_integral g cnj =
    Cx (&2) *
    ii *
    integral (inside (path_image g))
    (\z. winding_number (g,z) * wirtinger_dbar cnj z) [hyp3];
    thus cnj path_integrable_on g by ASM_REWRITE_TAC [], hyp3;
    thus path_integral g cnj =
    Cx (&2) *
    ii *
    integral (inside (path_image g)) (\z. winding_number (g,z))
    proof
      forall x.
          x IN inside (path_image g)
          ==> (\z. winding_number (g,z) * wirtinger_dbar cnj z) x =
              (\z. winding_number (g,z)) x [sufficient7] by REWRITE_TAC [WIRTINGER_DBAR_CNJ; COMPLEX_MUL_RID];
      integral (inside (path_image g))
      (\z. winding_number (g,z) * wirtinger_dbar cnj z) =
      integral (inside (path_image g)) (\z. winding_number (g,z)) [sufficient6] by MATCH_MP_TAC INTEGRAL_EQ, sufficient7;
      Cx (&2) *
      ii *
      integral (inside (path_image g))
      (\z. winding_number (g,z) * wirtinger_dbar cnj z) =
      Cx (&2) *
      ii *
      integral (inside (path_image g)) (\z. winding_number (g,z)) [sufficient5] by REPLICATE_TAC 2 AP_TERM_TAC, hyp, hyp3, sufficient6;
    qed by ASM_REWRITE_TAC [], hyp, hyp3, sufficient5;
  end;
  (g absolutely_continuous_on interval [vec 0,vec 1] /\
   pathfinish g = pathstart g /\
   open (:real^2) /\
   inside (path_image g) UNION path_image g SUBSET (:real^2) /\
   cnj differentiable_on (:real^2) /\
   (forall h.
        (\z. frechet_derivative cnj (at z) h) continuous_on (:real^2))
   ==> (\z. winding_number (g,z) * wirtinger_dbar cnj z) integrable_on
       inside (path_image g) /\
       cnj path_integrable_on g /\
       path_integral g cnj =
       Cx (&2) *
       ii *
       integral (inside (path_image g))
       (\z. winding_number (g,z) * wirtinger_dbar cnj z))
  ==> cnj path_integrable_on g /\
      path_integral g cnj =
      Cx (&2) *
      ii *
      integral (inside (path_image g)) (\z. winding_number (g,z)) [sufficient] by ANTS_TAC, hyp, first, second;
qed by MP_TAC
  (ISPECL
     [`cnj`;
     `g:real^1->complex`;
     `(:complex)`] COMPLEX_GREEN_INSIDE), hyp, sufficient;
|miz}));;

(* Gauss-Green for cnj: integral of wirtinger_dbar cnj = 1 gives area.       *)
let COMPLEX_GREEN_CNJ = Miz3_inline.prove
 (`!g. g absolutely_continuous_on interval[vec 0,vec 1] /\
       pathfinish g = pathstart g /\
       (!z. z IN inside(path_image g) ==> winding_number(g,z) = Cx(&1))
       ==> (cnj has_path_integral
            Cx(&2) * ii * Cx(measure(inside(path_image g)))) g`,
  ("@binding:100/green.ml:4606:4:COMPLEX_GREEN_CNJ:0", {miz|!g. (g absolutely_continuous_on interval [vec 0,vec 1] /\
pathfinish g = pathstart g /\
(forall z.
     z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1))
==> (cnj has_path_integral
     Cx (&2) * ii * Cx (measure (inside (path_image g))))
    g)
proof
  let g be real^1->real^2;
  assume g absolutely_continuous_on interval [vec 0,vec 1] /\
  pathfinish g = pathstart g /\
  (forall z.
       z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1)) [hyp];
  cnj path_integrable_on g /\
  path_integral g cnj =
  Cx (&2) *
  ii *
  integral (inside (path_image g)) (\z. winding_number (g,z))
  ==> cnj path_integrable_on g /\
      path_integral g cnj =
      Cx (&2) * ii * Cx (measure (inside (path_image g))) [sufficient3]
  proof
    assume cnj path_integrable_on g /\
    path_integral g cnj =
    Cx (&2) *
    ii *
    integral (inside (path_image g)) (\z. winding_number (g,z)) [hyp2];
    thus cnj path_integrable_on g by ASM_REWRITE_TAC [], hyp2;
    thus path_integral g cnj =
    Cx (&2) * ii * Cx (measure (inside (path_image g)))
    proof
      measurable (inside (path_image g)) [fact]
      proof
        path g [sufficient9] by ASM_MESON_TAC [ABSOLUTELY_CONTINUOUS_IMP_PATH], hyp, hyp2;
        compact (path_image g) [sufficient8] by MATCH_MP_TAC COMPACT_PATH_IMAGE, sufficient9;
      qed by MATCH_MP_TAC MEASURABLE_INSIDE, sufficient8;
      forall x.
          x IN inside (path_image g)
          ==> (\z. winding_number (g,z)) x = (\z. Cx (&1)) x [first] by ASM_SIMP_TAC [], hyp, hyp2, fact;
      integral (inside (path_image g)) (\z. winding_number (g,z)) =
      integral (inside (path_image g)) (\z. Cx (&1))
      ==> integral (inside (path_image g)) (\z. winding_number (g,z)) =
          Cx (measure (inside (path_image g))) [second]
      proof
        integral (inside (path_image g)) (\z. Cx (&1)) =
        Cx (measure (inside (path_image g))) [sufficient7] by (ASM_SIMP_TAC [INTEGRAL_CONST_GEN] THEN REWRITE_TAC [COMPLEX_CMUL; COMPLEX_MUL_RID]), hyp, hyp2, fact;
      qed by DISCH_THEN SUBST1_TAC, hyp, hyp2, fact, sufficient7;
      ((forall x.
            x IN inside (path_image g)
            ==> (\z. winding_number (g,z)) x = (\z. Cx (&1)) x)
       ==> integral (inside (path_image g)) (\z. winding_number (g,z)) =
           integral (inside (path_image g)) (\z. Cx (&1)))
      ==> integral (inside (path_image g)) (\z. winding_number (g,z)) =
          Cx (measure (inside (path_image g))) [sufficient6] by ANTS_TAC, hyp, hyp2, fact, first, second;
      integral (inside (path_image g)) (\z. winding_number (g,z)) =
      Cx (measure (inside (path_image g))) [sufficient5] by MP_TAC
        (ISPECL
           [`\z:complex. winding_number(g:real^1->complex,z)`;
           `\z:complex. Cx(&1)`;
           `inside(path_image(g:real^1->complex))`] INTEGRAL_EQ), hyp, hyp2, fact, sufficient6;
      Cx (&2) *
      ii *
      integral (inside (path_image g)) (\z. winding_number (g,z)) =
      Cx (&2) * ii * Cx (measure (inside (path_image g))) [sufficient4] by REPLICATE_TAC 2 AP_TERM_TAC, hyp, hyp2, sufficient5;
    qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient4;
  end;
  (g absolutely_continuous_on interval [vec 0,vec 1] /\
   pathfinish g = pathstart g
   ==> cnj path_integrable_on g /\
       path_integral g cnj =
       Cx (&2) *
       ii *
       integral (inside (path_image g)) (\z. winding_number (g,z)))
  ==> cnj path_integrable_on g /\
      path_integral g cnj =
      Cx (&2) * ii * Cx (measure (inside (path_image g))) [sufficient2] by ASM_REWRITE_TAC [], hyp, sufficient3;
  cnj path_integrable_on g /\
  path_integral g cnj =
  Cx (&2) * ii * Cx (measure (inside (path_image g))) [sufficient] by MP_TAC (SPEC `g:real^1->complex` HAS_PATH_INTEGRAL_CNJ), hyp, sufficient2;
qed by REWRITE_TAC [HAS_PATH_INTEGRAL_INTEGRABLE_INTEGRAL], sufficient;
|miz}));;

(* Cauchy's theorem for identity (no wn hypothesis, closed path only).       *)
let HAS_PATH_INTEGRAL_I_CLOSED = Miz3_inline.prove
 (`!g:real^1->complex.
        g absolutely_continuous_on interval[vec 0,vec 1] /\
        pathfinish g = pathstart g
        ==> (I has_path_integral Cx(&0)) g`,
  ("@binding:100/green.ml:4632:4:HAS_PATH_INTEGRAL_I_CLOSED:0", {miz|forall g.
    g absolutely_continuous_on interval [vec 0,vec 1] /\
    pathfinish g = pathstart g
    ==> (I has_path_integral Cx (&0)) g
proof
  let g be real^1->real^2;
  assume g absolutely_continuous_on interval [vec 0,vec 1] /\
  pathfinish g = pathstart g [hyp];
  g absolutely_continuous_on interval [vec 0,vec 1] /\
  pathfinish g = pathstart g /\
  open (:real^2) /\
  inside (path_image g) UNION path_image g SUBSET (:real^2) /\
  I differentiable_on (:real^2) /\
  (forall h. (\z. frechet_derivative I (at z) h) continuous_on (:real^2)) [first]
  proof
    I differentiable_on (:real^2) /\
    (forall h. (\z. frechet_derivative I (at z) h) continuous_on (:real^2)) [sufficient2]
    proof
      thus I differentiable_on (:real^2) by REWRITE_TAC [I_DEF; DIFFERENTIABLE_ON_ID];
      thus forall h. (\z. frechet_derivative I (at z) h) continuous_on (:real^2)
      proof
        let h be real^2;
        forall z.
            (frechet_derivative :(real^2->real^2)->(real^2)net->real^2->real^2)
            (\x. x)
            (at z) =
            (\h. h) [first2]
        proof
          let z be real^2;
          ((\x. x) has_derivative (\h. h)) (at z) [sufficient5] by REWRITE_TAC [HAS_DERIVATIVE_ID];
          (\h. h) = frechet_derivative (\x. x) (at z) [sufficient4] by MATCH_MP_TAC FRECHET_DERIVATIVE_AT, sufficient5;
        qed by CONV_TAC SYM_CONV, hyp, sufficient4;
        (\z. h) continuous_on (:real^2) [second] by REWRITE_TAC [CONTINUOUS_ON_CONST];
        (\z. frechet_derivative (\x. x) (at z) h) continuous_on (:real^2) [sufficient3] by SUBGOAL_THEN
          `!z:complex. frechet_derivative (\x:complex. x) (at z) = (\h. h)`
          (fun th -> REWRITE_TAC [th]), hyp, first2, second;
      qed by REWRITE_TAC [I_DEF], sufficient3;
    end;
  qed by ASM_REWRITE_TAC [OPEN_UNIV; SUBSET_UNIV], hyp, sufficient2;
  (\z. winding_number (g,z) * wirtinger_dbar I z) integrable_on
  inside (path_image g) /\
  I path_integrable_on g /\
  path_integral g I =
  Cx (&2) *
  ii *
  integral (inside (path_image g))
  (\z. winding_number (g,z) * wirtinger_dbar I z)
  ==> (I has_path_integral Cx (&0)) g [second2]
  proof
    (\(z :real^2). Cx (&0)) = (\(z :real^2). vec 0) [first3] by REWRITE_TAC [FUN_EQ_THM; COMPLEX_VEC_0];
    Cx (&2) * ii * integral (inside (path_image g)) (\z. vec 0) = Cx (&0) [second3] by REWRITE_TAC [INTEGRAL_0; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
    Cx (&2) * ii * integral (inside (path_image g)) (\z. Cx (&0)) = Cx (&0) [sufficient12] by SUBGOAL_THEN `(\z:complex. Cx(&0)) = (\z. vec 0)` SUBST1_TAC, hyp, first3, second3;
    Cx (&2) *
    ii *
    integral (inside (path_image g)) (\z. winding_number (g,z) * Cx (&0)) =
    Cx (&0) [sufficient11] by REWRITE_TAC [COMPLEX_MUL_RZERO], sufficient12;
    Cx (&2) *
    ii *
    integral (inside (path_image g))
    (\z. winding_number (g,z) * wirtinger_dbar I z) =
    Cx (&0) [sufficient10] by REWRITE_TAC [WIRTINGER_DBAR_I], sufficient11;
    (I has_path_integral
     Cx (&2) *
     ii *
     integral (inside (path_image g))
     (\z. winding_number (g,z) * wirtinger_dbar I z)) =
    (I has_path_integral Cx (&0)) [sufficient9] by AP_TERM_TAC, sufficient10;
    (I has_path_integral
     Cx (&2) *
     ii *
     integral (inside (path_image g))
     (\z. winding_number (g,z) * wirtinger_dbar I z))
    g <=>
    (I has_path_integral Cx (&0)) g [sufficient8] by AP_THM_TAC, hyp, sufficient9;
    (I has_path_integral
     Cx (&2) *
     ii *
     integral (inside (path_image g))
     (\z. winding_number (g,z) * wirtinger_dbar I z))
    g
    ==> (I has_path_integral Cx (&0)) g [sufficient7] by MATCH_MP_TAC EQ_IMP, sufficient8;
    I path_integrable_on g /\
    path_integral g I =
    Cx (&2) *
    ii *
    integral (inside (path_image g))
    (\z. winding_number (g,z) * wirtinger_dbar I z)
    ==> (I has_path_integral Cx (&0)) g [sufficient6] by REWRITE_TAC [GSYM HAS_PATH_INTEGRAL_INTEGRABLE_INTEGRAL], sufficient7;
  qed by DISCH_THEN ((o) MP_TAC CONJUNCT2), hyp, sufficient6;
  (g absolutely_continuous_on interval [vec 0,vec 1] /\
   pathfinish g = pathstart g /\
   open (:real^2) /\
   inside (path_image g) UNION path_image g SUBSET (:real^2) /\
   I differentiable_on (:real^2) /\
   (forall h.
        (\z. frechet_derivative I (at z) h) continuous_on (:real^2))
   ==> (\z. winding_number (g,z) * wirtinger_dbar I z) integrable_on
       inside (path_image g) /\
       I path_integrable_on g /\
       path_integral g I =
       Cx (&2) *
       ii *
       integral (inside (path_image g))
       (\z. winding_number (g,z) * wirtinger_dbar I z))
  ==> (I has_path_integral Cx (&0)) g [sufficient] by ANTS_TAC, hyp, first, second2;
qed by MP_TAC
  (ISPECL
     [`I:complex->complex`;
     `g:real^1->complex`;
     `(:complex)`] COMPLEX_GREEN_INSIDE), hyp, sufficient;
|miz}));;

(* Cauchy's theorem for the identity: wirtinger_dbar I = 0.                  *)
(* Trivial corollary of HAS_PATH_INTEGRAL_I_CLOSED (extra wn hyp unused).   *)
let COMPLEX_GREEN_I = Miz3_inline.prove
 (`!g. g absolutely_continuous_on interval[vec 0,vec 1] /\
       pathfinish g = pathstart g /\
       (!z. z IN inside(path_image g) ==> winding_number(g,z) = Cx(&1))
       ==> (I has_path_integral Cx(&0)) g`,
  ("@binding:100/green.ml:4663:4:COMPLEX_GREEN_I:0", {miz|!g. (g absolutely_continuous_on interval [vec 0,vec 1] /\
pathfinish g = pathstart g /\
(forall z.
     z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1))
==> (I has_path_integral Cx (&0)) g) by MESON_TAC [HAS_PATH_INTEGRAL_I_CLOSED];
|miz}));;

(* Complex area formula: measure of inside from path integral of cnj.        *)
let COMPLEX_GREEN_AREA = Miz3_inline.prove
 (`!g. g absolutely_continuous_on interval[vec 0,vec 1] /\
       pathfinish g = pathstart g /\
       (!z. z IN inside(path_image g) ==> winding_number(g,z) = Cx(&1))
       ==> cnj path_integrable_on g /\
           Cx(measure(inside(path_image g))) =
           --ii / Cx(&2) * path_integral g cnj`,
  ("@binding:100/green.ml:4671:4:COMPLEX_GREEN_AREA:0", {miz|!g. (g absolutely_continuous_on interval [vec 0,vec 1] /\
pathfinish g = pathstart g /\
(forall z.
     z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1))
==> cnj path_integrable_on g /\
    Cx (measure (inside (path_image g))) =
    --ii / Cx (&2) * path_integral g cnj)
proof
  let g be real^1->real^2;
  cnj path_integrable_on g /\
  path_integral g cnj =
  Cx (&2) * ii * Cx (measure (inside (path_image g)))
  ==> cnj path_integrable_on g /\
      Cx (measure (inside (path_image g))) =
      --ii / Cx (&2) * path_integral g cnj [sufficient2]
  proof
    assume cnj path_integrable_on g /\
    path_integral g cnj =
    Cx (&2) * ii * Cx (measure (inside (path_image g))) [hyp];
    path_integral g cnj =
    Cx (&2) * ii * Cx (measure (inside (path_image g)))
    ==> Cx (measure (inside (path_image g))) =
        --ii / Cx (&2) *
        Cx (&2) *
        ii *
        Cx (measure (inside (path_image g))) [sufficient4] by CONV_TAC COMPLEX_FIELD, hyp;
    Cx (measure (inside (path_image g))) =
    --ii / Cx (&2) * Cx (&2) * ii * Cx (measure (inside (path_image g))) [sufficient3] by MATCH_MP_TAC, sufficient4, hyp;
  qed by ASM_REWRITE_TAC [], hyp, sufficient3;
  (cnj has_path_integral
   Cx (&2) * ii * Cx (measure (inside (path_image g))))
  g
  ==> cnj path_integrable_on g /\
      Cx (measure (inside (path_image g))) =
      --ii / Cx (&2) * path_integral g cnj [sufficient] by REWRITE_TAC [HAS_PATH_INTEGRAL_INTEGRABLE_INTEGRAL], sufficient2;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP COMPLEX_GREEN_CNJ)), sufficient;
|miz}));;

(* Orientation-free complex area formula for simple closed curves.           *)
(* Uses COMPLEX_GREEN_INSIDE and case split on wn=+1/-1.                     *)
let COMPLEX_GREEN_AREA_ABS = Miz3_inline.prove
 (`!g:real^1->complex.
        g absolutely_continuous_on interval[vec 0,vec 1] /\
        simple_path g /\ pathfinish g = pathstart g
        ==> cnj path_integrable_on g /\
            measure(inside(path_image g)) =
            norm(path_integral g cnj) / &2`,
  ("@binding:100/green.ml:4687:4:COMPLEX_GREEN_AREA_ABS:0", {miz|!g. (g absolutely_continuous_on interval [vec 0,vec 1] /\
simple_path g /\
pathfinish g = pathstart g
==> cnj path_integrable_on g /\
    measure (inside (path_image g)) = norm (path_integral g cnj) / &2)
proof
  let g be real^1->real^2;
  assume g absolutely_continuous_on interval [vec 0,vec 1] /\
  simple_path g /\
  pathfinish g = pathstart g [hyp];
  cnj path_integrable_on g /\
  path_integral g cnj =
  Cx (&2) *
  ii *
  integral (inside (path_image g)) (\z. winding_number (g,z))
  ==> cnj path_integrable_on g /\
      measure (inside (path_image g)) = norm (path_integral g cnj) / &2 [sufficient2]
  proof
    assume cnj path_integrable_on g /\
    path_integral g cnj =
    Cx (&2) *
    ii *
    integral (inside (path_image g)) (\z. winding_number (g,z)) [hyp2];
    thus cnj path_integrable_on g by ASM_REWRITE_TAC [], hyp2;
    thus measure (inside (path_image g)) = norm (path_integral g cnj) / &2
    proof
      measurable (inside (path_image g)) [fact]
      proof
        path g [sufficient16] by ASM_MESON_TAC [ABSOLUTELY_CONTINUOUS_IMP_PATH], hyp, hyp2;
        compact (path_image g) [sufficient15] by MATCH_MP_TAC COMPACT_PATH_IMAGE, sufficient16;
      qed by MATCH_MP_TAC MEASURABLE_INSIDE, sufficient15;
      (forall z.
           z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1)) \/
      (forall z.
           z IN inside (path_image g) ==> winding_number (g,z) = --Cx (&1))
      ==> measure (inside (path_image g)) =
          norm
          (Cx (&2) *
           ii *
           integral (inside (path_image g)) (\z. winding_number (g,z))) /
          &2 [second]
      proof
        now [first]
          assume forall z. z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1) [hyp3];
          thus measure (inside (path_image g)) =
          norm
          (Cx (&2) *
           ii *
           integral (inside (path_image g)) (\z. winding_number (g,z))) /
          &2
          proof
            integral (inside (path_image g)) (\z. winding_number (g,z)) =
            Cx (measure (inside (path_image g))) [first2]
            proof
              forall x.
                  x IN inside (path_image g)
                  ==> (\z. winding_number (g,z)) x = (\z. Cx (&1)) x [first3] by ASM_SIMP_TAC [], hyp, hyp2, fact, hyp3;
              integral (inside (path_image g)) (\z. winding_number (g,z)) =
              integral (inside (path_image g)) (\z. Cx (&1))
              ==> integral (inside (path_image g)) (\z. winding_number (g,z)) =
                  Cx (measure (inside (path_image g))) [second2]
              proof
                integral (inside (path_image g)) (\z. Cx (&1)) =
                Cx (measure (inside (path_image g))) [sufficient6] by (ASM_SIMP_TAC [INTEGRAL_CONST_GEN] THEN REWRITE_TAC [COMPLEX_CMUL; COMPLEX_MUL_RID]), hyp, hyp2, fact, hyp3;
              qed by DISCH_THEN SUBST1_TAC, hyp, hyp2, fact, hyp3, sufficient6;
              ((forall x.
                    x IN inside (path_image g)
                    ==> (\z. winding_number (g,z)) x = (\z. Cx (&1)) x)
               ==> integral (inside (path_image g)) (\z. winding_number (g,z)) =
                   integral (inside (path_image g)) (\z. Cx (&1)))
              ==> integral (inside (path_image g)) (\z. winding_number (g,z)) =
                  Cx (measure (inside (path_image g))) [sufficient5] by ANTS_TAC, hyp, hyp2, fact, hyp3, first3, second2;
            qed by MP_TAC
              (ISPECL
                 [`\z:complex. winding_number(g:real^1->complex,z)`;
                 `\z:complex. Cx(&1)`;
                 `inside(path_image(g:real^1->complex))`] INTEGRAL_EQ), hyp, hyp2, fact, hyp3, sufficient5;
            measure (inside (path_image g)) =
            norm (Cx (&2) * ii * Cx (measure (inside (path_image g)))) / &2 [second3]
            proof
              &0 <= measure (inside (path_image g)) [sufficient8] by MATCH_MP_TAC MEASURE_POS_LE, fact;
              measure (inside (path_image g)) =
              (&2 * abs (measure (inside (path_image g)))) / &2 [sufficient7] by MATCH_MP_TAC (REAL_ARITH `&0 <= x ==> x = (&2 * abs x) / &2`), sufficient8;
            qed by REWRITE_TAC
              [COMPLEX_MUL_RNEG;
              NORM_NEG;
              COMPLEX_NORM_MUL;
              COMPLEX_NORM_CX;
              COMPLEX_NORM_II;
              REAL_ABS_NUM;
              REAL_MUL_LID], sufficient7;
          qed by SUBGOAL_THEN
            `integral (inside(path_image g))
                   (\z. winding_number(g:real^1->complex,z)) =
                 Cx(measure(inside(path_image g)))`
            SUBST1_TAC, hyp, hyp2, fact, hyp3, first2, second3;
        end;
        now [second4]
          assume forall z.
              z IN inside (path_image g) ==> winding_number (g,z) = --Cx (&1) [hyp4];
          thus measure (inside (path_image g)) =
          norm
          (Cx (&2) *
           ii *
           integral (inside (path_image g)) (\z. winding_number (g,z))) /
          &2
          proof
            integral (inside (path_image g)) (\z. winding_number (g,z)) =
            --Cx (measure (inside (path_image g))) [first4]
            proof
              forall x.
                  x IN inside (path_image g)
                  ==> (\z. winding_number (g,z)) x = (\z. --Cx (&1)) x [first5] by ASM_SIMP_TAC [], hyp, hyp2, fact, hyp4;
              integral (inside (path_image g)) (\z. winding_number (g,z)) =
              integral (inside (path_image g)) (\z. --Cx (&1))
              ==> integral (inside (path_image g)) (\z. winding_number (g,z)) =
                  --Cx (measure (inside (path_image g))) [second5]
              proof
                Cx (measure (inside (path_image g))) * --Cx (&1) =
                --Cx (measure (inside (path_image g))) [sufficient12] by (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN REWRITE_TAC [COMPLEX_MUL_LNEG; COMPLEX_MUL_LID]), hyp, hyp2, fact, hyp4;
                measure (inside (path_image g)) % --Cx (&1) =
                --Cx (measure (inside (path_image g))) [sufficient11] by REWRITE_TAC [COMPLEX_CMUL], sufficient12;
                integral (inside (path_image g)) (\z. --Cx (&1)) =
                --Cx (measure (inside (path_image g))) [sufficient10] by ASM_SIMP_TAC [INTEGRAL_CONST_GEN], hyp, hyp2, fact, hyp4, sufficient11;
              qed by DISCH_THEN SUBST1_TAC, hyp, hyp2, fact, hyp4, sufficient10;
              ((forall x.
                    x IN inside (path_image g)
                    ==> (\z. winding_number (g,z)) x = (\z. --Cx (&1)) x)
               ==> integral (inside (path_image g)) (\z. winding_number (g,z)) =
                   integral (inside (path_image g)) (\z. --Cx (&1)))
              ==> integral (inside (path_image g)) (\z. winding_number (g,z)) =
                  --Cx (measure (inside (path_image g))) [sufficient9] by ANTS_TAC, hyp, hyp2, fact, hyp4, first5, second5;
            qed by MP_TAC
              (ISPECL
                 [`\z:complex. winding_number(g:real^1->complex,z)`;
                 `\z:complex. --Cx(&1)`;
                 `inside(path_image(g:real^1->complex))`] INTEGRAL_EQ), hyp, hyp2, fact, hyp4, sufficient9;
            measure (inside (path_image g)) =
            norm (Cx (&2) * ii * --Cx (measure (inside (path_image g)))) / &2 [second6]
            proof
              &0 <= measure (inside (path_image g)) [sufficient14] by MATCH_MP_TAC MEASURE_POS_LE, fact;
              measure (inside (path_image g)) =
              (&2 * abs (measure (inside (path_image g)))) / &2 [sufficient13] by MATCH_MP_TAC (REAL_ARITH `&0 <= x ==> x = (&2 * abs x) / &2`), sufficient14;
            qed by REWRITE_TAC
              [COMPLEX_MUL_RNEG;
              NORM_NEG;
              COMPLEX_NORM_MUL;
              COMPLEX_NORM_CX;
              COMPLEX_NORM_II;
              REAL_ABS_NUM;
              REAL_MUL_LID], sufficient13;
          qed by SUBGOAL_THEN
            `integral (inside(path_image g))
                   (\z. winding_number(g:real^1->complex,z)) =
                 --Cx(measure(inside(path_image g)))`
            SUBST1_TAC, hyp, hyp2, fact, hyp4, first4, second6;
        end;
      qed by DISCH_THEN DISJ_CASES_TAC, hyp, hyp2, fact, first, second4;
      (simple_path g
       ==> (forall z.
                z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1)) \/
           (forall z.
                z IN inside (path_image g)
                ==> winding_number (g,z) = --Cx (&1)))
      ==> measure (inside (path_image g)) =
          norm
          (Cx (&2) *
           ii *
           integral (inside (path_image g)) (\z. winding_number (g,z))) /
          &2 [sufficient4] by ANTS_TAC, hyp, hyp2, fact, second;
      measure (inside (path_image g)) =
      norm
      (Cx (&2) *
       ii *
       integral (inside (path_image g)) (\z. winding_number (g,z))) /
      &2 [sufficient3] by MP_TAC
        (ISPEC `g:real^1->complex`
           SIMPLE_CLOSED_PATH_WINDING_NUMBER_INSIDE), hyp, hyp2, fact, sufficient4;
    qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient3;
  end;
  (g absolutely_continuous_on interval [vec 0,vec 1] /\
   pathfinish g = pathstart g
   ==> cnj path_integrable_on g /\
       path_integral g cnj =
       Cx (&2) *
       ii *
       integral (inside (path_image g)) (\z. winding_number (g,z)))
  ==> cnj path_integrable_on g /\
      measure (inside (path_image g)) = norm (path_integral g cnj) / &2 [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC (SPEC `g:real^1->complex` HAS_PATH_INTEGRAL_CNJ), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Real Green's theorem (curl form) and real area formulas.                  *)
(* ------------------------------------------------------------------------- *)

(* Green's theorem in classical curl form:                                   *)
(*   integral(f2 dx + f1 dy) = integral(df1/dx - df2/dy) dA                  *)
(* Expands wirtinger_dbar integral into explicit partial derivatives.        *)
(* Statement uses real^2, basis 1, basis 2 to avoid complex paraphernalia.   *)
(* Helper lemmas (green_theorem_real, wirtinger_dbar_2i_im, linearity)       *)
(* are localized inside the proof.                                           *)
let GREEN_THEOREM_CURL = Miz3_inline.prove
 (`!f:real^2->real^2 g u.
        g absolutely_continuous_on interval[vec 0,vec 1] /\
        pathfinish g = pathstart g /\
        (!z. z IN inside(path_image g) ==> winding_number(g,z) = Cx(&1)) /\
        open u /\
        inside(path_image g) UNION path_image g SUBSET u /\
        f differentiable_on u /\
        (!h:real^2. (\z. frechet_derivative f (at z) h) continuous_on u)
        ==> (\z. lift(frechet_derivative f (at z) (basis 1) $1 -
                      frechet_derivative f (at z) (basis 2) $2))
            integrable_on inside(path_image g) /\
            (\t. lift(f(g t)$2 * vector_derivative g (at t) $1 +
                      f(g t)$1 * vector_derivative g (at t) $2))
            integrable_on interval[vec 0,vec 1] /\
            integral (interval[vec 0,vec 1])
              (\t. lift(f(g t)$2 * vector_derivative g (at t) $1 +
                        f(g t)$1 * vector_derivative g (at t) $2)) =
            integral (inside(path_image g))
              (\z. lift(frechet_derivative f (at z) (basis 1) $1 -
                        frechet_derivative f (at z) (basis 2) $2))`,
  ("@binding:100/green.ml:4754:4:GREEN_THEOREM_CURL:0", {miz|!(f:real^2->real^2) g u. (g absolutely_continuous_on interval [vec 0,vec 1] /\
pathfinish g = pathstart g /\
(forall z.
     z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1)) /\
open u /\
inside (path_image g) UNION path_image g SUBSET u /\
f differentiable_on u /\
(forall h. (\z. frechet_derivative f (at z) h) continuous_on u)
==> (\z.
         lift
         (frechet_derivative f (at z) (basis 1)$1 -
          frechet_derivative f (at z) (basis 2)$2)) integrable_on
    inside (path_image g) /\
    (\t.
         lift
         (f (g t)$2 * vector_derivative g (at t)$1 +
          f (g t)$1 * vector_derivative g (at t)$2)) integrable_on
    interval [vec 0,vec 1] /\
    integral (interval [vec 0,vec 1])
    (\t.
         lift
         (f (g t)$2 * vector_derivative g (at t)$1 +
          f (g t)$1 * vector_derivative g (at t)$2)) =
    integral (inside (path_image g))
    (\z.
         lift
         (frechet_derivative f (at z) (basis 1)$1 -
          frechet_derivative f (at z) (basis 2)$2)))
proof
  forall f g u.
      g absolutely_continuous_on interval [vec 0,vec 1] /\
      pathfinish g = pathstart g /\
      (forall z.
           z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1)) /\
      open u /\
      inside (path_image g) UNION path_image g SUBSET u /\
      f differentiable_on u /\
      (forall h. (\z. frechet_derivative f (at z) h) continuous_on u)
      ==> (\z.
               lift
               (frechet_derivative f (at z) (Cx (&1))$1 -
                frechet_derivative f (at z) ii$2)) integrable_on
          inside (path_image g) /\
          (\t.
               lift
               ((f (g t) :real^2)$2 * vector_derivative g (at t)$1 +
                (f (g t) :real^2)$1 * vector_derivative g (at t)$2)) integrable_on
          interval [vec 0,vec 1] /\
          integral (interval [vec 0,vec 1])
          (\t.
               lift
               ((f (g t) :real^2)$2 * vector_derivative g (at t)$1 +
                (f (g t) :real^2)$1 * vector_derivative g (at t)$2)) =
          integral (inside (path_image g))
          (\z.
               lift
               (frechet_derivative f (at z) (Cx (&1))$1 -
                frechet_derivative f (at z) ii$2)) [sufficient]
  proof
    let f be real^2->real^2;
    let g be real^1->real^2;
    let u be real^2->bool;
    assume g absolutely_continuous_on interval [vec 0,vec 1] /\
    pathfinish g = pathstart g /\
    (forall z.
         z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1)) /\
    open u /\
    inside (path_image g) UNION path_image g SUBSET u /\
    f differentiable_on u /\
    (forall h. (\z. frechet_derivative f (at z) h) continuous_on u) [hyp];
    wirtinger_dbar f integrable_on inside (path_image g) [fact]
    proof
      exists f'.
          (forall x.
               x IN inside (path_image g) ==> f' x = wirtinger_dbar f x) /\
          f' integrable_on inside (path_image g) [sufficient17]
      proof
        take \z. winding_number (g,z) * wirtinger_dbar f z;
        thus forall x.
            x IN inside (path_image g)
            ==> (\z. winding_number (g,z) * wirtinger_dbar f z) x =
                wirtinger_dbar f x
        proof
          now [sufficient19]
            let z be real^2;
            thus z IN inside (path_image g)
            ==> (\z. winding_number (g,z) * wirtinger_dbar f z) z =
                wirtinger_dbar f z
            proof
              assume z IN inside (path_image g) [hyp4];
            qed by (CONV_TAC (DEPTH_CONV BETA_CONV) THEN ASM_SIMP_TAC [COMPLEX_MUL_LID]), hyp, hyp4;
          end;
        qed by X_GEN_TAC `z:complex`, hyp, sufficient19;
        thus (\z. winding_number (g,z) * wirtinger_dbar f z) integrable_on
        inside (path_image g)
        proof
          g absolutely_continuous_on interval [vec 0,vec 1] /\
          pathfinish g = pathstart g /\
          open u /\
          inside (path_image g) UNION path_image g SUBSET u /\
          f differentiable_on u /\
          (forall h. (\z. frechet_derivative f (at z) h) continuous_on u) [first3] by ASM_REWRITE_TAC [], hyp;
          (\z. winding_number (g,z) * wirtinger_dbar f z) integrable_on
          inside (path_image g) /\
          f path_integrable_on g /\
          path_integral g f =
          Cx (&2) *
          ii *
          integral (inside (path_image g))
          (\z. winding_number (g,z) * wirtinger_dbar f z)
          ==> (\z. winding_number (g,z) * wirtinger_dbar f z) integrable_on
              inside (path_image g) [second3] by SIMP_TAC [];
          (g absolutely_continuous_on interval [vec 0,vec 1] /\
           pathfinish g = pathstart g /\
           open u /\
           inside (path_image g) UNION path_image g SUBSET u /\
           f differentiable_on u /\
           (forall h. (\z. frechet_derivative f (at z) h) continuous_on u)
           ==> (\z. winding_number (g,z) * wirtinger_dbar f z) integrable_on
               inside (path_image g) /\
               f path_integrable_on g /\
               path_integral g f =
               Cx (&2) *
               ii *
               integral (inside (path_image g))
               (\z. winding_number (g,z) * wirtinger_dbar f z))
          ==> (\z. winding_number (g,z) * wirtinger_dbar f z) integrable_on
              inside (path_image g) [sufficient18] by ANTS_TAC, hyp, first3, second3;
        qed by MP_TAC
          (ISPECL
             [`f:complex->complex`;
             `g:real^1->complex`;
             `u:complex->bool`] COMPLEX_GREEN_INSIDE), hyp, sufficient18;
      end;
    qed by MATCH_MP_TAC INTEGRABLE_EQ, sufficient17;
    (\z.
         lift
         (frechet_derivative f (at z) (Cx (&1))$1 -
          frechet_derivative f (at z) ii$2)) integrable_on
    inside (path_image g) [fact2]
    proof
      exists f'.
          (forall x.
               x IN inside (path_image g)
               ==> f' x =
                   (\z.
                        lift
                        (frechet_derivative f (at z) (Cx (&1))$1 -
                         frechet_derivative f (at z) ii$2))
                   x) /\
          f' integrable_on inside (path_image g) [sufficient12]
      proof
        take (\z. lift (Im (Cx (&2) * ii * z))) o wirtinger_dbar f;
        thus forall x.
            x IN inside (path_image g)
            ==> ((\z. lift (Im (Cx (&2) * ii * z))) o wirtinger_dbar f) x =
                (\z.
                     lift
                     (frechet_derivative f (at z) (Cx (&1))$1 -
                      frechet_derivative f (at z) ii$2))
                x
        proof
          now [sufficient14]
            let z be real^2;
            thus z IN inside (path_image g)
            ==> ((\z. lift (Im (Cx (&2) * ii * z))) o wirtinger_dbar f) z =
                (\z.
                     lift
                     (frechet_derivative f (at z) (Cx (&1))$1 -
                      frechet_derivative f (at z) ii$2))
                z
            proof
              assume z IN inside (path_image g) [hyp3];
              Im (Cx (&2) * ii * wirtinger_dbar f z) =
              frechet_derivative f (at z) (Cx (&1))$1 -
              frechet_derivative f (at z) ii$2 [sufficient16] by exec_tactic "let wirtinger_dbar_2i_im =\n  prove\n    ((parse_term\n        \"!f:complex->complex z.\\n          Im(Cx(&2) * ii * wirtinger_dbar f z) =\\n          frechet_derivative f (at z) (Cx(&1)) $1 -\\n          frechet_derivative f (at z) ii $2\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_ (REPEAT GEN_TAC)\n                        (REWRITE_TAC\n                           [WIRTINGER_DBAR_FRECHET; complex_div; GSYM CX_INV]))\n                     (REWRITE_TAC [IM_MUL_CX]))\n                  (ONCE_REWRITE_TAC [COMPLEX_MUL_ASSOC]))\n               (REWRITE_TAC [IM_MUL_CX; IM_MUL_II; RE_ADD; RE_MUL_II]))\n            (REWRITE_TAC [RE_DEF; IM_DEF])) (CONV_TAC REAL_FIELD))) in\nREWRITE_TAC [wirtinger_dbar_2i_im]", hyp, fact, hyp3;
              lift (Im (Cx (&2) * ii * wirtinger_dbar f z)) =
              lift
              (frechet_derivative f (at z) (Cx (&1))$1 -
               frechet_derivative f (at z) ii$2) [sufficient15] by AP_TERM_TAC, sufficient16;
            qed by REWRITE_TAC [o_THM], sufficient15;
          end;
        qed by X_GEN_TAC `z:complex`, hyp, fact, sufficient14;
        thus (\z. lift (Im (Cx (&2) * ii * z))) o wirtinger_dbar f integrable_on
        inside (path_image g)
        proof
          wirtinger_dbar f integrable_on inside (path_image g) /\
          linear (\z. lift (Im (Cx (&2) * ii * z))) [sufficient13] by exec_tactic "let linear_lift_im_2i =\n  prove\n    ((parse_term \"linear(\\\\z:complex. lift(Im(Cx(&2) * ii * z)))\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (thenl_\n                        (SUBGOAL_THEN\n                           (parse_term\n                              \"(\\\\z:complex. lift(Im(Cx(&2) * ii * z))) =\\n       (\\\\x:complex. lift(x$2)) o (\\\\z:complex. Cx(&2) * ii * z)\")\n                           SUBST1_TAC)\n                        [then_\n                           (then_\n                              (then_ (REWRITE_TAC [FUN_EQ_THM; o_THM])\n                                 GEN_TAC) (CONV_TAC (DEPTH_CONV BETA_CONV)))\n                           (REWRITE_TAC [IM_DEF]);\n                        ALL_TAC]) (MATCH_MP_TAC LINEAR_COMPOSE))\n                  (REWRITE_TAC [LINEAR_LIFT_COMPONENT]))\n               (MATCH_MP_TAC LINEAR_COMPLEX_LMUL))\n            (MATCH_MP_TAC LINEAR_COMPLEX_LMUL)) (REWRITE_TAC [LINEAR_ID]))) in\nASM_REWRITE_TAC [linear_lift_im_2i]", hyp, fact;
        qed by MATCH_MP_TAC INTEGRABLE_LINEAR, sufficient13;
      end;
    qed by MATCH_MP_TAC INTEGRABLE_EQ, sufficient12;
    lift
    (Im
    (Cx (&2) * ii * integral (inside (path_image g)) (wirtinger_dbar f))) =
    integral (inside (path_image g))
    (\z.
         lift
         (frechet_derivative f (at z) (Cx (&1))$1 -
          frechet_derivative f (at z) ii$2)) [first]
    proof
      wirtinger_dbar f integrable_on inside (path_image g) /\
      linear (\z. lift (Im (Cx (&2) * ii * z))) [first2] by exec_tactic "let linear_lift_im_2i =\n  prove\n    ((parse_term \"linear(\\\\z:complex. lift(Im(Cx(&2) * ii * z)))\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (thenl_\n                        (SUBGOAL_THEN\n                           (parse_term\n                              \"(\\\\z:complex. lift(Im(Cx(&2) * ii * z))) =\\n       (\\\\x:complex. lift(x$2)) o (\\\\z:complex. Cx(&2) * ii * z)\")\n                           SUBST1_TAC)\n                        [then_\n                           (then_\n                              (then_ (REWRITE_TAC [FUN_EQ_THM; o_THM])\n                                 GEN_TAC) (CONV_TAC (DEPTH_CONV BETA_CONV)))\n                           (REWRITE_TAC [IM_DEF]);\n                        ALL_TAC]) (MATCH_MP_TAC LINEAR_COMPOSE))\n                  (REWRITE_TAC [LINEAR_LIFT_COMPONENT]))\n               (MATCH_MP_TAC LINEAR_COMPLEX_LMUL))\n            (MATCH_MP_TAC LINEAR_COMPLEX_LMUL)) (REWRITE_TAC [LINEAR_ID]))) in\nASM_REWRITE_TAC [linear_lift_im_2i]", hyp, fact, fact2;
      integral (inside (path_image g))
      ((\z. lift (Im (Cx (&2) * ii * z))) o wirtinger_dbar f) =
      (\z. lift (Im (Cx (&2) * ii * z)))
      (integral (inside (path_image g)) (wirtinger_dbar f))
      ==> lift
          (Im
          (Cx (&2) *
           ii *
           integral (inside (path_image g)) (wirtinger_dbar f))) =
          integral (inside (path_image g))
          (\z.
               lift
               (frechet_derivative f (at z) (Cx (&1))$1 -
                frechet_derivative f (at z) ii$2)) [second]
      proof
        now [sufficient9]
          let z be real^2;
          thus z IN inside (path_image g)
          ==> (\x. lift (Im (Cx (&2) * ii * wirtinger_dbar f x))) z =
              (\z.
                   lift
                   (frechet_derivative f (at z) (Cx (&1))$1 -
                    frechet_derivative f (at z) ii$2))
              z
          proof
            assume z IN inside (path_image g) [hyp2];
            Im (Cx (&2) * ii * wirtinger_dbar f z) =
            frechet_derivative f (at z) (Cx (&1))$1 -
            frechet_derivative f (at z) ii$2 [sufficient11] by exec_tactic "let wirtinger_dbar_2i_im =\n  prove\n    ((parse_term\n        \"!f:complex->complex z.\\n          Im(Cx(&2) * ii * wirtinger_dbar f z) =\\n          frechet_derivative f (at z) (Cx(&1)) $1 -\\n          frechet_derivative f (at z) ii $2\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_ (REPEAT GEN_TAC)\n                        (REWRITE_TAC\n                           [WIRTINGER_DBAR_FRECHET; complex_div; GSYM CX_INV]))\n                     (REWRITE_TAC [IM_MUL_CX]))\n                  (ONCE_REWRITE_TAC [COMPLEX_MUL_ASSOC]))\n               (REWRITE_TAC [IM_MUL_CX; IM_MUL_II; RE_ADD; RE_MUL_II]))\n            (REWRITE_TAC [RE_DEF; IM_DEF])) (CONV_TAC REAL_FIELD))) in\nREWRITE_TAC [wirtinger_dbar_2i_im]", hyp, fact, fact2, hyp2;
            lift (Im (Cx (&2) * ii * wirtinger_dbar f z)) =
            lift
            (frechet_derivative f (at z) (Cx (&1))$1 -
             frechet_derivative f (at z) ii$2) [sufficient10] by AP_TERM_TAC, sufficient11;
          qed by BETA_TAC, hyp, fact, fact2, hyp2, sufficient10;
        end;
        forall x.
            x IN inside (path_image g)
            ==> (\x. lift (Im (Cx (&2) * ii * wirtinger_dbar f x))) x =
                (\z.
                     lift
                     (frechet_derivative f (at z) (Cx (&1))$1 -
                      frechet_derivative f (at z) ii$2))
                x [sufficient8] by X_GEN_TAC `z:complex`, hyp, fact, fact2, sufficient9;
        integral (inside (path_image g))
        (\x. lift (Im (Cx (&2) * ii * wirtinger_dbar f x))) =
        integral (inside (path_image g))
        (\z.
             lift
             (frechet_derivative f (at z) (Cx (&1))$1 -
              frechet_derivative f (at z) ii$2)) [sufficient7] by MATCH_MP_TAC INTEGRAL_EQ, sufficient8;
        integral (inside (path_image g))
        (\x. lift (Im (Cx (&2) * ii * wirtinger_dbar f x))) =
        lift
        (Im
        (Cx (&2) * ii * integral (inside (path_image g)) (wirtinger_dbar f)))
        ==> lift
            (Im
            (Cx (&2) *
             ii *
             integral (inside (path_image g)) (wirtinger_dbar f))) =
            integral (inside (path_image g))
            (\z.
                 lift
                 (frechet_derivative f (at z) (Cx (&1))$1 -
                  frechet_derivative f (at z) ii$2)) [sufficient6] by DISCH_THEN ((o) SUBST1_TAC SYM), hyp, fact, fact2, sufficient7;
      qed by REWRITE_TAC [o_DEF], sufficient6;
      (wirtinger_dbar f integrable_on inside (path_image g) /\
       linear (\z. lift (Im (Cx (&2) * ii * z)))
       ==> integral (inside (path_image g))
           ((\z. lift (Im (Cx (&2) * ii * z))) o wirtinger_dbar f) =
           (\z. lift (Im (Cx (&2) * ii * z)))
           (integral (inside (path_image g)) (wirtinger_dbar f)))
      ==> lift
          (Im
          (Cx (&2) *
           ii *
           integral (inside (path_image g)) (wirtinger_dbar f))) =
          integral (inside (path_image g))
          (\z.
               lift
               (frechet_derivative f (at z) (Cx (&1))$1 -
                frechet_derivative f (at z) ii$2)) [sufficient5] by ANTS_TAC, hyp, fact, fact2, first2, second;
    qed by MP_TAC
      (ISPECL
         [`wirtinger_dbar (f:complex->complex)`;
         `inside(path_image(g:real^1->complex))`;
         `\z:complex. lift(Im(Cx(&2) * ii * z))`] INTEGRAL_LINEAR), hyp, fact, fact2, sufficient5;
    ((\t.
          lift
          (f (g t)$2 * vector_derivative g (at t)$1 +
           f (g t)$1 * vector_derivative g (at t)$2)) has_integral
     integral (inside (path_image g))
     (\z.
          lift
          (frechet_derivative f (at z) (Cx (&1))$1 -
           frechet_derivative f (at z) ii$2)))
    (interval [vec 0,vec 1])
    ==> (\t.
             lift
             (f (g t)$2 * vector_derivative g (at t)$1 +
              f (g t)$1 * vector_derivative g (at t)$2)) integrable_on
        interval [vec 0,vec 1] /\
        integral (interval [vec 0,vec 1])
        (\t.
             lift
             (f (g t)$2 * vector_derivative g (at t)$1 +
              f (g t)$1 * vector_derivative g (at t)$2)) =
        integral (inside (path_image g))
        (\z.
             lift
             (frechet_derivative f (at z) (Cx (&1))$1 -
              frechet_derivative f (at z) ii$2)) [second2] by REWRITE_TAC [HAS_INTEGRAL_INTEGRABLE_INTEGRAL];
    ((\t.
          lift
          (f (g t)$2 * vector_derivative g (at t)$1 +
           f (g t)$1 * vector_derivative g (at t)$2)) has_integral
     lift
     (Im
     (Cx (&2) * ii * integral (inside (path_image g)) (wirtinger_dbar f))))
    (interval [vec 0,vec 1])
    ==> (\t.
             lift
             (f (g t)$2 * vector_derivative g (at t)$1 +
              f (g t)$1 * vector_derivative g (at t)$2)) integrable_on
        interval [vec 0,vec 1] /\
        integral (interval [vec 0,vec 1])
        (\t.
             lift
             (f (g t)$2 * vector_derivative g (at t)$1 +
              f (g t)$1 * vector_derivative g (at t)$2)) =
        integral (inside (path_image g))
        (\z.
             lift
             (frechet_derivative f (at z) (Cx (&1))$1 -
              frechet_derivative f (at z) ii$2)) [sufficient4] by SUBGOAL_THEN
      `lift(Im(Cx(&2) * ii *
                 integral (inside(path_image g))
                          (wirtinger_dbar (f:complex->complex)))) =
         integral (inside(path_image g))
           (\z. lift(frechet_derivative f (at z) (Cx(&1)) $1 -
                     frechet_derivative f (at z) ii $2))`
      (fun th -> REWRITE_TAC [th]), hyp, fact, fact2, first, second2;
    (g absolutely_continuous_on interval [vec 0,vec 1] /\
     pathfinish g = pathstart g /\
     (forall z.
          z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1)) /\
     open u /\
     inside (path_image g) UNION path_image g SUBSET u /\
     f differentiable_on u /\
     (forall h. (\z. frechet_derivative f (at z) h) continuous_on u)
     ==> ((\t.
               lift
               (f (g t)$2 * vector_derivative g (at t)$1 +
                f (g t)$1 * vector_derivative g (at t)$2)) has_integral
          lift
          (Im
          (Cx (&2) *
           ii *
           integral (inside (path_image g)) (wirtinger_dbar f))))
         (interval [vec 0,vec 1]))
    ==> (\t.
             lift
             (f (g t)$2 * vector_derivative g (at t)$1 +
              f (g t)$1 * vector_derivative g (at t)$2)) integrable_on
        interval [vec 0,vec 1] /\
        integral (interval [vec 0,vec 1])
        (\t.
             lift
             (f (g t)$2 * vector_derivative g (at t)$1 +
              f (g t)$1 * vector_derivative g (at t)$2)) =
        integral (inside (path_image g))
        (\z.
             lift
             (frechet_derivative f (at z) (Cx (&1))$1 -
              frechet_derivative f (at z) ii$2)) [sufficient3] by ASM_REWRITE_TAC [], hyp, fact, fact2, sufficient4;
    (\t.
         lift
         (f (g t)$2 * vector_derivative g (at t)$1 +
          f (g t)$1 * vector_derivative g (at t)$2)) integrable_on
    interval [vec 0,vec 1] /\
    integral (interval [vec 0,vec 1])
    (\t.
         lift
         (f (g t)$2 * vector_derivative g (at t)$1 +
          f (g t)$1 * vector_derivative g (at t)$2)) =
    integral (inside (path_image g))
    (\z.
         lift
         (frechet_derivative f (at z) (Cx (&1))$1 -
          frechet_derivative f (at z) ii$2)) [sufficient2] by exec_tactic "let green_theorem_real =\n  prove\n    ((parse_term\n        \"!f:complex->complex g u.\\n          g absolutely_continuous_on interval[vec 0,vec 1] /\\\\\\n          pathfinish g = pathstart g /\\\\\\n          (!z. z IN inside(path_image g) ==> winding_number(g,z) = Cx(&1)) /\\\\\\n          open u /\\\\\\n          inside(path_image g) UNION path_image g SUBSET u /\\\\\\n          f differentiable_on u /\\\\\\n          (!h:complex. (\\\\z. frechet_derivative f (at z) h) continuous_on u)\\n          ==> ((\\\\t. lift(f(g t)$2 * vector_derivative g (at t) $1 +\\n                         f(g t)$1 * vector_derivative g (at t) $2))\\n               has_integral\\n               lift(Im(Cx(&2) * ii *\\n                       integral (inside(path_image g))\\n                                (wirtinger_dbar f))))\\n              (interval[vec 0,vec 1])\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (thenl_\n                              (then_\n                                 (then_\n                                    (then_\n                                       (then_\n                                          (then_\n                                             (then_ (REPEAT GEN_TAC)\n                                                STRIP_TAC)\n                                             (MP_TAC\n                                                (ISPECL\n                                                   [parse_term\n                                                      \"f:complex->complex\";\n                                                   parse_term\n                                                     \"g:real^1->complex\";\n                                                   parse_term\n                                                     \"u:complex->bool\"]\n                                                   COMPLEX_GREEN_INSIDE)))\n                                          (ASM_REWRITE_TAC []))\n                                       (DISCH_THEN ((o) MP_TAC CONJUNCT2)))\n                                    (REWRITE_TAC\n                                       [GSYM\n                                          HAS_PATH_INTEGRAL_INTEGRABLE_INTEGRAL]))\n                                 (SUBGOAL_THEN\n                                    (parse_term\n                                       \"integral (inside(path_image g))\\n         (\\\\z. winding_number(g:real^1->complex,z) * wirtinger_dbar f z) =\\n       integral (inside(path_image g)) (wirtinger_dbar f)\")\n                                    (fun th -> REWRITE_TAC [th])))\n                              [then_\n                                 (then_\n                                    (then_ (MATCH_MP_TAC INTEGRAL_EQ)\n                                       (X_GEN_TAC (parse_term \"z:complex\")))\n                                    DISCH_TAC)\n                                 (ASM_SIMP_TAC [COMPLEX_MUL_LID]);\n                              ALL_TAC])\n                           (REWRITE_TAC\n                              [REWRITE_RULE [complex_mul] HAS_PATH_INTEGRAL]))\n                        (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV)\n                           [HAS_INTEGRAL_COMPONENTWISE]))\n                     (REWRITE_TAC\n                        [DIMINDEX_2; FORALL_2; GSYM IM_DEF; GSYM RE_DEF]))\n                  (DISCH_THEN ((o) MP_TAC CONJUNCT2)))\n               (REWRITE_TAC [IM; GSYM IM_DEF; GSYM RE_DEF]))\n            (SIMP_TAC [REAL_ADD_AC])) (DISCH_THEN ACCEPT_TAC))) in\nMP_TAC\n  (ISPECL\n     [parse_term \"f:complex->complex\";\n     parse_term \"g:real^1->complex\";\n     parse_term \"u:complex->bool\"] green_theorem_real)", hyp, fact, fact2, sufficient3;
  qed by ASM_REWRITE_TAC [], hyp, fact, fact2, sufficient2;
qed by REWRITE_TAC [COMPLEX_BASIS], sufficient;
|miz}));;

(* De-complexified area formula: integral of x*dy = area (x*y' form).        *)
let GREEN_AREA = Miz3_inline.prove
 (`!g. g absolutely_continuous_on interval[vec 0,vec 1] /\
       pathfinish g = pathstart g /\
       (!z. z IN inside(path_image g) ==> winding_number(g,z) = Cx(&1))
       ==> (\t. lift(g t $1 * vector_derivative g (at t) $2))
           integrable_on interval[vec 0,vec 1] /\
           integral (interval[vec 0,vec 1])
             (\t. lift(g t $1 * vector_derivative g (at t) $2)) =
           lift(measure(inside(path_image g)))`,
  ("@binding:100/green.ml:4903:4:GREEN_AREA:0", {miz|!g. (g absolutely_continuous_on interval [vec 0,vec 1] /\
pathfinish g = pathstart g /\
(forall z.
     z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1))
==> (\t. lift (g t$1 * vector_derivative g (at t)$2)) integrable_on
    interval [vec 0,vec 1] /\
    integral (interval [vec 0,vec 1])
    (\t. lift (g t$1 * vector_derivative g (at t)$2)) =
    lift (measure (inside (path_image g))))
proof
  forall g.
      g absolutely_continuous_on interval [vec 0,vec 1] /\
      pathfinish g = pathstart g /\
      (forall z.
           z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1))
      ==> ((\t. lift (g t$1 * vector_derivative g (at t)$2)) has_integral
           lift (measure (inside (path_image g))))
          (interval [vec 0,vec 1]) [sufficient]
  proof
    let g be real^1->real^2;
    assume g absolutely_continuous_on interval [vec 0,vec 1] /\
    pathfinish g = pathstart g /\
    (forall z.
         z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1)) [hyp];
    now [sufficient12]
      assume ((\x.
            lift
            (Re (g x) * Im (vector_derivative g (at x)) +
             --Im (g x) * Re (vector_derivative g (at x)))) has_integral
       lift (&2 * measure (inside (path_image g))))
      (interval [vec 0,vec 1]) [hyp2];
      assume ((\x.
            lift
            (Re (g x) * Im (vector_derivative g (at x)) +
             Im (g x) * Re (vector_derivative g (at x)))) has_integral
       vec 0)
      (interval [vec 0,vec 1]) [hyp3];
      thus ((\t. lift (Re (g t) * Im (vector_derivative g (at t)))) has_integral
       lift (measure (inside (path_image g))))
      (interval [vec 0,vec 1])
      proof
        forall t.
            lift (Re (g t) * Im (vector_derivative g (at t))) =
            inv (&2) %
            (lift
             (Re (g t) * Im (vector_derivative g (at t)) +
              --Im (g t) * Re (vector_derivative g (at t))) +
             lift
             (Re (g t) * Im (vector_derivative g (at t)) +
              Im (g t) * Re (vector_derivative g (at t)))) [first]
        proof
          let t be real^1;
          lift (Re (g t) * Im (vector_derivative g (at t))) =
          lift
          (inv (&2) *
           ((Re (g t) * Im (vector_derivative g (at t)) +
             --Im (g t) * Re (vector_derivative g (at t))) +
            Re (g t) * Im (vector_derivative g (at t)) +
            Im (g t) * Re (vector_derivative g (at t)))) [sufficient13] by (AP_TERM_TAC THEN REAL_ARITH_TAC), hyp, hyp2, hyp3;
        qed by REWRITE_TAC [GSYM LIFT_ADD; GSYM LIFT_CMUL], sufficient13;
        ((\t.
              inv (&2) %
              (lift
               (Re (g t) * Im (vector_derivative g (at t)) +
                --Im (g t) * Re (vector_derivative g (at t))) +
               lift
               (Re (g t) * Im (vector_derivative g (at t)) +
                Im (g t) * Re (vector_derivative g (at t))))) has_integral
         lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [second]
        proof
          lift (measure (inside (path_image g))) =
          inv (&2) % (lift (&2 * measure (inside (path_image g))) + vec 0) [first2] by (REWRITE_TAC [VECTOR_ADD_RID; GSYM LIFT_CMUL; LIFT_EQ] THEN REAL_ARITH_TAC), hyp, hyp2, hyp3;
          ((\t.
                inv (&2) %
                (lift
                 (Re (g t) * Im (vector_derivative g (at t)) +
                  --Im (g t) * Re (vector_derivative g (at t))) +
                 lift
                 (Re (g t) * Im (vector_derivative g (at t)) +
                  Im (g t) * Re (vector_derivative g (at t))))) has_integral
           inv (&2) % (lift (&2 * measure (inside (path_image g))) + vec 0))
          (interval [vec 0,vec 1]) [second2]
          proof
            ((\t.
                  lift
                  (Re (g t) * Im (vector_derivative g (at t)) +
                   --Im (g t) * Re (vector_derivative g (at t)))) has_integral
             lift (&2 * measure (inside (path_image g))))
            (interval [vec 0,vec 1]) /\
            ((\t.
                  lift
                  (Re (g t) * Im (vector_derivative g (at t)) +
                   Im (g t) * Re (vector_derivative g (at t)))) has_integral
             vec 0)
            (interval [vec 0,vec 1]) [sufficient15]
            proof
              thus ((\t.
                    lift
                    (Re (g t) * Im (vector_derivative g (at t)) +
                     --Im (g t) * Re (vector_derivative g (at t)))) has_integral
               lift (&2 * measure (inside (path_image g))))
              (interval [vec 0,vec 1]) by FIRST_ASSUM ACCEPT_TAC, hyp, hyp2, hyp3;
              thus ((\t.
                    lift
                    (Re (g t) * Im (vector_derivative g (at t)) +
                     Im (g t) * Re (vector_derivative g (at t)))) has_integral
               vec 0)
              (interval [vec 0,vec 1]) by FIRST_ASSUM ACCEPT_TAC, hyp, hyp2, hyp3;
            end;
            ((\t.
                  lift
                  (Re (g t) * Im (vector_derivative g (at t)) +
                   --Im (g t) * Re (vector_derivative g (at t))) +
                  lift
                  (Re (g t) * Im (vector_derivative g (at t)) +
                   Im (g t) * Re (vector_derivative g (at t)))) has_integral
             lift (&2 * measure (inside (path_image g))) + vec 0)
            (interval [vec 0,vec 1]) [sufficient14] by MATCH_MP_TAC HAS_INTEGRAL_ADD, sufficient15;
          qed by MATCH_MP_TAC HAS_INTEGRAL_CMUL, sufficient14;
        qed by SUBGOAL_THEN
          `lift(measure(inside(path_image(g:real^1->complex)))) =
             inv(&2) % (lift (&2 * measure(inside(path_image g))) +
                        (vec 0:real^1))`
          SUBST1_TAC, hyp, hyp2, hyp3, first2, second2;
      qed by SUBGOAL_THEN
        `!t:real^1. lift(Re (g t) * Im (vector_derivative g (at t))) =
           inv(&2) %
             (lift (Re (g t) * Im (vector_derivative g (at t)) +
                      --Im (g t) * Re (vector_derivative g (at t))) +
              lift (Re (g t) * Im (vector_derivative g (at t)) +
                      Im (g t) * Re (vector_derivative g (at t))))`
        (fun th -> REWRITE_TAC [th]), hyp, hyp2, hyp3, first, second;
    end;
    (((\x.
           lift
           (Re (g x) * Re (vector_derivative g (at x)) -
            --Im (g x) * Im (vector_derivative g (at x)))) has_integral
      vec 0)
     (interval [vec 0,vec 1]) /\
     ((\x.
           lift
           (Re (g x) * Im (vector_derivative g (at x)) +
            --Im (g x) * Re (vector_derivative g (at x)))) has_integral
      lift (&2 * measure (inside (path_image g))))
     (interval [vec 0,vec 1])) /\
    ((\x.
          lift
          (Re (g x) * Re (vector_derivative g (at x)) -
           Im (g x) * Im (vector_derivative g (at x)))) has_integral
     vec 0)
    (interval [vec 0,vec 1]) /\
    ((\x.
          lift
          (Re (g x) * Im (vector_derivative g (at x)) +
           Im (g x) * Re (vector_derivative g (at x)))) has_integral
     vec 0)
    (interval [vec 0,vec 1])
    ==> ((\t. lift (Re (g t) * Im (vector_derivative g (at t)))) has_integral
         lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [sufficient11] by exec_tactic "DISCH_THEN\n  (fun th ->\n     let b = CONJUNCT2 (CONJUNCT1 th)\n     and d = CONJUNCT2 (CONJUNCT2 th) in then_ (ASSUME_TAC b) (ASSUME_TAC d))", hyp, sufficient12;
    (((\x.
           lift
           (Re (g x) * Re (vector_derivative g (at x)) -
            --Im (g x) * Im (vector_derivative g (at x)))) has_integral
      vec 0)
     (interval [vec 0,vec 1]) /\
     ((\x.
           lift
           (Re (g x) * Im (vector_derivative g (at x)) +
            --Im (g x) * Re (vector_derivative g (at x)))) has_integral
      lift (&2 * &1 * measure (inside (path_image g))))
     (interval [vec 0,vec 1])) /\
    ((\x.
          lift
          (Re (g x) * Re (vector_derivative g (at x)) -
           Im (g x) * Im (vector_derivative g (at x)))) has_integral
     vec 0)
    (interval [vec 0,vec 1]) /\
    ((\x.
          lift
          (Re (g x) * Im (vector_derivative g (at x)) +
           Im (g x) * Re (vector_derivative g (at x)))) has_integral
     vec 0)
    (interval [vec 0,vec 1])
    ==> ((\t. lift (Re (g t) * Im (vector_derivative g (at t)))) has_integral
         lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [sufficient10] by REWRITE_TAC [REAL_MUL_LID; COMPLEX_VEC_0], sufficient11;
    (((\x.
           lift
           (Re (g x) * Re (vector_derivative g (at x)) -
            --Im (g x) * Im (vector_derivative g (at x)))) has_integral
      lift (&2 * &0 * measure (inside (path_image g))))
     (interval [vec 0,vec 1]) /\
     ((\x.
           lift
           (Re (g x) * Im (vector_derivative g (at x)) +
            --Im (g x) * Re (vector_derivative g (at x)))) has_integral
      lift (&2 * &1 * measure (inside (path_image g))))
     (interval [vec 0,vec 1])) /\
    ((\x.
          lift
          (Re (g x) * Re (vector_derivative g (at x)) -
           Im (g x) * Im (vector_derivative g (at x)))) has_integral
     lift (&0))
    (interval [vec 0,vec 1]) /\
    ((\x.
          lift
          (Re (g x) * Im (vector_derivative g (at x)) +
           Im (g x) * Re (vector_derivative g (at x)))) has_integral
     lift (&0))
    (interval [vec 0,vec 1])
    ==> ((\t. lift (Re (g t) * Im (vector_derivative g (at t)))) has_integral
         lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [sufficient9] by REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; LIFT_NUM], sufficient10;
    (((\x.
           lift
           (Re
           (complex
           (Re (g x) * Re (vector_derivative g (at x)) -
            --Im (g x) * Im (vector_derivative g (at x)),
            Re (g x) * Im (vector_derivative g (at x)) +
            --Im (g x) * Re (vector_derivative g (at x)))))) has_integral
      lift (Re (Cx (&2) * ii * Cx (measure (inside (path_image g))))))
     (interval [vec 0,vec 1]) /\
     ((\x.
           lift
           (Im
           (complex
           (Re (g x) * Re (vector_derivative g (at x)) -
            --Im (g x) * Im (vector_derivative g (at x)),
            Re (g x) * Im (vector_derivative g (at x)) +
            --Im (g x) * Re (vector_derivative g (at x)))))) has_integral
      lift (Im (Cx (&2) * ii * Cx (measure (inside (path_image g))))))
     (interval [vec 0,vec 1])) /\
    ((\x.
          lift
          (Re
          (complex
          (Re (g x) * Re (vector_derivative g (at x)) -
           Im (g x) * Im (vector_derivative g (at x)),
           Re (g x) * Im (vector_derivative g (at x)) +
           Im (g x) * Re (vector_derivative g (at x)))))) has_integral
     lift (Re (Cx (&0))))
    (interval [vec 0,vec 1]) /\
    ((\x.
          lift
          (Im
          (complex
          (Re (g x) * Re (vector_derivative g (at x)) -
           Im (g x) * Im (vector_derivative g (at x)),
           Re (g x) * Im (vector_derivative g (at x)) +
           Im (g x) * Re (vector_derivative g (at x)))))) has_integral
     lift (Im (Cx (&0))))
    (interval [vec 0,vec 1])
    ==> ((\t. lift (Re (g t) * Im (vector_derivative g (at t)))) has_integral
         lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [sufficient8] by REWRITE_TAC [RE; IM; RE_II; IM_II; RE_CX; IM_CX; IM_MUL_CX; RE_MUL_CX], sufficient9;
    (forall i.
         1 <= i /\ i <= dimindex (:2)
         ==> ((\x.
                   lift
                   ((\x.
                         complex
                         (Re (g x) * Re (vector_derivative g (at x)) -
                          --Im (g x) * Im (vector_derivative g (at x)),
                          Re (g x) * Im (vector_derivative g (at x)) +
                          --Im (g x) * Re (vector_derivative g (at x))))
                    x$
                    i)) has_integral
              lift
              ((Cx (&2) * ii * Cx (measure (inside (path_image g))))$i))
             (interval [vec 0,vec 1])) /\
    (forall i.
         1 <= i /\ i <= dimindex (:2)
         ==> ((\x.
                   lift
                   ((\x.
                         complex
                         (Re (I (g x)) * Re (vector_derivative g (at x)) -
                          Im (I (g x)) * Im (vector_derivative g (at x)),
                          Re (I (g x)) * Im (vector_derivative g (at x)) +
                          Im (I (g x)) * Re (vector_derivative g (at x))))
                    x$
                    i)) has_integral
              lift (Cx (&0)$i))
             (interval [vec 0,vec 1]))
    ==> ((\t. lift (g t$1 * vector_derivative g (at t)$2)) has_integral
         lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [sufficient7] by REWRITE_TAC [DIMINDEX_2; FORALL_2; GSYM IM_DEF; GSYM RE_DEF; I_DEF], sufficient8;
    ((\x.
          complex
          (Re (g x) * Re (vector_derivative g (at x)) -
           --Im (g x) * Im (vector_derivative g (at x)),
           Re (g x) * Im (vector_derivative g (at x)) +
           --Im (g x) * Re (vector_derivative g (at x)))) has_integral
     Cx (&2) * ii * Cx (measure (inside (path_image g))))
    (interval [vec 0,vec 1]) /\
    ((\x.
          complex
          (Re (I (g x)) * Re (vector_derivative g (at x)) -
           Im (I (g x)) * Im (vector_derivative g (at x)),
           Re (I (g x)) * Im (vector_derivative g (at x)) +
           Im (I (g x)) * Re (vector_derivative g (at x)))) has_integral
     Cx (&0))
    (interval [vec 0,vec 1])
    ==> ((\t. lift (g t$1 * vector_derivative g (at t)$2)) has_integral
         lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [sufficient6] by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [HAS_INTEGRAL_COMPONENTWISE], hyp, sufficient7;
    ((\x.
          complex
          (Re (cnj (g x)) * Re (vector_derivative g (at x)) -
           Im (cnj (g x)) * Im (vector_derivative g (at x)),
           Re (cnj (g x)) * Im (vector_derivative g (at x)) +
           Im (cnj (g x)) * Re (vector_derivative g (at x)))) has_integral
     Cx (&2) * ii * Cx (measure (inside (path_image g))))
    (interval [vec 0,vec 1]) /\
    ((\x.
          complex
          (Re (I (g x)) * Re (vector_derivative g (at x)) -
           Im (I (g x)) * Im (vector_derivative g (at x)),
           Re (I (g x)) * Im (vector_derivative g (at x)) +
           Im (I (g x)) * Re (vector_derivative g (at x)))) has_integral
     Cx (&0))
    (interval [vec 0,vec 1])
    ==> ((\t. lift (g t$1 * vector_derivative g (at t)$2)) has_integral
         lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [sufficient5] by REWRITE_TAC [RE_CNJ; IM_CNJ], sufficient6;
    (cnj has_path_integral
     Cx (&2) * ii * Cx (measure (inside (path_image g))))
    g /\
    (I has_path_integral Cx (&0)) g
    ==> ((\t. lift (g t$1 * vector_derivative g (at t)$2)) has_integral
         lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [sufficient4] by REWRITE_TAC [REWRITE_RULE [complex_mul] HAS_PATH_INTEGRAL], sufficient5;
    (g absolutely_continuous_on interval [vec 0,vec 1] /\
     pathfinish g = pathstart g /\
     (forall z.
          z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1))
     ==> (cnj has_path_integral
          Cx (&2) * ii * Cx (measure (inside (path_image g))))
         g)
    ==> (g absolutely_continuous_on interval [vec 0,vec 1] /\
         pathfinish g = pathstart g /\
         (forall z.
              z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1))
         ==> (I has_path_integral Cx (&0)) g)
    ==> ((\t. lift (g t$1 * vector_derivative g (at t)$2)) has_integral
         lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [sufficient3] by ASM_REWRITE_TAC [IMP_IMP], hyp, sufficient4;
    (g absolutely_continuous_on interval [vec 0,vec 1] /\
     pathfinish g = pathstart g /\
     (forall z.
          z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1))
     ==> (I has_path_integral Cx (&0)) g)
    ==> ((\t. lift (g t$1 * vector_derivative g (at t)$2)) has_integral
         lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [sufficient2] by MP_TAC (SPEC `g:real^1->complex` COMPLEX_GREEN_CNJ), hyp, sufficient3;
  qed by MP_TAC (SPEC `g:real^1->complex` COMPLEX_GREEN_I), hyp, sufficient2;
qed by REWRITE_TAC [GSYM HAS_INTEGRAL_INTEGRABLE_INTEGRAL], sufficient;
|miz}));;

(* De-complexified area formula: integral of y*dx = -area (x'*y form).       *)
let GREEN_AREA_ALT = Miz3_inline.prove
 (`!g. g absolutely_continuous_on interval[vec 0,vec 1] /\
       pathfinish g = pathstart g /\
       (!z. z IN inside(path_image g) ==> winding_number(g,z) = Cx(&1))
       ==> (\t. lift(vector_derivative g (at t) $1 * g t $2))
           integrable_on interval[vec 0,vec 1] /\
           integral (interval[vec 0,vec 1])
             (\t. lift(vector_derivative g (at t) $1 * g t $2)) =
           --lift(measure(inside(path_image g)))`,
  ("@binding:100/green.ml:4952:4:GREEN_AREA_ALT:0", {miz|!g. (g absolutely_continuous_on interval [vec 0,vec 1] /\
pathfinish g = pathstart g /\
(forall z.
     z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1))
==> (\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
    interval [vec 0,vec 1] /\
    integral (interval [vec 0,vec 1])
    (\t. lift (vector_derivative g (at t)$1 * g t$2)) =
    --lift (measure (inside (path_image g))))
proof
  forall g.
      g absolutely_continuous_on interval [vec 0,vec 1] /\
      pathfinish g = pathstart g /\
      (forall z.
           z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1))
      ==> ((\t. lift (vector_derivative g (at t)$1 * g t$2)) has_integral
           --lift (measure (inside (path_image g))))
          (interval [vec 0,vec 1]) [sufficient]
  proof
    let g be real^1->real^2;
    assume g absolutely_continuous_on interval [vec 0,vec 1] /\
    pathfinish g = pathstart g /\
    (forall z.
         z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1)) [hyp];
    now [sufficient12]
      assume ((\x.
            lift
            (Re (g x) * Im (vector_derivative g (at x)) +
             --Im (g x) * Re (vector_derivative g (at x)))) has_integral
       lift (&2 * measure (inside (path_image g))))
      (interval [vec 0,vec 1]) [hyp2];
      assume ((\x.
            lift
            (Re (g x) * Im (vector_derivative g (at x)) +
             Im (g x) * Re (vector_derivative g (at x)))) has_integral
       vec 0)
      (interval [vec 0,vec 1]) [hyp3];
      thus ((\t. lift (Re (vector_derivative g (at t)) * Im (g t))) has_integral
       --lift (measure (inside (path_image g))))
      (interval [vec 0,vec 1])
      proof
        forall t.
            lift (Re (vector_derivative g (at t)) * Im (g t)) =
            --inv (&2) %
            (lift
             (Re (g t) * Im (vector_derivative g (at t)) +
              --Im (g t) * Re (vector_derivative g (at t))) -
             lift
             (Re (g t) * Im (vector_derivative g (at t)) +
              Im (g t) * Re (vector_derivative g (at t)))) [first]
        proof
          let t be real^1;
          lift (Re (vector_derivative g (at t)) * Im (g t)) =
          lift
          (--inv (&2) *
           ((Re (g t) * Im (vector_derivative g (at t)) +
             --Im (g t) * Re (vector_derivative g (at t))) -
            (Re (g t) * Im (vector_derivative g (at t)) +
             Im (g t) * Re (vector_derivative g (at t))))) [sufficient13] by (AP_TERM_TAC THEN REAL_ARITH_TAC), hyp, hyp2, hyp3;
        qed by REWRITE_TAC [GSYM LIFT_SUB; GSYM LIFT_CMUL], sufficient13;
        ((\t.
              --inv (&2) %
              (lift
               (Re (g t) * Im (vector_derivative g (at t)) +
                --Im (g t) * Re (vector_derivative g (at t))) -
               lift
               (Re (g t) * Im (vector_derivative g (at t)) +
                Im (g t) * Re (vector_derivative g (at t))))) has_integral
         --lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [second]
        proof
          --lift (measure (inside (path_image g))) =
          --inv (&2) % (lift (&2 * measure (inside (path_image g))) - vec 0) [first2] by (REWRITE_TAC [VECTOR_SUB_RZERO; GSYM LIFT_CMUL; GSYM LIFT_NEG; LIFT_EQ] THEN REAL_ARITH_TAC), hyp, hyp2, hyp3;
          ((\t.
                --inv (&2) %
                (lift
                 (Re (g t) * Im (vector_derivative g (at t)) +
                  --Im (g t) * Re (vector_derivative g (at t))) -
                 lift
                 (Re (g t) * Im (vector_derivative g (at t)) +
                  Im (g t) * Re (vector_derivative g (at t))))) has_integral
           --inv (&2) % (lift (&2 * measure (inside (path_image g))) - vec 0))
          (interval [vec 0,vec 1]) [second2]
          proof
            ((\t.
                  lift
                  (Re (g t) * Im (vector_derivative g (at t)) +
                   --Im (g t) * Re (vector_derivative g (at t)))) has_integral
             lift (&2 * measure (inside (path_image g))))
            (interval [vec 0,vec 1]) /\
            ((\t.
                  lift
                  (Re (g t) * Im (vector_derivative g (at t)) +
                   Im (g t) * Re (vector_derivative g (at t)))) has_integral
             vec 0)
            (interval [vec 0,vec 1]) [sufficient15]
            proof
              thus ((\t.
                    lift
                    (Re (g t) * Im (vector_derivative g (at t)) +
                     --Im (g t) * Re (vector_derivative g (at t)))) has_integral
               lift (&2 * measure (inside (path_image g))))
              (interval [vec 0,vec 1]) by FIRST_ASSUM ACCEPT_TAC, hyp, hyp2, hyp3;
              thus ((\t.
                    lift
                    (Re (g t) * Im (vector_derivative g (at t)) +
                     Im (g t) * Re (vector_derivative g (at t)))) has_integral
               vec 0)
              (interval [vec 0,vec 1]) by FIRST_ASSUM ACCEPT_TAC, hyp, hyp2, hyp3;
            end;
            ((\t.
                  lift
                  (Re (g t) * Im (vector_derivative g (at t)) +
                   --Im (g t) * Re (vector_derivative g (at t))) -
                  lift
                  (Re (g t) * Im (vector_derivative g (at t)) +
                   Im (g t) * Re (vector_derivative g (at t)))) has_integral
             lift (&2 * measure (inside (path_image g))) - vec 0)
            (interval [vec 0,vec 1]) [sufficient14] by MATCH_MP_TAC HAS_INTEGRAL_SUB, sufficient15;
          qed by MATCH_MP_TAC HAS_INTEGRAL_CMUL, sufficient14;
        qed by SUBGOAL_THEN
          `--lift(measure(inside(path_image(g:real^1->complex)))) =
             --inv(&2) % (lift (&2 * measure(inside(path_image g))) -
                          (vec 0:real^1))`
          SUBST1_TAC, hyp, hyp2, hyp3, first2, second2;
      qed by SUBGOAL_THEN
        `!t:real^1. lift(Re (vector_derivative g (at t)) * Im (g t)) =
           --inv(&2) %
             (lift (Re (g t) * Im (vector_derivative g (at t)) +
                      --Im (g t) * Re (vector_derivative g (at t))) -
              lift (Re (g t) * Im (vector_derivative g (at t)) +
                      Im (g t) * Re (vector_derivative g (at t))))`
        (fun th -> REWRITE_TAC [th]), hyp, hyp2, hyp3, first, second;
    end;
    (((\x.
           lift
           (Re (g x) * Re (vector_derivative g (at x)) -
            --Im (g x) * Im (vector_derivative g (at x)))) has_integral
      vec 0)
     (interval [vec 0,vec 1]) /\
     ((\x.
           lift
           (Re (g x) * Im (vector_derivative g (at x)) +
            --Im (g x) * Re (vector_derivative g (at x)))) has_integral
      lift (&2 * measure (inside (path_image g))))
     (interval [vec 0,vec 1])) /\
    ((\x.
          lift
          (Re (g x) * Re (vector_derivative g (at x)) -
           Im (g x) * Im (vector_derivative g (at x)))) has_integral
     vec 0)
    (interval [vec 0,vec 1]) /\
    ((\x.
          lift
          (Re (g x) * Im (vector_derivative g (at x)) +
           Im (g x) * Re (vector_derivative g (at x)))) has_integral
     vec 0)
    (interval [vec 0,vec 1])
    ==> ((\t. lift (Re (vector_derivative g (at t)) * Im (g t))) has_integral
         --lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [sufficient11] by exec_tactic "DISCH_THEN\n  (fun th ->\n     let b = CONJUNCT2 (CONJUNCT1 th)\n     and d = CONJUNCT2 (CONJUNCT2 th) in then_ (ASSUME_TAC b) (ASSUME_TAC d))", hyp, sufficient12;
    (((\x.
           lift
           (Re (g x) * Re (vector_derivative g (at x)) -
            --Im (g x) * Im (vector_derivative g (at x)))) has_integral
      vec 0)
     (interval [vec 0,vec 1]) /\
     ((\x.
           lift
           (Re (g x) * Im (vector_derivative g (at x)) +
            --Im (g x) * Re (vector_derivative g (at x)))) has_integral
      lift (&2 * &1 * measure (inside (path_image g))))
     (interval [vec 0,vec 1])) /\
    ((\x.
          lift
          (Re (g x) * Re (vector_derivative g (at x)) -
           Im (g x) * Im (vector_derivative g (at x)))) has_integral
     vec 0)
    (interval [vec 0,vec 1]) /\
    ((\x.
          lift
          (Re (g x) * Im (vector_derivative g (at x)) +
           Im (g x) * Re (vector_derivative g (at x)))) has_integral
     vec 0)
    (interval [vec 0,vec 1])
    ==> ((\t. lift (Re (vector_derivative g (at t)) * Im (g t))) has_integral
         --lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [sufficient10] by REWRITE_TAC [REAL_MUL_LID; COMPLEX_VEC_0], sufficient11;
    (((\x.
           lift
           (Re (g x) * Re (vector_derivative g (at x)) -
            --Im (g x) * Im (vector_derivative g (at x)))) has_integral
      lift (&2 * &0 * measure (inside (path_image g))))
     (interval [vec 0,vec 1]) /\
     ((\x.
           lift
           (Re (g x) * Im (vector_derivative g (at x)) +
            --Im (g x) * Re (vector_derivative g (at x)))) has_integral
      lift (&2 * &1 * measure (inside (path_image g))))
     (interval [vec 0,vec 1])) /\
    ((\x.
          lift
          (Re (g x) * Re (vector_derivative g (at x)) -
           Im (g x) * Im (vector_derivative g (at x)))) has_integral
     lift (&0))
    (interval [vec 0,vec 1]) /\
    ((\x.
          lift
          (Re (g x) * Im (vector_derivative g (at x)) +
           Im (g x) * Re (vector_derivative g (at x)))) has_integral
     lift (&0))
    (interval [vec 0,vec 1])
    ==> ((\t. lift (Re (vector_derivative g (at t)) * Im (g t))) has_integral
         --lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [sufficient9] by REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; LIFT_NUM], sufficient10;
    (((\x.
           lift
           (Re
           (complex
           (Re (g x) * Re (vector_derivative g (at x)) -
            --Im (g x) * Im (vector_derivative g (at x)),
            Re (g x) * Im (vector_derivative g (at x)) +
            --Im (g x) * Re (vector_derivative g (at x)))))) has_integral
      lift (Re (Cx (&2) * ii * Cx (measure (inside (path_image g))))))
     (interval [vec 0,vec 1]) /\
     ((\x.
           lift
           (Im
           (complex
           (Re (g x) * Re (vector_derivative g (at x)) -
            --Im (g x) * Im (vector_derivative g (at x)),
            Re (g x) * Im (vector_derivative g (at x)) +
            --Im (g x) * Re (vector_derivative g (at x)))))) has_integral
      lift (Im (Cx (&2) * ii * Cx (measure (inside (path_image g))))))
     (interval [vec 0,vec 1])) /\
    ((\x.
          lift
          (Re
          (complex
          (Re (g x) * Re (vector_derivative g (at x)) -
           Im (g x) * Im (vector_derivative g (at x)),
           Re (g x) * Im (vector_derivative g (at x)) +
           Im (g x) * Re (vector_derivative g (at x)))))) has_integral
     lift (Re (Cx (&0))))
    (interval [vec 0,vec 1]) /\
    ((\x.
          lift
          (Im
          (complex
          (Re (g x) * Re (vector_derivative g (at x)) -
           Im (g x) * Im (vector_derivative g (at x)),
           Re (g x) * Im (vector_derivative g (at x)) +
           Im (g x) * Re (vector_derivative g (at x)))))) has_integral
     lift (Im (Cx (&0))))
    (interval [vec 0,vec 1])
    ==> ((\t. lift (Re (vector_derivative g (at t)) * Im (g t))) has_integral
         --lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [sufficient8] by REWRITE_TAC [RE; IM; RE_II; IM_II; RE_CX; IM_CX; IM_MUL_CX; RE_MUL_CX], sufficient9;
    (forall i.
         1 <= i /\ i <= dimindex (:2)
         ==> ((\x.
                   lift
                   ((\x.
                         complex
                         (Re (g x) * Re (vector_derivative g (at x)) -
                          --Im (g x) * Im (vector_derivative g (at x)),
                          Re (g x) * Im (vector_derivative g (at x)) +
                          --Im (g x) * Re (vector_derivative g (at x))))
                    x$
                    i)) has_integral
              lift
              ((Cx (&2) * ii * Cx (measure (inside (path_image g))))$i))
             (interval [vec 0,vec 1])) /\
    (forall i.
         1 <= i /\ i <= dimindex (:2)
         ==> ((\x.
                   lift
                   ((\x.
                         complex
                         (Re (I (g x)) * Re (vector_derivative g (at x)) -
                          Im (I (g x)) * Im (vector_derivative g (at x)),
                          Re (I (g x)) * Im (vector_derivative g (at x)) +
                          Im (I (g x)) * Re (vector_derivative g (at x))))
                    x$
                    i)) has_integral
              lift (Cx (&0)$i))
             (interval [vec 0,vec 1]))
    ==> ((\t. lift (vector_derivative g (at t)$1 * g t$2)) has_integral
         --lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [sufficient7] by REWRITE_TAC [DIMINDEX_2; FORALL_2; GSYM IM_DEF; GSYM RE_DEF; I_DEF], sufficient8;
    ((\x.
          complex
          (Re (g x) * Re (vector_derivative g (at x)) -
           --Im (g x) * Im (vector_derivative g (at x)),
           Re (g x) * Im (vector_derivative g (at x)) +
           --Im (g x) * Re (vector_derivative g (at x)))) has_integral
     Cx (&2) * ii * Cx (measure (inside (path_image g))))
    (interval [vec 0,vec 1]) /\
    ((\x.
          complex
          (Re (I (g x)) * Re (vector_derivative g (at x)) -
           Im (I (g x)) * Im (vector_derivative g (at x)),
           Re (I (g x)) * Im (vector_derivative g (at x)) +
           Im (I (g x)) * Re (vector_derivative g (at x)))) has_integral
     Cx (&0))
    (interval [vec 0,vec 1])
    ==> ((\t. lift (vector_derivative g (at t)$1 * g t$2)) has_integral
         --lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [sufficient6] by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [HAS_INTEGRAL_COMPONENTWISE], hyp, sufficient7;
    ((\x.
          complex
          (Re (cnj (g x)) * Re (vector_derivative g (at x)) -
           Im (cnj (g x)) * Im (vector_derivative g (at x)),
           Re (cnj (g x)) * Im (vector_derivative g (at x)) +
           Im (cnj (g x)) * Re (vector_derivative g (at x)))) has_integral
     Cx (&2) * ii * Cx (measure (inside (path_image g))))
    (interval [vec 0,vec 1]) /\
    ((\x.
          complex
          (Re (I (g x)) * Re (vector_derivative g (at x)) -
           Im (I (g x)) * Im (vector_derivative g (at x)),
           Re (I (g x)) * Im (vector_derivative g (at x)) +
           Im (I (g x)) * Re (vector_derivative g (at x)))) has_integral
     Cx (&0))
    (interval [vec 0,vec 1])
    ==> ((\t. lift (vector_derivative g (at t)$1 * g t$2)) has_integral
         --lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [sufficient5] by REWRITE_TAC [RE_CNJ; IM_CNJ], sufficient6;
    (cnj has_path_integral
     Cx (&2) * ii * Cx (measure (inside (path_image g))))
    g /\
    (I has_path_integral Cx (&0)) g
    ==> ((\t. lift (vector_derivative g (at t)$1 * g t$2)) has_integral
         --lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [sufficient4] by REWRITE_TAC [REWRITE_RULE [complex_mul] HAS_PATH_INTEGRAL], sufficient5;
    (g absolutely_continuous_on interval [vec 0,vec 1] /\
     pathfinish g = pathstart g /\
     (forall z.
          z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1))
     ==> (cnj has_path_integral
          Cx (&2) * ii * Cx (measure (inside (path_image g))))
         g)
    ==> (g absolutely_continuous_on interval [vec 0,vec 1] /\
         pathfinish g = pathstart g /\
         (forall z.
              z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1))
         ==> (I has_path_integral Cx (&0)) g)
    ==> ((\t. lift (vector_derivative g (at t)$1 * g t$2)) has_integral
         --lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [sufficient3] by ASM_REWRITE_TAC [IMP_IMP], hyp, sufficient4;
    (g absolutely_continuous_on interval [vec 0,vec 1] /\
     pathfinish g = pathstart g /\
     (forall z.
          z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1))
     ==> (I has_path_integral Cx (&0)) g)
    ==> ((\t. lift (vector_derivative g (at t)$1 * g t$2)) has_integral
         --lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1]) [sufficient2] by MP_TAC (SPEC `g:real^1->complex` COMPLEX_GREEN_CNJ), hyp, sufficient3;
  qed by MP_TAC (SPEC `g:real^1->complex` COMPLEX_GREEN_I), hyp, sufficient2;
qed by REWRITE_TAC [GSYM HAS_INTEGRAL_INTEGRABLE_INTEGRAL], sufficient;
|miz}));;

(* Orientation-free real area formula: x*dy form.                            *)
(* For wn=+1 uses GREEN_AREA; for wn=-1 derives from componentwise           *)
(* extraction of cnj and I path integrals.                                   *)
let GREEN_AREA_ABS = Miz3_inline.prove
 (`!g:real^1->complex.
        g absolutely_continuous_on interval[vec 0,vec 1] /\
        simple_path g /\ pathfinish g = pathstart g
        ==> (\t. lift(g t $1 * vector_derivative g (at t) $2))
            integrable_on interval[vec 0,vec 1] /\
            norm(integral (interval[vec 0,vec 1])
              (\t. lift(g t $1 * vector_derivative g (at t) $2))) =
            measure(inside(path_image g))`,
  ("@binding:100/green.ml:5003:4:GREEN_AREA_ABS:0", {miz|!(g:real^1->real^2). (g absolutely_continuous_on interval [vec 0,vec 1] /\
simple_path g /\
pathfinish g = pathstart g
==> (\t. lift (g t$1 * vector_derivative g (at t)$2)) integrable_on
    interval [vec 0,vec 1] /\
    norm
    (integral (interval [vec 0,vec 1])
    (\t. lift (g t$1 * vector_derivative g (at t)$2))) =
    measure (inside (path_image g)))
proof
  let g be real^1->real^2;
  assume g absolutely_continuous_on interval [vec 0,vec 1] /\
  simple_path g /\
  pathfinish g = pathstart g [hyp];
  (forall z.
       z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1)) \/
  (forall z.
       z IN inside (path_image g) ==> winding_number (g,z) = --Cx (&1))
  ==> (\t. lift (g t$1 * vector_derivative g (at t)$2)) integrable_on
      interval [vec 0,vec 1] /\
      norm
      (integral (interval [vec 0,vec 1])
      (\t. lift (g t$1 * vector_derivative g (at t)$2))) =
      measure (inside (path_image g)) [second]
  proof
    now [first]
      assume forall z. z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1) [hyp2];
      thus (\t. lift (g t$1 * vector_derivative g (at t)$2)) integrable_on
      interval [vec 0,vec 1] /\
      norm
      (integral (interval [vec 0,vec 1])
      (\t. lift (g t$1 * vector_derivative g (at t)$2))) =
      measure (inside (path_image g))
      proof
        ((\t. lift (g t$1 * vector_derivative g (at t)$2)) has_integral
         lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1])
        ==> (\t. lift (g t$1 * vector_derivative g (at t)$2)) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (g t$1 * vector_derivative g (at t)$2))) =
            measure (inside (path_image g)) [sufficient4]
        proof
          assume ((\t. lift (g t$1 * vector_derivative g (at t)$2)) has_integral
           lift (measure (inside (path_image g))))
          (interval [vec 0,vec 1]) [hyp3];
          thus ((\t. lift (g t$1 * vector_derivative g (at t)$2)) integrable_on
          interval [vec 0,vec 1]) by ASM_MESON_TAC [HAS_INTEGRAL_INTEGRABLE], hyp, hyp2, hyp3;
          thus norm
          (integral (interval [vec 0,vec 1])
          (\t. lift (g t$1 * vector_derivative g (at t)$2))) =
          measure (inside (path_image g))
          proof
            path g [sufficient10] by ASM_MESON_TAC [ABSOLUTELY_CONTINUOUS_IMP_PATH], hyp, hyp2, hyp3;
            compact (path_image g) [sufficient9] by MATCH_MP_TAC COMPACT_PATH_IMAGE, sufficient10;
            measurable (inside (path_image g)) [sufficient8] by MATCH_MP_TAC MEASURABLE_INSIDE, sufficient9;
            &0 <= measure (inside (path_image g)) [sufficient7] by MATCH_MP_TAC MEASURE_POS_LE, sufficient8;
            abs (measure (inside (path_image g))) = measure (inside (path_image g)) [sufficient6] by MATCH_MP_TAC (REAL_ARITH `&0 <= x ==> abs x = x`), sufficient7;
            norm (lift (measure (inside (path_image g)))) =
            measure (inside (path_image g)) [sufficient5] by REWRITE_TAC [NORM_LIFT], sufficient6;
          qed by FIRST_ASSUM ((o) SUBST1_TAC (MATCH_MP INTEGRAL_UNIQUE)), hyp, hyp2, hyp3, sufficient5;
        end;
        (\t. lift (g t$1 * vector_derivative g (at t)$2)) integrable_on
        interval [vec 0,vec 1] /\
        integral (interval [vec 0,vec 1])
        (\t. lift (g t$1 * vector_derivative g (at t)$2)) =
        lift (measure (inside (path_image g)))
        ==> (\t. lift (g t$1 * vector_derivative g (at t)$2)) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (g t$1 * vector_derivative g (at t)$2))) =
            measure (inside (path_image g)) [sufficient3] by REWRITE_TAC [GSYM HAS_INTEGRAL_INTEGRABLE_INTEGRAL], sufficient4;
        (g absolutely_continuous_on interval [vec 0,vec 1] /\
         pathfinish g = pathstart g /\
         (forall z.
              z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1))
         ==> (\t. lift (g t$1 * vector_derivative g (at t)$2)) integrable_on
             interval [vec 0,vec 1] /\
             integral (interval [vec 0,vec 1])
             (\t. lift (g t$1 * vector_derivative g (at t)$2)) =
             lift (measure (inside (path_image g))))
        ==> (\t. lift (g t$1 * vector_derivative g (at t)$2)) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (g t$1 * vector_derivative g (at t)$2))) =
            measure (inside (path_image g)) [sufficient2] by ASM_REWRITE_TAC [], hyp, hyp2, sufficient3;
      qed by MP_TAC (SPEC `g:real^1->complex` GREEN_AREA), hyp, hyp2, sufficient2;
    end;
    now [second2]
      assume forall z.
          z IN inside (path_image g) ==> winding_number (g,z) = --Cx (&1) [hyp4];
      thus (\t. lift (g t$1 * vector_derivative g (at t)$2)) integrable_on
      interval [vec 0,vec 1] /\
      norm
      (integral (interval [vec 0,vec 1])
      (\t. lift (g t$1 * vector_derivative g (at t)$2))) =
      measure (inside (path_image g))
      proof
        measurable (inside (path_image g)) [fact]
        proof
          path g [sufficient39] by ASM_MESON_TAC [ABSOLUTELY_CONTINUOUS_IMP_PATH], hyp, hyp4;
          compact (path_image g) [sufficient38] by MATCH_MP_TAC COMPACT_PATH_IMAGE, sufficient39;
        qed by MATCH_MP_TAC MEASURABLE_INSIDE, sufficient38;
        (cnj has_path_integral
         Cx (&2) * ii * --Cx (measure (inside (path_image g))))
        g [fact2]
        proof
          cnj path_integrable_on g /\
          path_integral g cnj =
          Cx (&2) *
          ii *
          integral (inside (path_image g)) (\z. winding_number (g,z))
          ==> cnj path_integrable_on g /\
              path_integral g cnj =
              Cx (&2) * ii * --Cx (measure (inside (path_image g))) [sufficient31]
          proof
            assume cnj path_integrable_on g /\
            path_integral g cnj =
            Cx (&2) *
            ii *
            integral (inside (path_image g)) (\z. winding_number (g,z)) [hyp7];
            thus cnj path_integrable_on g by ASM_REWRITE_TAC [], hyp, hyp4, fact, hyp7;
            thus path_integral g cnj =
            Cx (&2) * ii * --Cx (measure (inside (path_image g)))
            proof
              forall x.
                  x IN inside (path_image g)
                  ==> (\z. winding_number (g,z)) x = (\z. --Cx (&1)) x [first4] by ASM_SIMP_TAC [], hyp, hyp4, fact, hyp7;
              integral (inside (path_image g)) (\z. winding_number (g,z)) =
              integral (inside (path_image g)) (\z. --Cx (&1))
              ==> integral (inside (path_image g)) (\z. winding_number (g,z)) =
                  --Cx (measure (inside (path_image g))) [second5]
              proof
                Cx (measure (inside (path_image g))) * --Cx (&1) =
                --Cx (measure (inside (path_image g))) [sufficient37] by (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN REWRITE_TAC [COMPLEX_MUL_LNEG; COMPLEX_MUL_LID]), hyp, hyp4, fact, hyp7;
                measure (inside (path_image g)) % --Cx (&1) =
                --Cx (measure (inside (path_image g))) [sufficient36] by REWRITE_TAC [COMPLEX_CMUL], sufficient37;
                integral (inside (path_image g)) (\z. --Cx (&1)) =
                --Cx (measure (inside (path_image g))) [sufficient35] by ASM_SIMP_TAC [INTEGRAL_CONST_GEN], hyp, hyp4, fact, hyp7, sufficient36;
              qed by DISCH_THEN SUBST1_TAC, hyp, hyp4, fact, hyp7, sufficient35;
              ((forall x.
                    x IN inside (path_image g)
                    ==> (\z. winding_number (g,z)) x = (\z. --Cx (&1)) x)
               ==> integral (inside (path_image g)) (\z. winding_number (g,z)) =
                   integral (inside (path_image g)) (\z. --Cx (&1)))
              ==> integral (inside (path_image g)) (\z. winding_number (g,z)) =
                  --Cx (measure (inside (path_image g))) [sufficient34] by ANTS_TAC, hyp, hyp4, fact, hyp7, first4, second5;
              integral (inside (path_image g)) (\z. winding_number (g,z)) =
              --Cx (measure (inside (path_image g))) [sufficient33] by MP_TAC
                (ISPECL
                   [`\z:complex. winding_number(g:real^1->complex,z)`;
                   `\z:complex. --Cx(&1)`;
                   `inside(path_image(g:real^1->complex))`] INTEGRAL_EQ), hyp, hyp4, fact, hyp7, sufficient34;
              Cx (&2) *
              ii *
              integral (inside (path_image g)) (\z. winding_number (g,z)) =
              Cx (&2) * ii * --Cx (measure (inside (path_image g))) [sufficient32] by REPLICATE_TAC 2 AP_TERM_TAC, hyp, hyp4, fact, hyp7, sufficient33;
            qed by ASM_REWRITE_TAC [], hyp, hyp4, fact, hyp7, sufficient32;
          end;
          (g absolutely_continuous_on interval [vec 0,vec 1] /\
           pathfinish g = pathstart g
           ==> cnj path_integrable_on g /\
               path_integral g cnj =
               Cx (&2) *
               ii *
               integral (inside (path_image g)) (\z. winding_number (g,z)))
          ==> cnj path_integrable_on g /\
              path_integral g cnj =
              Cx (&2) * ii * --Cx (measure (inside (path_image g))) [sufficient30] by ASM_REWRITE_TAC [], hyp, hyp4, fact, sufficient31;
          cnj path_integrable_on g /\
          path_integral g cnj =
          Cx (&2) * ii * --Cx (measure (inside (path_image g))) [sufficient29] by MP_TAC (SPEC `g:real^1->complex` HAS_PATH_INTEGRAL_CNJ), hyp, hyp4, fact, sufficient30;
        qed by REWRITE_TAC [HAS_PATH_INTEGRAL_INTEGRABLE_INTEGRAL], sufficient29;
        (I has_path_integral Cx (&0)) g [fact3]
        proof
          g absolutely_continuous_on interval [vec 0,vec 1] /\
          pathfinish g = pathstart g [sufficient28] by ASM_REWRITE_TAC [], hyp, hyp4, fact, fact2;
        qed by MATCH_MP_TAC HAS_PATH_INTEGRAL_I_CLOSED, sufficient28;
        now [sufficient21]
          assume ((\x.
                lift
                (Re (g x) * Im (vector_derivative g (at x)) +
                 Im (g x) * Re (vector_derivative g (at x)))) has_integral
           vec 0)
          (interval [vec 0,vec 1]) [hyp5];
          assume ((\x.
                lift
                (Re (g x) * Im (vector_derivative g (at x)) +
                 --(Im (g x) * Re (vector_derivative g (at x))))) has_integral
           lift (&2 * --measure (inside (path_image g))))
          (interval [vec 0,vec 1]) [hyp6];
          thus (\t. lift (Re (g t) * Im (vector_derivative g (at t)))) integrable_on
          interval [vec 0,vec 1] /\
          norm
          (integral (interval [vec 0,vec 1])
          (\t. lift (Re (g t) * Im (vector_derivative g (at t))))) =
          measure (inside (path_image g))
          proof
            ((\t. lift (Re (g t) * Im (vector_derivative g (at t)))) has_integral
             --lift (measure (inside (path_image g))))
            (interval [vec 0,vec 1]) [fact4]
            proof
              forall t.
                  lift (Re (g t) * Im (vector_derivative g (at t))) =
                  inv (&2) %
                  (lift
                   (Re (g t) * Im (vector_derivative g (at t)) +
                    --(Im (g t) * Re (vector_derivative g (at t)))) +
                   lift
                   (Re (g t) * Im (vector_derivative g (at t)) +
                    Im (g t) * Re (vector_derivative g (at t)))) [first2]
              proof
                let t be real^1;
                lift (Re (g t) * Im (vector_derivative g (at t))) =
                lift
                (inv (&2) *
                 ((Re (g t) * Im (vector_derivative g (at t)) +
                   --(Im (g t) * Re (vector_derivative g (at t)))) +
                  Re (g t) * Im (vector_derivative g (at t)) +
                  Im (g t) * Re (vector_derivative g (at t)))) [sufficient25] by (AP_TERM_TAC THEN REAL_ARITH_TAC), hyp, hyp4, fact, hyp5, hyp6;
              qed by REWRITE_TAC [GSYM LIFT_ADD; GSYM LIFT_CMUL], sufficient25;
              ((\t.
                    inv (&2) %
                    (lift
                     (Re (g t) * Im (vector_derivative g (at t)) +
                      --(Im (g t) * Re (vector_derivative g (at t)))) +
                     lift
                     (Re (g t) * Im (vector_derivative g (at t)) +
                      Im (g t) * Re (vector_derivative g (at t))))) has_integral
               --lift (measure (inside (path_image g))))
              (interval [vec 0,vec 1]) [second3]
              proof
                --lift (measure (inside (path_image g))) =
                inv (&2) % (lift (&2 * --measure (inside (path_image g))) + vec 0) [first3] by (REWRITE_TAC [VECTOR_ADD_RID; GSYM LIFT_CMUL; GSYM LIFT_NEG; LIFT_EQ] THEN REAL_ARITH_TAC), hyp, hyp4, fact, hyp5, hyp6;
                ((\t.
                      inv (&2) %
                      (lift
                       (Re (g t) * Im (vector_derivative g (at t)) +
                        --(Im (g t) * Re (vector_derivative g (at t)))) +
                       lift
                       (Re (g t) * Im (vector_derivative g (at t)) +
                        Im (g t) * Re (vector_derivative g (at t))))) has_integral
                 inv (&2) % (lift (&2 * --measure (inside (path_image g))) + vec 0))
                (interval [vec 0,vec 1]) [second4]
                proof
                  ((\t.
                        lift
                        (Re (g t) * Im (vector_derivative g (at t)) +
                         --(Im (g t) * Re (vector_derivative g (at t))))) has_integral
                   lift (&2 * --measure (inside (path_image g))))
                  (interval [vec 0,vec 1]) /\
                  ((\t.
                        lift
                        (Re (g t) * Im (vector_derivative g (at t)) +
                         Im (g t) * Re (vector_derivative g (at t)))) has_integral
                   vec 0)
                  (interval [vec 0,vec 1]) [sufficient27]
                  proof
                    thus ((\t.
                          lift
                          (Re (g t) * Im (vector_derivative g (at t)) +
                           --(Im (g t) * Re (vector_derivative g (at t))))) has_integral
                     lift (&2 * --measure (inside (path_image g))))
                    (interval [vec 0,vec 1]) by FIRST_ASSUM ACCEPT_TAC, hyp, hyp4, fact, hyp5, hyp6;
                    thus ((\t.
                          lift
                          (Re (g t) * Im (vector_derivative g (at t)) +
                           Im (g t) * Re (vector_derivative g (at t)))) has_integral
                     vec 0)
                    (interval [vec 0,vec 1]) by FIRST_ASSUM ACCEPT_TAC, hyp, hyp4, fact, hyp5, hyp6;
                  end;
                  ((\t.
                        lift
                        (Re (g t) * Im (vector_derivative g (at t)) +
                         --(Im (g t) * Re (vector_derivative g (at t)))) +
                        lift
                        (Re (g t) * Im (vector_derivative g (at t)) +
                         Im (g t) * Re (vector_derivative g (at t)))) has_integral
                   lift (&2 * --measure (inside (path_image g))) + vec 0)
                  (interval [vec 0,vec 1]) [sufficient26] by MATCH_MP_TAC HAS_INTEGRAL_ADD, sufficient27;
                qed by MATCH_MP_TAC HAS_INTEGRAL_CMUL, sufficient26;
              qed by SUBGOAL_THEN
                `--lift(measure(inside(path_image(g:real^1->complex)))) =
                     inv(&2) % (lift (&2 * --measure(inside(path_image g))) +
                                (vec 0:real^1))`
                SUBST1_TAC, hyp, hyp4, fact, hyp5, hyp6, first3, second4;
            qed by SUBGOAL_THEN
              `!t:real^1. lift(Re (g t) * Im (vector_derivative g (at t))) =
                   inv(&2) %
                     (lift (Re (g t) * Im (vector_derivative g (at t)) +
                              --(Im (g t) * Re (vector_derivative g (at t)))) +
                      lift (Re (g t) * Im (vector_derivative g (at t)) +
                              Im (g t) * Re (vector_derivative g (at t))))`
              (fun th -> REWRITE_TAC [th]), hyp, hyp4, fact, hyp5, hyp6, first2, second3;
            thus ((\t. lift (Re (g t) * Im (vector_derivative g (at t)))) integrable_on
            interval [vec 0,vec 1]) by ASM_MESON_TAC [HAS_INTEGRAL_INTEGRABLE], hyp, hyp4, fact, hyp5, hyp6, fact4;
            thus norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (Re (g t) * Im (vector_derivative g (at t))))) =
            measure (inside (path_image g))
            proof
              &0 <= measure (inside (path_image g)) [sufficient24] by MATCH_MP_TAC MEASURE_POS_LE, fact;
              abs (measure (inside (path_image g))) = measure (inside (path_image g)) [sufficient23] by MATCH_MP_TAC (REAL_ARITH `&0 <= x ==> abs x = x`), sufficient24;
              norm (--lift (measure (inside (path_image g)))) =
              measure (inside (path_image g)) [sufficient22] by REWRITE_TAC [NORM_NEG; NORM_LIFT], sufficient23;
            qed by FIRST_ASSUM ((o) SUBST1_TAC (MATCH_MP INTEGRAL_UNIQUE)), hyp, hyp4, fact, hyp5, hyp6, fact4, sufficient22;
          end;
        end;
        (((\x.
               lift
               (Re (g x) * Re (vector_derivative g (at x)) -
                Im (g x) * Im (vector_derivative g (at x)))) has_integral
          vec 0)
         (interval [vec 0,vec 1]) /\
         ((\x.
               lift
               (Re (g x) * Im (vector_derivative g (at x)) +
                Im (g x) * Re (vector_derivative g (at x)))) has_integral
          vec 0)
         (interval [vec 0,vec 1])) /\
        ((\x.
              lift
              (Re (g x) * Re (vector_derivative g (at x)) -
               --(Im (g x) * Im (vector_derivative g (at x))))) has_integral
         vec 0)
        (interval [vec 0,vec 1]) /\
        ((\x.
              lift
              (Re (g x) * Im (vector_derivative g (at x)) +
               --(Im (g x) * Re (vector_derivative g (at x))))) has_integral
         lift (&2 * --measure (inside (path_image g))))
        (interval [vec 0,vec 1])
        ==> (\t. lift (Re (g t) * Im (vector_derivative g (at t)))) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (Re (g t) * Im (vector_derivative g (at t))))) =
            measure (inside (path_image g)) [sufficient20] by exec_tactic "DISCH_THEN\n  (fun th ->\n     let c1 = CONJUNCT1 th\n     and c2 = CONJUNCT2 th in\n     let b = CONJUNCT2 c1\n     and d = CONJUNCT2 c2 in then_ (ASSUME_TAC b) (ASSUME_TAC d))", hyp, hyp4, fact, sufficient21;
        (((\x.
               lift
               (Re (g x) * Re (vector_derivative g (at x)) -
                Im (g x) * Im (vector_derivative g (at x)))) has_integral
          vec 0)
         (interval [vec 0,vec 1]) /\
         ((\x.
               lift
               (Re (g x) * Im (vector_derivative g (at x)) +
                Im (g x) * Re (vector_derivative g (at x)))) has_integral
          vec 0)
         (interval [vec 0,vec 1])) /\
        ((\x.
              lift
              (Re (g x) * Re (vector_derivative g (at x)) -
               --(Im (g x) * Im (vector_derivative g (at x))))) has_integral
         vec 0)
        (interval [vec 0,vec 1]) /\
        ((\x.
              lift
              (Re (g x) * Im (vector_derivative g (at x)) +
               --(Im (g x) * Re (vector_derivative g (at x))))) has_integral
         lift (&2 * --(&1 * measure (inside (path_image g)))))
        (interval [vec 0,vec 1])
        ==> (\t. lift (Re (g t) * Im (vector_derivative g (at t)))) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (Re (g t) * Im (vector_derivative g (at t))))) =
            measure (inside (path_image g)) [sufficient19] by REWRITE_TAC [REAL_MUL_LID; COMPLEX_VEC_0; LIFT_NEG], sufficient20;
        (((\x.
               lift
               (Re (g x) * Re (vector_derivative g (at x)) -
                Im (g x) * Im (vector_derivative g (at x)))) has_integral
          lift (&0))
         (interval [vec 0,vec 1]) /\
         ((\x.
               lift
               (Re (g x) * Im (vector_derivative g (at x)) +
                Im (g x) * Re (vector_derivative g (at x)))) has_integral
          lift (&0))
         (interval [vec 0,vec 1])) /\
        ((\x.
              lift
              (Re (g x) * Re (vector_derivative g (at x)) -
               --Im (g x) * Im (vector_derivative g (at x)))) has_integral
         lift (&2 * --(&0 * measure (inside (path_image g)))))
        (interval [vec 0,vec 1]) /\
        ((\x.
              lift
              (Re (g x) * Im (vector_derivative g (at x)) +
               --Im (g x) * Re (vector_derivative g (at x)))) has_integral
         lift (&2 * --(&1 * measure (inside (path_image g)))))
        (interval [vec 0,vec 1])
        ==> (\t. lift (Re (g t) * Im (vector_derivative g (at t)))) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (Re (g t) * Im (vector_derivative g (at t))))) =
            measure (inside (path_image g)) [sufficient18] by REWRITE_TAC
          [REAL_MUL_LZERO; REAL_MUL_RZERO; LIFT_NUM; REAL_NEG_0; REAL_MUL_LNEG], sufficient19;
        (((\x.
               lift
               (Re
               (complex
               (Re (g x) * Re (vector_derivative g (at x)) -
                Im (g x) * Im (vector_derivative g (at x)),
                Re (g x) * Im (vector_derivative g (at x)) +
                Im (g x) * Re (vector_derivative g (at x)))))) has_integral
          lift (Re (Cx (&0))))
         (interval [vec 0,vec 1]) /\
         ((\x.
               lift
               (Im
               (complex
               (Re (g x) * Re (vector_derivative g (at x)) -
                Im (g x) * Im (vector_derivative g (at x)),
                Re (g x) * Im (vector_derivative g (at x)) +
                Im (g x) * Re (vector_derivative g (at x)))))) has_integral
          lift (Im (Cx (&0))))
         (interval [vec 0,vec 1])) /\
        ((\x.
              lift
              (Re
              (complex
              (Re (g x) * Re (vector_derivative g (at x)) -
               --Im (g x) * Im (vector_derivative g (at x)),
               Re (g x) * Im (vector_derivative g (at x)) +
               --Im (g x) * Re (vector_derivative g (at x)))))) has_integral
         lift (Re (Cx (&2) * ii * --Cx (measure (inside (path_image g))))))
        (interval [vec 0,vec 1]) /\
        ((\x.
              lift
              (Im
              (complex
              (Re (g x) * Re (vector_derivative g (at x)) -
               --Im (g x) * Im (vector_derivative g (at x)),
               Re (g x) * Im (vector_derivative g (at x)) +
               --Im (g x) * Re (vector_derivative g (at x)))))) has_integral
         lift (Im (Cx (&2) * ii * --Cx (measure (inside (path_image g))))))
        (interval [vec 0,vec 1])
        ==> (\t. lift (Re (g t) * Im (vector_derivative g (at t)))) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (Re (g t) * Im (vector_derivative g (at t))))) =
            measure (inside (path_image g)) [sufficient17] by REWRITE_TAC
          [RE;
          IM;
          RE_II;
          IM_II;
          RE_CX;
          IM_CX;
          IM_MUL_CX;
          RE_MUL_CX;
          RE_NEG;
          IM_NEG;
          COMPLEX_MUL_RNEG], sufficient18;
        (forall i.
             1 <= i /\ i <= dimindex (:2)
             ==> ((\x.
                       lift
                       ((\x.
                             complex
                             (Re (I (g x)) * Re (vector_derivative g (at x)) -
                              Im (I (g x)) * Im (vector_derivative g (at x)),
                              Re (I (g x)) * Im (vector_derivative g (at x)) +
                              Im (I (g x)) * Re (vector_derivative g (at x))))
                        x$
                        i)) has_integral
                  lift (Cx (&0)$i))
                 (interval [vec 0,vec 1])) /\
        (forall i.
             1 <= i /\ i <= dimindex (:2)
             ==> ((\x.
                       lift
                       ((\x.
                             complex
                             (Re (g x) * Re (vector_derivative g (at x)) -
                              --Im (g x) * Im (vector_derivative g (at x)),
                              Re (g x) * Im (vector_derivative g (at x)) +
                              --Im (g x) * Re (vector_derivative g (at x))))
                        x$
                        i)) has_integral
                  lift
                  ((Cx (&2) * ii * --Cx (measure (inside (path_image g))))$i))
                 (interval [vec 0,vec 1]))
        ==> (\t. lift (g t$1 * vector_derivative g (at t)$2)) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (g t$1 * vector_derivative g (at t)$2))) =
            measure (inside (path_image g)) [sufficient16] by REWRITE_TAC [DIMINDEX_2; FORALL_2; GSYM IM_DEF; GSYM RE_DEF; I_DEF], sufficient17;
        ((\x.
              complex
              (Re (I (g x)) * Re (vector_derivative g (at x)) -
               Im (I (g x)) * Im (vector_derivative g (at x)),
               Re (I (g x)) * Im (vector_derivative g (at x)) +
               Im (I (g x)) * Re (vector_derivative g (at x)))) has_integral
         Cx (&0))
        (interval [vec 0,vec 1]) /\
        ((\x.
              complex
              (Re (g x) * Re (vector_derivative g (at x)) -
               --Im (g x) * Im (vector_derivative g (at x)),
               Re (g x) * Im (vector_derivative g (at x)) +
               --Im (g x) * Re (vector_derivative g (at x)))) has_integral
         Cx (&2) * ii * --Cx (measure (inside (path_image g))))
        (interval [vec 0,vec 1])
        ==> (\t. lift (g t$1 * vector_derivative g (at t)$2)) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (g t$1 * vector_derivative g (at t)$2))) =
            measure (inside (path_image g)) [sufficient15] by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [HAS_INTEGRAL_COMPONENTWISE], hyp, hyp4, fact, sufficient16;
        ((\x.
              complex
              (Re (I (g x)) * Re (vector_derivative g (at x)) -
               Im (I (g x)) * Im (vector_derivative g (at x)),
               Re (I (g x)) * Im (vector_derivative g (at x)) +
               Im (I (g x)) * Re (vector_derivative g (at x)))) has_integral
         Cx (&0))
        (interval [vec 0,vec 1]) /\
        ((\x.
              complex
              (Re (cnj (g x)) * Re (vector_derivative g (at x)) -
               Im (cnj (g x)) * Im (vector_derivative g (at x)),
               Re (cnj (g x)) * Im (vector_derivative g (at x)) +
               Im (cnj (g x)) * Re (vector_derivative g (at x)))) has_integral
         Cx (&2) * ii * --Cx (measure (inside (path_image g))))
        (interval [vec 0,vec 1])
        ==> (\t. lift (g t$1 * vector_derivative g (at t)$2)) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (g t$1 * vector_derivative g (at t)$2))) =
            measure (inside (path_image g)) [sufficient14] by REWRITE_TAC [RE_CNJ; IM_CNJ], sufficient15;
        (I has_path_integral Cx (&0)) g /\
        (cnj has_path_integral
         Cx (&2) * ii * --Cx (measure (inside (path_image g))))
        g
        ==> (\t. lift (g t$1 * vector_derivative g (at t)$2)) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (g t$1 * vector_derivative g (at t)$2))) =
            measure (inside (path_image g)) [sufficient13] by REWRITE_TAC [REWRITE_RULE [complex_mul] HAS_PATH_INTEGRAL], sufficient14;
        (I has_path_integral Cx (&0)) g
        ==> (cnj has_path_integral
             Cx (&2) * ii * --Cx (measure (inside (path_image g))))
            g
        ==> (\t. lift (g t$1 * vector_derivative g (at t)$2)) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (g t$1 * vector_derivative g (at t)$2))) =
            measure (inside (path_image g)) [sufficient12] by REWRITE_TAC [IMP_IMP], sufficient13;
        (cnj has_path_integral
         Cx (&2) * ii * --Cx (measure (inside (path_image g))))
        g
        ==> (\t. lift (g t$1 * vector_derivative g (at t)$2)) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (g t$1 * vector_derivative g (at t)$2))) =
            measure (inside (path_image g)) [sufficient11] by MATCH_MP_TAC, sufficient12, fact3;
      qed by MATCH_MP_TAC, sufficient11, fact2;
    end;
  qed by DISCH_THEN DISJ_CASES_TAC, hyp, first, second2;
  (simple_path g
   ==> (forall z.
            z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1)) \/
       (forall z.
            z IN inside (path_image g)
            ==> winding_number (g,z) = --Cx (&1)))
  ==> (\t. lift (g t$1 * vector_derivative g (at t)$2)) integrable_on
      interval [vec 0,vec 1] /\
      norm
      (integral (interval [vec 0,vec 1])
      (\t. lift (g t$1 * vector_derivative g (at t)$2))) =
      measure (inside (path_image g)) [sufficient] by ANTS_TAC, hyp, second;
qed by MP_TAC
  (ISPEC `g:real^1->complex`
     SIMPLE_CLOSED_PATH_WINDING_NUMBER_INSIDE), hyp, sufficient;
|miz}));;

(* Orientation-free real area formula: y*dx form.                            *)
let GREEN_AREA_ABS_ALT = Miz3_inline.prove
 (`!g:real^1->complex.
        g absolutely_continuous_on interval[vec 0,vec 1] /\
        simple_path g /\ pathfinish g = pathstart g
        ==> (\t. lift(vector_derivative g (at t) $1 * g t $2))
            integrable_on interval[vec 0,vec 1] /\
            norm(integral (interval[vec 0,vec 1])
              (\t. lift(vector_derivative g (at t) $1 * g t $2))) =
            measure(inside(path_image g))`,
  ("@binding:100/green.ml:5117:4:GREEN_AREA_ABS_ALT:0", {miz|!(g:real^1->real^2). (g absolutely_continuous_on interval [vec 0,vec 1] /\
simple_path g /\
pathfinish g = pathstart g
==> (\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
    interval [vec 0,vec 1] /\
    norm
    (integral (interval [vec 0,vec 1])
    (\t. lift (vector_derivative g (at t)$1 * g t$2))) =
    measure (inside (path_image g)))
proof
  let g be real^1->real^2;
  assume g absolutely_continuous_on interval [vec 0,vec 1] /\
  simple_path g /\
  pathfinish g = pathstart g [hyp];
  (forall z.
       z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1)) \/
  (forall z.
       z IN inside (path_image g) ==> winding_number (g,z) = --Cx (&1))
  ==> (\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
      interval [vec 0,vec 1] /\
      norm
      (integral (interval [vec 0,vec 1])
      (\t. lift (vector_derivative g (at t)$1 * g t$2))) =
      measure (inside (path_image g)) [second]
  proof
    now [first]
      assume forall z. z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1) [hyp2];
      thus (\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
      interval [vec 0,vec 1] /\
      norm
      (integral (interval [vec 0,vec 1])
      (\t. lift (vector_derivative g (at t)$1 * g t$2))) =
      measure (inside (path_image g))
      proof
        ((\t. lift (vector_derivative g (at t)$1 * g t$2)) has_integral
         --lift (measure (inside (path_image g))))
        (interval [vec 0,vec 1])
        ==> (\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (vector_derivative g (at t)$1 * g t$2))) =
            measure (inside (path_image g)) [sufficient4]
        proof
          assume ((\t. lift (vector_derivative g (at t)$1 * g t$2)) has_integral
           --lift (measure (inside (path_image g))))
          (interval [vec 0,vec 1]) [hyp3];
          thus ((\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
          interval [vec 0,vec 1]) by ASM_MESON_TAC [HAS_INTEGRAL_INTEGRABLE], hyp, hyp2, hyp3;
          thus norm
          (integral (interval [vec 0,vec 1])
          (\t. lift (vector_derivative g (at t)$1 * g t$2))) =
          measure (inside (path_image g))
          proof
            path g [sufficient10] by ASM_MESON_TAC [ABSOLUTELY_CONTINUOUS_IMP_PATH], hyp, hyp2, hyp3;
            compact (path_image g) [sufficient9] by MATCH_MP_TAC COMPACT_PATH_IMAGE, sufficient10;
            measurable (inside (path_image g)) [sufficient8] by MATCH_MP_TAC MEASURABLE_INSIDE, sufficient9;
            &0 <= measure (inside (path_image g)) [sufficient7] by MATCH_MP_TAC MEASURE_POS_LE, sufficient8;
            abs (measure (inside (path_image g))) = measure (inside (path_image g)) [sufficient6] by MATCH_MP_TAC (REAL_ARITH `&0 <= x ==> abs x = x`), sufficient7;
            norm (--lift (measure (inside (path_image g)))) =
            measure (inside (path_image g)) [sufficient5] by REWRITE_TAC [NORM_NEG; NORM_LIFT], sufficient6;
          qed by FIRST_ASSUM ((o) SUBST1_TAC (MATCH_MP INTEGRAL_UNIQUE)), hyp, hyp2, hyp3, sufficient5;
        end;
        (\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
        interval [vec 0,vec 1] /\
        integral (interval [vec 0,vec 1])
        (\t. lift (vector_derivative g (at t)$1 * g t$2)) =
        --lift (measure (inside (path_image g)))
        ==> (\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (vector_derivative g (at t)$1 * g t$2))) =
            measure (inside (path_image g)) [sufficient3] by REWRITE_TAC [GSYM HAS_INTEGRAL_INTEGRABLE_INTEGRAL], sufficient4;
        (g absolutely_continuous_on interval [vec 0,vec 1] /\
         pathfinish g = pathstart g /\
         (forall z.
              z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1))
         ==> (\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
             interval [vec 0,vec 1] /\
             integral (interval [vec 0,vec 1])
             (\t. lift (vector_derivative g (at t)$1 * g t$2)) =
             --lift (measure (inside (path_image g))))
        ==> (\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (vector_derivative g (at t)$1 * g t$2))) =
            measure (inside (path_image g)) [sufficient2] by ASM_REWRITE_TAC [], hyp, hyp2, sufficient3;
      qed by MP_TAC (SPEC `g:real^1->complex` GREEN_AREA_ALT), hyp, hyp2, sufficient2;
    end;
    now [second2]
      assume forall z.
          z IN inside (path_image g) ==> winding_number (g,z) = --Cx (&1) [hyp4];
      thus (\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
      interval [vec 0,vec 1] /\
      norm
      (integral (interval [vec 0,vec 1])
      (\t. lift (vector_derivative g (at t)$1 * g t$2))) =
      measure (inside (path_image g))
      proof
        measurable (inside (path_image g)) [fact]
        proof
          path g [sufficient39] by ASM_MESON_TAC [ABSOLUTELY_CONTINUOUS_IMP_PATH], hyp, hyp4;
          compact (path_image g) [sufficient38] by MATCH_MP_TAC COMPACT_PATH_IMAGE, sufficient39;
        qed by MATCH_MP_TAC MEASURABLE_INSIDE, sufficient38;
        (cnj has_path_integral
         Cx (&2) * ii * --Cx (measure (inside (path_image g))))
        g [fact2]
        proof
          cnj path_integrable_on g /\
          path_integral g cnj =
          Cx (&2) *
          ii *
          integral (inside (path_image g)) (\z. winding_number (g,z))
          ==> cnj path_integrable_on g /\
              path_integral g cnj =
              Cx (&2) * ii * --Cx (measure (inside (path_image g))) [sufficient31]
          proof
            assume cnj path_integrable_on g /\
            path_integral g cnj =
            Cx (&2) *
            ii *
            integral (inside (path_image g)) (\z. winding_number (g,z)) [hyp7];
            thus cnj path_integrable_on g by ASM_REWRITE_TAC [], hyp, hyp4, fact, hyp7;
            thus path_integral g cnj =
            Cx (&2) * ii * --Cx (measure (inside (path_image g)))
            proof
              forall x.
                  x IN inside (path_image g)
                  ==> (\z. winding_number (g,z)) x = (\z. --Cx (&1)) x [first4] by ASM_SIMP_TAC [], hyp, hyp4, fact, hyp7;
              integral (inside (path_image g)) (\z. winding_number (g,z)) =
              integral (inside (path_image g)) (\z. --Cx (&1))
              ==> integral (inside (path_image g)) (\z. winding_number (g,z)) =
                  --Cx (measure (inside (path_image g))) [second5]
              proof
                Cx (measure (inside (path_image g))) * --Cx (&1) =
                --Cx (measure (inside (path_image g))) [sufficient37] by (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN REWRITE_TAC [COMPLEX_MUL_LNEG; COMPLEX_MUL_LID]), hyp, hyp4, fact, hyp7;
                measure (inside (path_image g)) % --Cx (&1) =
                --Cx (measure (inside (path_image g))) [sufficient36] by REWRITE_TAC [COMPLEX_CMUL], sufficient37;
                integral (inside (path_image g)) (\z. --Cx (&1)) =
                --Cx (measure (inside (path_image g))) [sufficient35] by ASM_SIMP_TAC [INTEGRAL_CONST_GEN], hyp, hyp4, fact, hyp7, sufficient36;
              qed by DISCH_THEN SUBST1_TAC, hyp, hyp4, fact, hyp7, sufficient35;
              ((forall x.
                    x IN inside (path_image g)
                    ==> (\z. winding_number (g,z)) x = (\z. --Cx (&1)) x)
               ==> integral (inside (path_image g)) (\z. winding_number (g,z)) =
                   integral (inside (path_image g)) (\z. --Cx (&1)))
              ==> integral (inside (path_image g)) (\z. winding_number (g,z)) =
                  --Cx (measure (inside (path_image g))) [sufficient34] by ANTS_TAC, hyp, hyp4, fact, hyp7, first4, second5;
              integral (inside (path_image g)) (\z. winding_number (g,z)) =
              --Cx (measure (inside (path_image g))) [sufficient33] by MP_TAC
                (ISPECL
                   [`\z:complex. winding_number(g:real^1->complex,z)`;
                   `\z:complex. --Cx(&1)`;
                   `inside(path_image(g:real^1->complex))`] INTEGRAL_EQ), hyp, hyp4, fact, hyp7, sufficient34;
              Cx (&2) *
              ii *
              integral (inside (path_image g)) (\z. winding_number (g,z)) =
              Cx (&2) * ii * --Cx (measure (inside (path_image g))) [sufficient32] by REPLICATE_TAC 2 AP_TERM_TAC, hyp, hyp4, fact, hyp7, sufficient33;
            qed by ASM_REWRITE_TAC [], hyp, hyp4, fact, hyp7, sufficient32;
          end;
          (g absolutely_continuous_on interval [vec 0,vec 1] /\
           pathfinish g = pathstart g
           ==> cnj path_integrable_on g /\
               path_integral g cnj =
               Cx (&2) *
               ii *
               integral (inside (path_image g)) (\z. winding_number (g,z)))
          ==> cnj path_integrable_on g /\
              path_integral g cnj =
              Cx (&2) * ii * --Cx (measure (inside (path_image g))) [sufficient30] by ASM_REWRITE_TAC [], hyp, hyp4, fact, sufficient31;
          cnj path_integrable_on g /\
          path_integral g cnj =
          Cx (&2) * ii * --Cx (measure (inside (path_image g))) [sufficient29] by MP_TAC (SPEC `g:real^1->complex` HAS_PATH_INTEGRAL_CNJ), hyp, hyp4, fact, sufficient30;
        qed by REWRITE_TAC [HAS_PATH_INTEGRAL_INTEGRABLE_INTEGRAL], sufficient29;
        (I has_path_integral Cx (&0)) g [fact3]
        proof
          g absolutely_continuous_on interval [vec 0,vec 1] /\
          pathfinish g = pathstart g [sufficient28] by ASM_REWRITE_TAC [], hyp, hyp4, fact, fact2;
        qed by MATCH_MP_TAC HAS_PATH_INTEGRAL_I_CLOSED, sufficient28;
        now [sufficient21]
          assume ((\x.
                lift
                (Re (g x) * Im (vector_derivative g (at x)) +
                 Im (g x) * Re (vector_derivative g (at x)))) has_integral
           vec 0)
          (interval [vec 0,vec 1]) [hyp5];
          assume ((\x.
                lift
                (Re (g x) * Im (vector_derivative g (at x)) +
                 --(Im (g x) * Re (vector_derivative g (at x))))) has_integral
           lift (&2 * --measure (inside (path_image g))))
          (interval [vec 0,vec 1]) [hyp6];
          thus (\t. lift (Re (vector_derivative g (at t)) * Im (g t))) integrable_on
          interval [vec 0,vec 1] /\
          norm
          (integral (interval [vec 0,vec 1])
          (\t. lift (Re (vector_derivative g (at t)) * Im (g t)))) =
          measure (inside (path_image g))
          proof
            ((\t. lift (Re (vector_derivative g (at t)) * Im (g t))) has_integral
             lift (measure (inside (path_image g))))
            (interval [vec 0,vec 1]) [fact4]
            proof
              forall t.
                  lift (Re (vector_derivative g (at t)) * Im (g t)) =
                  --inv (&2) %
                  (lift
                   (Re (g t) * Im (vector_derivative g (at t)) +
                    --(Im (g t) * Re (vector_derivative g (at t)))) -
                   lift
                   (Re (g t) * Im (vector_derivative g (at t)) +
                    Im (g t) * Re (vector_derivative g (at t)))) [first2]
              proof
                let t be real^1;
                lift (Re (vector_derivative g (at t)) * Im (g t)) =
                lift
                (--inv (&2) *
                 ((Re (g t) * Im (vector_derivative g (at t)) +
                   --(Im (g t) * Re (vector_derivative g (at t)))) -
                  (Re (g t) * Im (vector_derivative g (at t)) +
                   Im (g t) * Re (vector_derivative g (at t))))) [sufficient25] by (AP_TERM_TAC THEN REAL_ARITH_TAC), hyp, hyp4, fact, hyp5, hyp6;
              qed by REWRITE_TAC [GSYM LIFT_SUB; GSYM LIFT_CMUL], sufficient25;
              ((\t.
                    --inv (&2) %
                    (lift
                     (Re (g t) * Im (vector_derivative g (at t)) +
                      --(Im (g t) * Re (vector_derivative g (at t)))) -
                     lift
                     (Re (g t) * Im (vector_derivative g (at t)) +
                      Im (g t) * Re (vector_derivative g (at t))))) has_integral
               lift (measure (inside (path_image g))))
              (interval [vec 0,vec 1]) [second3]
              proof
                lift (measure (inside (path_image g))) =
                --inv (&2) % (lift (&2 * --measure (inside (path_image g))) - vec 0) [first3] by (REWRITE_TAC [VECTOR_SUB_RZERO; GSYM LIFT_CMUL; GSYM LIFT_NEG; LIFT_EQ] THEN REAL_ARITH_TAC), hyp, hyp4, fact, hyp5, hyp6;
                ((\t.
                      --inv (&2) %
                      (lift
                       (Re (g t) * Im (vector_derivative g (at t)) +
                        --(Im (g t) * Re (vector_derivative g (at t)))) -
                       lift
                       (Re (g t) * Im (vector_derivative g (at t)) +
                        Im (g t) * Re (vector_derivative g (at t))))) has_integral
                 --inv (&2) % (lift (&2 * --measure (inside (path_image g))) - vec 0))
                (interval [vec 0,vec 1]) [second4]
                proof
                  ((\t.
                        lift
                        (Re (g t) * Im (vector_derivative g (at t)) +
                         --(Im (g t) * Re (vector_derivative g (at t))))) has_integral
                   lift (&2 * --measure (inside (path_image g))))
                  (interval [vec 0,vec 1]) /\
                  ((\t.
                        lift
                        (Re (g t) * Im (vector_derivative g (at t)) +
                         Im (g t) * Re (vector_derivative g (at t)))) has_integral
                   vec 0)
                  (interval [vec 0,vec 1]) [sufficient27]
                  proof
                    thus ((\t.
                          lift
                          (Re (g t) * Im (vector_derivative g (at t)) +
                           --(Im (g t) * Re (vector_derivative g (at t))))) has_integral
                     lift (&2 * --measure (inside (path_image g))))
                    (interval [vec 0,vec 1]) by FIRST_ASSUM ACCEPT_TAC, hyp, hyp4, fact, hyp5, hyp6;
                    thus ((\t.
                          lift
                          (Re (g t) * Im (vector_derivative g (at t)) +
                           Im (g t) * Re (vector_derivative g (at t)))) has_integral
                     vec 0)
                    (interval [vec 0,vec 1]) by FIRST_ASSUM ACCEPT_TAC, hyp, hyp4, fact, hyp5, hyp6;
                  end;
                  ((\t.
                        lift
                        (Re (g t) * Im (vector_derivative g (at t)) +
                         --(Im (g t) * Re (vector_derivative g (at t)))) -
                        lift
                        (Re (g t) * Im (vector_derivative g (at t)) +
                         Im (g t) * Re (vector_derivative g (at t)))) has_integral
                   lift (&2 * --measure (inside (path_image g))) - vec 0)
                  (interval [vec 0,vec 1]) [sufficient26] by MATCH_MP_TAC HAS_INTEGRAL_SUB, sufficient27;
                qed by MATCH_MP_TAC HAS_INTEGRAL_CMUL, sufficient26;
              qed by SUBGOAL_THEN
                `lift(measure(inside(path_image(g:real^1->complex)))) =
                     --inv(&2) % (lift (&2 * --measure(inside(path_image g))) -
                                  (vec 0:real^1))`
                SUBST1_TAC, hyp, hyp4, fact, hyp5, hyp6, first3, second4;
            qed by SUBGOAL_THEN
              `!t:real^1. lift(Re(vector_derivative g (at t)) * Im(g t)) =
                   --inv(&2) %
                     (lift (Re (g t) * Im (vector_derivative g (at t)) +
                              --(Im (g t) * Re (vector_derivative g (at t)))) -
                      lift (Re (g t) * Im (vector_derivative g (at t)) +
                              Im (g t) * Re (vector_derivative g (at t))))`
              (fun th -> REWRITE_TAC [th]), hyp, hyp4, fact, hyp5, hyp6, first2, second3;
            thus ((\t. lift (Re (vector_derivative g (at t)) * Im (g t))) integrable_on
            interval [vec 0,vec 1]) by ASM_MESON_TAC [HAS_INTEGRAL_INTEGRABLE], hyp, hyp4, fact, hyp5, hyp6, fact4;
            thus norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (Re (vector_derivative g (at t)) * Im (g t)))) =
            measure (inside (path_image g))
            proof
              &0 <= measure (inside (path_image g)) [sufficient24] by MATCH_MP_TAC MEASURE_POS_LE, fact;
              abs (measure (inside (path_image g))) = measure (inside (path_image g)) [sufficient23] by MATCH_MP_TAC (REAL_ARITH `&0 <= x ==> abs x = x`), sufficient24;
              norm (lift (measure (inside (path_image g)))) =
              measure (inside (path_image g)) [sufficient22] by REWRITE_TAC [NORM_LIFT], sufficient23;
            qed by FIRST_ASSUM ((o) SUBST1_TAC (MATCH_MP INTEGRAL_UNIQUE)), hyp, hyp4, fact, hyp5, hyp6, fact4, sufficient22;
          end;
        end;
        (((\x.
               lift
               (Re (g x) * Re (vector_derivative g (at x)) -
                Im (g x) * Im (vector_derivative g (at x)))) has_integral
          vec 0)
         (interval [vec 0,vec 1]) /\
         ((\x.
               lift
               (Re (g x) * Im (vector_derivative g (at x)) +
                Im (g x) * Re (vector_derivative g (at x)))) has_integral
          vec 0)
         (interval [vec 0,vec 1])) /\
        ((\x.
              lift
              (Re (g x) * Re (vector_derivative g (at x)) -
               --(Im (g x) * Im (vector_derivative g (at x))))) has_integral
         vec 0)
        (interval [vec 0,vec 1]) /\
        ((\x.
              lift
              (Re (g x) * Im (vector_derivative g (at x)) +
               --(Im (g x) * Re (vector_derivative g (at x))))) has_integral
         lift (&2 * --measure (inside (path_image g))))
        (interval [vec 0,vec 1])
        ==> (\t. lift (Re (vector_derivative g (at t)) * Im (g t))) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (Re (vector_derivative g (at t)) * Im (g t)))) =
            measure (inside (path_image g)) [sufficient20] by exec_tactic "DISCH_THEN\n  (fun th ->\n     let c1 = CONJUNCT1 th\n     and c2 = CONJUNCT2 th in\n     let b = CONJUNCT2 c1\n     and d = CONJUNCT2 c2 in then_ (ASSUME_TAC b) (ASSUME_TAC d))", hyp, hyp4, fact, sufficient21;
        (((\x.
               lift
               (Re (g x) * Re (vector_derivative g (at x)) -
                Im (g x) * Im (vector_derivative g (at x)))) has_integral
          vec 0)
         (interval [vec 0,vec 1]) /\
         ((\x.
               lift
               (Re (g x) * Im (vector_derivative g (at x)) +
                Im (g x) * Re (vector_derivative g (at x)))) has_integral
          vec 0)
         (interval [vec 0,vec 1])) /\
        ((\x.
              lift
              (Re (g x) * Re (vector_derivative g (at x)) -
               --(Im (g x) * Im (vector_derivative g (at x))))) has_integral
         vec 0)
        (interval [vec 0,vec 1]) /\
        ((\x.
              lift
              (Re (g x) * Im (vector_derivative g (at x)) +
               --(Im (g x) * Re (vector_derivative g (at x))))) has_integral
         lift (&2 * --(&1 * measure (inside (path_image g)))))
        (interval [vec 0,vec 1])
        ==> (\t. lift (Re (vector_derivative g (at t)) * Im (g t))) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (Re (vector_derivative g (at t)) * Im (g t)))) =
            measure (inside (path_image g)) [sufficient19] by REWRITE_TAC [REAL_MUL_LID; COMPLEX_VEC_0; LIFT_NEG], sufficient20;
        (((\x.
               lift
               (Re (g x) * Re (vector_derivative g (at x)) -
                Im (g x) * Im (vector_derivative g (at x)))) has_integral
          lift (&0))
         (interval [vec 0,vec 1]) /\
         ((\x.
               lift
               (Re (g x) * Im (vector_derivative g (at x)) +
                Im (g x) * Re (vector_derivative g (at x)))) has_integral
          lift (&0))
         (interval [vec 0,vec 1])) /\
        ((\x.
              lift
              (Re (g x) * Re (vector_derivative g (at x)) -
               --Im (g x) * Im (vector_derivative g (at x)))) has_integral
         lift (&2 * --(&0 * measure (inside (path_image g)))))
        (interval [vec 0,vec 1]) /\
        ((\x.
              lift
              (Re (g x) * Im (vector_derivative g (at x)) +
               --Im (g x) * Re (vector_derivative g (at x)))) has_integral
         lift (&2 * --(&1 * measure (inside (path_image g)))))
        (interval [vec 0,vec 1])
        ==> (\t. lift (Re (vector_derivative g (at t)) * Im (g t))) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (Re (vector_derivative g (at t)) * Im (g t)))) =
            measure (inside (path_image g)) [sufficient18] by REWRITE_TAC
          [REAL_MUL_LZERO; REAL_MUL_RZERO; LIFT_NUM; REAL_NEG_0; REAL_MUL_LNEG], sufficient19;
        (((\x.
               lift
               (Re
               (complex
               (Re (g x) * Re (vector_derivative g (at x)) -
                Im (g x) * Im (vector_derivative g (at x)),
                Re (g x) * Im (vector_derivative g (at x)) +
                Im (g x) * Re (vector_derivative g (at x)))))) has_integral
          lift (Re (Cx (&0))))
         (interval [vec 0,vec 1]) /\
         ((\x.
               lift
               (Im
               (complex
               (Re (g x) * Re (vector_derivative g (at x)) -
                Im (g x) * Im (vector_derivative g (at x)),
                Re (g x) * Im (vector_derivative g (at x)) +
                Im (g x) * Re (vector_derivative g (at x)))))) has_integral
          lift (Im (Cx (&0))))
         (interval [vec 0,vec 1])) /\
        ((\x.
              lift
              (Re
              (complex
              (Re (g x) * Re (vector_derivative g (at x)) -
               --Im (g x) * Im (vector_derivative g (at x)),
               Re (g x) * Im (vector_derivative g (at x)) +
               --Im (g x) * Re (vector_derivative g (at x)))))) has_integral
         lift (Re (Cx (&2) * ii * --Cx (measure (inside (path_image g))))))
        (interval [vec 0,vec 1]) /\
        ((\x.
              lift
              (Im
              (complex
              (Re (g x) * Re (vector_derivative g (at x)) -
               --Im (g x) * Im (vector_derivative g (at x)),
               Re (g x) * Im (vector_derivative g (at x)) +
               --Im (g x) * Re (vector_derivative g (at x)))))) has_integral
         lift (Im (Cx (&2) * ii * --Cx (measure (inside (path_image g))))))
        (interval [vec 0,vec 1])
        ==> (\t. lift (Re (vector_derivative g (at t)) * Im (g t))) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (Re (vector_derivative g (at t)) * Im (g t)))) =
            measure (inside (path_image g)) [sufficient17] by REWRITE_TAC
          [RE;
          IM;
          RE_II;
          IM_II;
          RE_CX;
          IM_CX;
          IM_MUL_CX;
          RE_MUL_CX;
          RE_NEG;
          IM_NEG;
          COMPLEX_MUL_RNEG], sufficient18;
        (forall i.
             1 <= i /\ i <= dimindex (:2)
             ==> ((\x.
                       lift
                       ((\x.
                             complex
                             (Re (I (g x)) * Re (vector_derivative g (at x)) -
                              Im (I (g x)) * Im (vector_derivative g (at x)),
                              Re (I (g x)) * Im (vector_derivative g (at x)) +
                              Im (I (g x)) * Re (vector_derivative g (at x))))
                        x$
                        i)) has_integral
                  lift (Cx (&0)$i))
                 (interval [vec 0,vec 1])) /\
        (forall i.
             1 <= i /\ i <= dimindex (:2)
             ==> ((\x.
                       lift
                       ((\x.
                             complex
                             (Re (g x) * Re (vector_derivative g (at x)) -
                              --Im (g x) * Im (vector_derivative g (at x)),
                              Re (g x) * Im (vector_derivative g (at x)) +
                              --Im (g x) * Re (vector_derivative g (at x))))
                        x$
                        i)) has_integral
                  lift
                  ((Cx (&2) * ii * --Cx (measure (inside (path_image g))))$i))
                 (interval [vec 0,vec 1]))
        ==> (\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (vector_derivative g (at t)$1 * g t$2))) =
            measure (inside (path_image g)) [sufficient16] by REWRITE_TAC [DIMINDEX_2; FORALL_2; GSYM IM_DEF; GSYM RE_DEF; I_DEF], sufficient17;
        ((\x.
              complex
              (Re (I (g x)) * Re (vector_derivative g (at x)) -
               Im (I (g x)) * Im (vector_derivative g (at x)),
               Re (I (g x)) * Im (vector_derivative g (at x)) +
               Im (I (g x)) * Re (vector_derivative g (at x)))) has_integral
         Cx (&0))
        (interval [vec 0,vec 1]) /\
        ((\x.
              complex
              (Re (g x) * Re (vector_derivative g (at x)) -
               --Im (g x) * Im (vector_derivative g (at x)),
               Re (g x) * Im (vector_derivative g (at x)) +
               --Im (g x) * Re (vector_derivative g (at x)))) has_integral
         Cx (&2) * ii * --Cx (measure (inside (path_image g))))
        (interval [vec 0,vec 1])
        ==> (\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (vector_derivative g (at t)$1 * g t$2))) =
            measure (inside (path_image g)) [sufficient15] by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [HAS_INTEGRAL_COMPONENTWISE], hyp, hyp4, fact, sufficient16;
        ((\x.
              complex
              (Re (I (g x)) * Re (vector_derivative g (at x)) -
               Im (I (g x)) * Im (vector_derivative g (at x)),
               Re (I (g x)) * Im (vector_derivative g (at x)) +
               Im (I (g x)) * Re (vector_derivative g (at x)))) has_integral
         Cx (&0))
        (interval [vec 0,vec 1]) /\
        ((\x.
              complex
              (Re (cnj (g x)) * Re (vector_derivative g (at x)) -
               Im (cnj (g x)) * Im (vector_derivative g (at x)),
               Re (cnj (g x)) * Im (vector_derivative g (at x)) +
               Im (cnj (g x)) * Re (vector_derivative g (at x)))) has_integral
         Cx (&2) * ii * --Cx (measure (inside (path_image g))))
        (interval [vec 0,vec 1])
        ==> (\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (vector_derivative g (at t)$1 * g t$2))) =
            measure (inside (path_image g)) [sufficient14] by REWRITE_TAC [RE_CNJ; IM_CNJ], sufficient15;
        (I has_path_integral Cx (&0)) g /\
        (cnj has_path_integral
         Cx (&2) * ii * --Cx (measure (inside (path_image g))))
        g
        ==> (\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (vector_derivative g (at t)$1 * g t$2))) =
            measure (inside (path_image g)) [sufficient13] by REWRITE_TAC [REWRITE_RULE [complex_mul] HAS_PATH_INTEGRAL], sufficient14;
        (I has_path_integral Cx (&0)) g
        ==> (cnj has_path_integral
             Cx (&2) * ii * --Cx (measure (inside (path_image g))))
            g
        ==> (\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (vector_derivative g (at t)$1 * g t$2))) =
            measure (inside (path_image g)) [sufficient12] by REWRITE_TAC [IMP_IMP], sufficient13;
        (cnj has_path_integral
         Cx (&2) * ii * --Cx (measure (inside (path_image g))))
        g
        ==> (\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
            interval [vec 0,vec 1] /\
            norm
            (integral (interval [vec 0,vec 1])
            (\t. lift (vector_derivative g (at t)$1 * g t$2))) =
            measure (inside (path_image g)) [sufficient11] by MATCH_MP_TAC, sufficient12, fact3;
      qed by MATCH_MP_TAC, sufficient11, fact2;
    end;
  qed by DISCH_THEN DISJ_CASES_TAC, hyp, first, second2;
  (simple_path g
   ==> (forall z.
            z IN inside (path_image g) ==> winding_number (g,z) = Cx (&1)) \/
       (forall z.
            z IN inside (path_image g)
            ==> winding_number (g,z) = --Cx (&1)))
  ==> (\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
      interval [vec 0,vec 1] /\
      norm
      (integral (interval [vec 0,vec 1])
      (\t. lift (vector_derivative g (at t)$1 * g t$2))) =
      measure (inside (path_image g)) [sufficient] by ANTS_TAC, hyp, second;
qed by MP_TAC
  (ISPEC `g:real^1->complex`
     SIMPLE_CLOSED_PATH_WINDING_NUMBER_INSIDE), hyp, sufficient;
|miz}));;

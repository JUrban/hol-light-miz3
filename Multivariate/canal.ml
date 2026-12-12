(* ========================================================================= *)
(* Complex analysis.                                                         *)
(*                                                                           *)
(*              (c) Copyright, John Harrison 1998-2008                       *)
(* (c) Copyright, Marco Maggesi, Graziano Gentili and Gianni Ciolli, 2008.   *)
(*              (c) Copyright, Valentina Bruno 2010                          *)
(* ========================================================================= *)

needs "Library/floor.ml";;
needs "Library/iter.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/complexes.ml";;

prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Some toplogical facts formulated for the complex numbers.                 *)
(* ------------------------------------------------------------------------- *)

let CLOSED_HALFSPACE_RE_GE = Miz3_inline.prove
 (`!b. closed {z | Re(z) >= b}`,
  ("@binding:Multivariate/canal.ml:20:4:CLOSED_HALFSPACE_RE_GE:0", {miz|forall b. closed {z | Re z >= b}
proof
  let b be real;
  forall x.
      x IN {x | Re (Cx (&1)) * Re x + Im (Cx (&1)) * Im x >= b} <=>
      x IN {z | Re z >= b} [sufficient4] by (REWRITE_TAC [RE_CX; IM_CX; IN_ELIM_THM] THEN REAL_ARITH_TAC);
  {x | Cx (&1) dot x >= b} = {z | Re z >= b} [sufficient3] by REWRITE_TAC [EXTENSION; dot; SUM_2; DIMINDEX_2; GSYM RE_DEF; GSYM IM_DEF], sufficient4;
  closed {x | Cx (&1) dot x >= b} <=> closed {z | Re z >= b} [sufficient2] by AP_TERM_TAC, sufficient3;
  closed {x | Cx (&1) dot x >= b} ==> closed {z | Re z >= b} [sufficient] by MATCH_MP_TAC EQ_IMP, sufficient2;
qed by MP_TAC
  (ISPECL [`Cx(&1)`; `b:real`] CLOSED_HALFSPACE_GE), sufficient;
|miz}));;

let CLOSED_HALFSPACE_RE_LE = Miz3_inline.prove
 (`!b. closed {z | Re(z) <= b}`,
  ("@binding:Multivariate/canal.ml:27:4:CLOSED_HALFSPACE_RE_LE:0", {miz|forall b. closed {z | Re z <= b}
proof
  let b be real;
  forall x.
      x IN {x | Re (Cx (&1)) * Re x + Im (Cx (&1)) * Im x <= b} <=>
      x IN {z | Re z <= b} [sufficient4] by (REWRITE_TAC [RE_CX; IM_CX; IN_ELIM_THM] THEN REAL_ARITH_TAC);
  {x | Cx (&1) dot x <= b} = {z | Re z <= b} [sufficient3] by REWRITE_TAC [EXTENSION; dot; SUM_2; DIMINDEX_2; GSYM RE_DEF; GSYM IM_DEF], sufficient4;
  closed {x | Cx (&1) dot x <= b} <=> closed {z | Re z <= b} [sufficient2] by AP_TERM_TAC, sufficient3;
  closed {x | Cx (&1) dot x <= b} ==> closed {z | Re z <= b} [sufficient] by MATCH_MP_TAC EQ_IMP, sufficient2;
qed by MP_TAC
  (ISPECL [`Cx(&1)`; `b:real`] CLOSED_HALFSPACE_LE), sufficient;
|miz}));;

let CLOSED_HALFSPACE_RE_EQ = Miz3_inline.prove
 (`!b. closed {z | Re(z) = b}`,
  ("@binding:Multivariate/canal.ml:34:4:CLOSED_HALFSPACE_RE_EQ:0", {miz|forall b. closed {z | Re z = b}
proof
  let b be real;
  closed ({z | Re z >= b} INTER {z | Re z <= b}) [sufficient2] by SIMP_TAC [CLOSED_INTER; CLOSED_HALFSPACE_RE_GE; CLOSED_HALFSPACE_RE_LE];
  closed {z | Re z >= b /\ Re z <= b} [sufficient] by REWRITE_TAC
    [SET_RULE `{x | P x /\ Q x} = {x | P x} INTER {x | Q x}`], sufficient2;
qed by REWRITE_TAC [REAL_ARITH `x = y <=> x >= y /\ x <= y`], sufficient;
|miz}));;

let OPEN_HALFSPACE_RE_GT = Miz3_inline.prove
 (`!b. open {z | Re(z) > b}`,
  ("@binding:Multivariate/canal.ml:40:4:OPEN_HALFSPACE_RE_GT:0", {miz|forall b. open {z | Re z > b} by REWRITE_TAC
  [OPEN_CLOSED;
  CLOSED_HALFSPACE_RE_LE;
  REAL_ARITH `x > y <=> ~(x <= y)`;
  SET_RULE `UNIV DIFF {x | ~p x} = {x | p x}`];
|miz}));;

let OPEN_HALFSPACE_RE_LT = Miz3_inline.prove
 (`!b. open {z | Re(z) < b}`,
  ("@binding:Multivariate/canal.ml:46:4:OPEN_HALFSPACE_RE_LT:0", {miz|forall b. open {z | Re z < b} by REWRITE_TAC
  [OPEN_CLOSED;
  CLOSED_HALFSPACE_RE_GE;
  REAL_ARITH `x < y <=> ~(x >= y)`;
  SET_RULE `UNIV DIFF {x | ~p x} = {x | p x}`];
|miz}));;

let CLOSED_HALFSPACE_IM_GE = Miz3_inline.prove
 (`!b. closed {z | Im(z) >= b}`,
  ("@binding:Multivariate/canal.ml:52:4:CLOSED_HALFSPACE_IM_GE:0", {miz|forall b. closed {z | Im z >= b}
proof
  let b be real;
  forall x.
      x IN {x | Re ii * Re x + Im ii * Im x >= b} <=>
      x IN {z | Im z >= b} [sufficient4] by (REWRITE_TAC [ii; RE_CX; IM_CX; RE; IM; IN_ELIM_THM] THEN REAL_ARITH_TAC);
  {x | ii dot x >= b} = {z | Im z >= b} [sufficient3] by REWRITE_TAC [EXTENSION; dot; SUM_2; DIMINDEX_2; GSYM RE_DEF; GSYM IM_DEF], sufficient4;
  closed {x | ii dot x >= b} <=> closed {z | Im z >= b} [sufficient2] by AP_TERM_TAC, sufficient3;
  closed {x | ii dot x >= b} ==> closed {z | Im z >= b} [sufficient] by MATCH_MP_TAC EQ_IMP, sufficient2;
qed by MP_TAC (ISPECL [`ii`; `b:real`] CLOSED_HALFSPACE_GE), sufficient;
|miz}));;

let CLOSED_HALFSPACE_IM_LE = Miz3_inline.prove
 (`!b. closed {z | Im(z) <= b}`,
  ("@binding:Multivariate/canal.ml:59:4:CLOSED_HALFSPACE_IM_LE:0", {miz|forall b. closed {z | Im z <= b}
proof
  let b be real;
  forall x.
      x IN {x | Re ii * Re x + Im ii * Im x <= b} <=>
      x IN {z | Im z <= b} [sufficient4] by (REWRITE_TAC [ii; RE_CX; IM_CX; RE; IM; IN_ELIM_THM] THEN REAL_ARITH_TAC);
  {x | ii dot x <= b} = {z | Im z <= b} [sufficient3] by REWRITE_TAC [EXTENSION; dot; SUM_2; DIMINDEX_2; GSYM RE_DEF; GSYM IM_DEF], sufficient4;
  closed {x | ii dot x <= b} <=> closed {z | Im z <= b} [sufficient2] by AP_TERM_TAC, sufficient3;
  closed {x | ii dot x <= b} ==> closed {z | Im z <= b} [sufficient] by MATCH_MP_TAC EQ_IMP, sufficient2;
qed by MP_TAC (ISPECL [`ii`; `b:real`] CLOSED_HALFSPACE_LE), sufficient;
|miz}));;

let CLOSED_HALFSPACE_IM_EQ = Miz3_inline.prove
 (`!b. closed {z | Im(z) = b}`,
  ("@binding:Multivariate/canal.ml:66:4:CLOSED_HALFSPACE_IM_EQ:0", {miz|forall b. closed {z | Im z = b}
proof
  let b be real;
  closed ({z | Im z >= b} INTER {z | Im z <= b}) [sufficient2] by SIMP_TAC [CLOSED_INTER; CLOSED_HALFSPACE_IM_GE; CLOSED_HALFSPACE_IM_LE];
  closed {z | Im z >= b /\ Im z <= b} [sufficient] by REWRITE_TAC
    [SET_RULE `{x | P x /\ Q x} = {x | P x} INTER {x | Q x}`], sufficient2;
qed by REWRITE_TAC [REAL_ARITH `x = y <=> x >= y /\ x <= y`], sufficient;
|miz}));;

let OPEN_HALFSPACE_IM_GT = Miz3_inline.prove
 (`!b. open {z | Im(z) > b}`,
  ("@binding:Multivariate/canal.ml:72:4:OPEN_HALFSPACE_IM_GT:0", {miz|forall b. open {z | Im z > b} by REWRITE_TAC
  [OPEN_CLOSED;
  CLOSED_HALFSPACE_IM_LE;
  REAL_ARITH `x > y <=> ~(x <= y)`;
  SET_RULE `UNIV DIFF {x | ~p x} = {x | p x}`];
|miz}));;

let OPEN_HALFSPACE_IM_LT = Miz3_inline.prove
 (`!b. open {z | Im(z) < b}`,
  ("@binding:Multivariate/canal.ml:78:4:OPEN_HALFSPACE_IM_LT:0", {miz|forall b. open {z | Im z < b} by REWRITE_TAC
  [OPEN_CLOSED;
  CLOSED_HALFSPACE_IM_GE;
  REAL_ARITH `x < y <=> ~(x >= y)`;
  SET_RULE `UNIV DIFF {x | ~p x} = {x | p x}`];
|miz}));;

let CONVEX_HALFSPACE_RE_GE = Miz3_inline.prove
 (`!b. convex {z | Re(z) >= b}`,
  ("@binding:Multivariate/canal.ml:84:4:CONVEX_HALFSPACE_RE_GE:0", {miz|forall b. convex {z | Re z >= b}
proof
  let b be real;
  forall x.
      x IN {x | Re (Cx (&1)) * Re x + Im (Cx (&1)) * Im x >= b} <=>
      x IN {z | Re z >= b} [sufficient4] by (REWRITE_TAC [ii; RE_CX; IM_CX; RE; IM; IN_ELIM_THM] THEN REAL_ARITH_TAC);
  {x | Cx (&1) dot x >= b} = {z | Re z >= b} [sufficient3] by REWRITE_TAC [EXTENSION; dot; SUM_2; DIMINDEX_2; GSYM RE_DEF; GSYM IM_DEF], sufficient4;
  convex {x | Cx (&1) dot x >= b} <=> convex {z | Re z >= b} [sufficient2] by AP_TERM_TAC, sufficient3;
  convex {x | Cx (&1) dot x >= b} ==> convex {z | Re z >= b} [sufficient] by MATCH_MP_TAC EQ_IMP, sufficient2;
qed by MP_TAC
  (ISPECL [`Cx(&1)`; `b:real`] CONVEX_HALFSPACE_GE), sufficient;
|miz}));;

let CONVEX_HALFSPACE_RE_GT = Miz3_inline.prove
 (`!b. convex {z | Re(z) > b}`,
  ("@binding:Multivariate/canal.ml:91:4:CONVEX_HALFSPACE_RE_GT:0", {miz|forall b. convex {z | Re z > b}
proof
  let b be real;
  forall x.
      x IN {x | Re (Cx (&1)) * Re x + Im (Cx (&1)) * Im x > b} <=>
      x IN {z | Re z > b} [sufficient4] by (REWRITE_TAC [ii; RE_CX; IM_CX; RE; IM; IN_ELIM_THM] THEN REAL_ARITH_TAC);
  {x | Cx (&1) dot x > b} = {z | Re z > b} [sufficient3] by REWRITE_TAC [EXTENSION; dot; SUM_2; DIMINDEX_2; GSYM RE_DEF; GSYM IM_DEF], sufficient4;
  convex {x | Cx (&1) dot x > b} <=> convex {z | Re z > b} [sufficient2] by AP_TERM_TAC, sufficient3;
  convex {x | Cx (&1) dot x > b} ==> convex {z | Re z > b} [sufficient] by MATCH_MP_TAC EQ_IMP, sufficient2;
qed by MP_TAC
  (ISPECL [`Cx(&1)`; `b:real`] CONVEX_HALFSPACE_GT), sufficient;
|miz}));;

let CONVEX_HALFSPACE_RE_LE = Miz3_inline.prove
 (`!b. convex {z | Re(z) <= b}`,
  ("@binding:Multivariate/canal.ml:98:4:CONVEX_HALFSPACE_RE_LE:0", {miz|forall b. convex {z | Re z <= b}
proof
  let b be real;
  forall x.
      x IN {x | Re (Cx (&1)) * Re x + Im (Cx (&1)) * Im x <= b} <=>
      x IN {z | Re z <= b} [sufficient4] by (REWRITE_TAC [ii; RE_CX; IM_CX; RE; IM; IN_ELIM_THM] THEN REAL_ARITH_TAC);
  {x | Cx (&1) dot x <= b} = {z | Re z <= b} [sufficient3] by REWRITE_TAC [EXTENSION; dot; SUM_2; DIMINDEX_2; GSYM RE_DEF; GSYM IM_DEF], sufficient4;
  convex {x | Cx (&1) dot x <= b} <=> convex {z | Re z <= b} [sufficient2] by AP_TERM_TAC, sufficient3;
  convex {x | Cx (&1) dot x <= b} ==> convex {z | Re z <= b} [sufficient] by MATCH_MP_TAC EQ_IMP, sufficient2;
qed by MP_TAC
  (ISPECL [`Cx(&1)`; `b:real`] CONVEX_HALFSPACE_LE), sufficient;
|miz}));;

let CONVEX_HALFSPACE_RE_LT = Miz3_inline.prove
 (`!b. convex {z | Re(z) < b}`,
  ("@binding:Multivariate/canal.ml:105:4:CONVEX_HALFSPACE_RE_LT:0", {miz|forall b. convex {z | Re z < b}
proof
  let b be real;
  forall x.
      x IN {x | Re (Cx (&1)) * Re x + Im (Cx (&1)) * Im x < b} <=>
      x IN {z | Re z < b} [sufficient4] by (REWRITE_TAC [ii; RE_CX; IM_CX; RE; IM; IN_ELIM_THM] THEN REAL_ARITH_TAC);
  {x | Cx (&1) dot x < b} = {z | Re z < b} [sufficient3] by REWRITE_TAC [EXTENSION; dot; SUM_2; DIMINDEX_2; GSYM RE_DEF; GSYM IM_DEF], sufficient4;
  convex {x | Cx (&1) dot x < b} <=> convex {z | Re z < b} [sufficient2] by AP_TERM_TAC, sufficient3;
  convex {x | Cx (&1) dot x < b} ==> convex {z | Re z < b} [sufficient] by MATCH_MP_TAC EQ_IMP, sufficient2;
qed by MP_TAC
  (ISPECL [`Cx(&1)`; `b:real`] CONVEX_HALFSPACE_LT), sufficient;
|miz}));;

let CONVEX_HALFSPACE_IM_GE = Miz3_inline.prove
 (`!b. convex {z | Im(z) >= b}`,
  ("@binding:Multivariate/canal.ml:112:4:CONVEX_HALFSPACE_IM_GE:0", {miz|forall b. convex {z | Im z >= b}
proof
  let b be real;
  forall x.
      x IN {x | Re ii * Re x + Im ii * Im x >= b} <=>
      x IN {z | Im z >= b} [sufficient4] by (REWRITE_TAC [ii; RE_CX; IM_CX; RE; IM; IN_ELIM_THM] THEN REAL_ARITH_TAC);
  {x | ii dot x >= b} = {z | Im z >= b} [sufficient3] by REWRITE_TAC [EXTENSION; dot; SUM_2; DIMINDEX_2; GSYM RE_DEF; GSYM IM_DEF], sufficient4;
  convex {x | ii dot x >= b} <=> convex {z | Im z >= b} [sufficient2] by AP_TERM_TAC, sufficient3;
  convex {x | ii dot x >= b} ==> convex {z | Im z >= b} [sufficient] by MATCH_MP_TAC EQ_IMP, sufficient2;
qed by MP_TAC (ISPECL [`ii`; `b:real`] CONVEX_HALFSPACE_GE), sufficient;
|miz}));;

let CONVEX_HALFSPACE_IM_GT = Miz3_inline.prove
 (`!b. convex {z | Im(z) > b}`,
  ("@binding:Multivariate/canal.ml:119:4:CONVEX_HALFSPACE_IM_GT:0", {miz|forall b. convex {z | Im z > b}
proof
  let b be real;
  forall x.
      x IN {x | Re ii * Re x + Im ii * Im x > b} <=> x IN {z | Im z > b} [sufficient4] by (REWRITE_TAC [ii; RE_CX; IM_CX; RE; IM; IN_ELIM_THM] THEN REAL_ARITH_TAC);
  {x | ii dot x > b} = {z | Im z > b} [sufficient3] by REWRITE_TAC [EXTENSION; dot; SUM_2; DIMINDEX_2; GSYM RE_DEF; GSYM IM_DEF], sufficient4;
  convex {x | ii dot x > b} <=> convex {z | Im z > b} [sufficient2] by AP_TERM_TAC, sufficient3;
  convex {x | ii dot x > b} ==> convex {z | Im z > b} [sufficient] by MATCH_MP_TAC EQ_IMP, sufficient2;
qed by MP_TAC (ISPECL [`ii`; `b:real`] CONVEX_HALFSPACE_GT), sufficient;
|miz}));;

let CONVEX_HALFSPACE_IM_LE = Miz3_inline.prove
 (`!b. convex {z | Im(z) <= b}`,
  ("@binding:Multivariate/canal.ml:126:4:CONVEX_HALFSPACE_IM_LE:0", {miz|forall b. convex {z | Im z <= b}
proof
  let b be real;
  forall x.
      x IN {x | Re ii * Re x + Im ii * Im x <= b} <=>
      x IN {z | Im z <= b} [sufficient4] by (REWRITE_TAC [ii; RE_CX; IM_CX; RE; IM; IN_ELIM_THM] THEN REAL_ARITH_TAC);
  {x | ii dot x <= b} = {z | Im z <= b} [sufficient3] by REWRITE_TAC [EXTENSION; dot; SUM_2; DIMINDEX_2; GSYM RE_DEF; GSYM IM_DEF], sufficient4;
  convex {x | ii dot x <= b} <=> convex {z | Im z <= b} [sufficient2] by AP_TERM_TAC, sufficient3;
  convex {x | ii dot x <= b} ==> convex {z | Im z <= b} [sufficient] by MATCH_MP_TAC EQ_IMP, sufficient2;
qed by MP_TAC (ISPECL [`ii`; `b:real`] CONVEX_HALFSPACE_LE), sufficient;
|miz}));;

let CONVEX_HALFSPACE_IM_LT = Miz3_inline.prove
 (`!b. convex {z | Im(z) < b}`,
  ("@binding:Multivariate/canal.ml:133:4:CONVEX_HALFSPACE_IM_LT:0", {miz|forall b. convex {z | Im z < b}
proof
  let b be real;
  forall x.
      x IN {x | Re ii * Re x + Im ii * Im x < b} <=> x IN {z | Im z < b} [sufficient4] by (REWRITE_TAC [ii; RE_CX; IM_CX; RE; IM; IN_ELIM_THM] THEN REAL_ARITH_TAC);
  {x | ii dot x < b} = {z | Im z < b} [sufficient3] by REWRITE_TAC [EXTENSION; dot; SUM_2; DIMINDEX_2; GSYM RE_DEF; GSYM IM_DEF], sufficient4;
  convex {x | ii dot x < b} <=> convex {z | Im z < b} [sufficient2] by AP_TERM_TAC, sufficient3;
  convex {x | ii dot x < b} ==> convex {z | Im z < b} [sufficient] by MATCH_MP_TAC EQ_IMP, sufficient2;
qed by MP_TAC (ISPECL [`ii`; `b:real`] CONVEX_HALFSPACE_LT), sufficient;
|miz}));;

let CONVEX_HALFSPACE_RE_SGN = Miz3_inline.prove
 (`!b. convex {z | real_sgn(Re z) = b}`,
  ("@binding:Multivariate/canal.ml:140:4:CONVEX_HALFSPACE_RE_SGN:0", {miz|forall b. convex {z | real_sgn (Re z) = b} by REWRITE_TAC [RE_DEF; CONVEX_HALFSPACE_COMPONENT_SGN];
|miz}));;

let CONVEX_HALFSPACE_IM_SGN = Miz3_inline.prove
 (`!b. convex {z | real_sgn(Im z) = b}`,
  ("@binding:Multivariate/canal.ml:144:4:CONVEX_HALFSPACE_IM_SGN:0", {miz|forall b. convex {z | real_sgn (Im z) = b} by REWRITE_TAC [IM_DEF; CONVEX_HALFSPACE_COMPONENT_SGN];
|miz}));;

let COMPLEX_IN_BALL_0 = Miz3_inline.prove
 (`!v r. v IN ball(Cx(&0),r) <=> norm v < r`,
  ("@binding:Multivariate/canal.ml:148:4:COMPLEX_IN_BALL_0:0", {miz|forall v r. v IN ball (Cx (&0),r) <=> norm v < r by REWRITE_TAC [GSYM COMPLEX_VEC_0; IN_BALL_0];
|miz}));;

let COMPLEX_IN_CBALL_0 = Miz3_inline.prove
 (`!v r. v IN cball(Cx(&0),r) <=> norm v <= r`,
  ("@binding:Multivariate/canal.ml:152:4:COMPLEX_IN_CBALL_0:0", {miz|forall v r. v IN cball (Cx (&0),r) <=> norm v <= r by REWRITE_TAC [GSYM COMPLEX_VEC_0; IN_CBALL_0];
|miz}));;

let COMPLEX_IN_SPHERE_0 = Miz3_inline.prove
 (`!v r. v IN sphere(Cx(&0),r) <=> norm v = r`,
  ("@binding:Multivariate/canal.ml:156:4:COMPLEX_IN_SPHERE_0:0", {miz|forall v r. v IN sphere (Cx (&0),r) <=> norm v = r by REWRITE_TAC [GSYM COMPLEX_VEC_0; IN_SPHERE_0];
|miz}));;

let IN_BALL_RE = Miz3_inline.prove
 (`!x z e. x IN ball(z,e) ==> abs(Re(x) - Re(z)) < e`,
  ("@binding:Multivariate/canal.ml:160:4:IN_BALL_RE:0", {miz|forall x z e. x IN ball (z,e) ==> abs (Re x - Re z) < e
proof
  let x z be real^2;
  let e be real;
  abs (Re (z - x)) <= norm (z - x) /\ abs (Im (z - x)) <= norm (z - x)
  ==> norm (z - x) < e
  ==> abs (Re x - Re z) < e [sufficient2] by (REWRITE_TAC [RE_SUB] THEN REAL_ARITH_TAC);
  norm (z - x) < e ==> abs (Re x - Re z) < e [sufficient] by MP_TAC (SPEC `z - x:complex` COMPLEX_NORM_GE_RE_IM), sufficient2;
qed by REWRITE_TAC [IN_BALL; dist], sufficient;
|miz}));;

let IN_BALL_IM = Miz3_inline.prove
 (`!x z e. x IN ball(z,e) ==> abs(Im(x) - Im(z)) < e`,
  ("@binding:Multivariate/canal.ml:166:4:IN_BALL_IM:0", {miz|forall x z e. x IN ball (z,e) ==> abs (Im x - Im z) < e
proof
  let x z be real^2;
  let e be real;
  abs (Re (z - x)) <= norm (z - x) /\ abs (Im (z - x)) <= norm (z - x)
  ==> norm (z - x) < e
  ==> abs (Im x - Im z) < e [sufficient2] by (REWRITE_TAC [IM_SUB] THEN REAL_ARITH_TAC);
  norm (z - x) < e ==> abs (Im x - Im z) < e [sufficient] by MP_TAC (SPEC `z - x:complex` COMPLEX_NORM_GE_RE_IM), sufficient2;
qed by REWRITE_TAC [IN_BALL; dist], sufficient;
|miz}));;

let IN_CBALL_RE = Miz3_inline.prove
 (`!x z e. x IN cball(z,e) ==> abs(Re(x) - Re(z)) <= e`,
  ("@binding:Multivariate/canal.ml:172:4:IN_CBALL_RE:0", {miz|forall x z e. x IN cball (z,e) ==> abs (Re x - Re z) <= e
proof
  let x z be real^2;
  let e be real;
  abs (Re (z - x)) <= norm (z - x) /\ abs (Im (z - x)) <= norm (z - x)
  ==> norm (z - x) <= e
  ==> abs (Re x - Re z) <= e [sufficient2] by (REWRITE_TAC [RE_SUB] THEN REAL_ARITH_TAC);
  norm (z - x) <= e ==> abs (Re x - Re z) <= e [sufficient] by MP_TAC (SPEC `z - x:complex` COMPLEX_NORM_GE_RE_IM), sufficient2;
qed by REWRITE_TAC [IN_CBALL; dist], sufficient;
|miz}));;

let IN_CBALL_IM = Miz3_inline.prove
 (`!x z e. x IN cball(z,e) ==> abs(Im(x) - Im(z)) <= e`,
  ("@binding:Multivariate/canal.ml:178:4:IN_CBALL_IM:0", {miz|forall x z e. x IN cball (z,e) ==> abs (Im x - Im z) <= e
proof
  let x z be real^2;
  let e be real;
  abs (Re (z - x)) <= norm (z - x) /\ abs (Im (z - x)) <= norm (z - x)
  ==> norm (z - x) <= e
  ==> abs (Im x - Im z) <= e [sufficient2] by (REWRITE_TAC [IM_SUB] THEN REAL_ARITH_TAC);
  norm (z - x) <= e ==> abs (Im x - Im z) <= e [sufficient] by MP_TAC (SPEC `z - x:complex` COMPLEX_NORM_GE_RE_IM), sufficient2;
qed by REWRITE_TAC [IN_CBALL; dist], sufficient;
|miz}));;

let CLOSED_REAL_SET = Miz3_inline.prove
 (`closed {z | real z}`,
  ("@binding:Multivariate/canal.ml:184:4:CLOSED_REAL_SET:0", {miz|closed {z | real z} by REWRITE_TAC [CLOSED_HALFSPACE_IM_EQ; real];
|miz}));;

let CLOSED_REAL = Miz3_inline.prove
 (`closed real`,
  ("@binding:Multivariate/canal.ml:188:4:CLOSED_REAL:0", {miz|closed real by (GEN_REWRITE_TAC RAND_CONV [SET_RULE `s = {x | s x}`] THEN REWRITE_TAC [CLOSED_REAL_SET]);
|miz}));;

let UNBOUNDED_REAL = Miz3_inline.prove
 (`~(bounded real)`,
  ("@binding:Multivariate/canal.ml:193:4:UNBOUNDED_REAL:0", {miz|~bounded real
proof
  ~(exists a. forall x x'. x = Cx x' ==> norm x <= a) [sufficient] by MESON_TAC
    [COMPLEX_NORM_CX; REAL_ARITH `~(abs(abs B + &1) <= B)`];
qed by REWRITE_TAC [bounded; IN; REAL_EXISTS; LEFT_IMP_EXISTS_THM], sufficient;
|miz}));;

let CONNECTED_REAL = Miz3_inline.prove
 (`connected real`,
  ("@binding:Multivariate/canal.ml:198:4:CONNECTED_REAL:0", {miz|connected real by SIMP_TAC [CONVEX_REAL; CONVEX_CONNECTED];
|miz}));;

let PATH_CONNECTED_REAL = Miz3_inline.prove
 (`path_connected real`,
  ("@binding:Multivariate/canal.ml:202:4:PATH_CONNECTED_REAL:0", {miz|path_connected real by SIMP_TAC [CONVEX_REAL; CONVEX_IMP_PATH_CONNECTED];
|miz}));;

let TRIVIAL_LIMIT_WITHIN_REAL = Miz3_inline.prove
 (`!z. trivial_limit (at z within real) <=> ~(real z)`,
  ("@binding:Multivariate/canal.ml:206:4:TRIVIAL_LIMIT_WITHIN_REAL:0", {miz|forall z. trivial_limit (at z within real) <=> ~real z
proof
  let z be real^2;
  connected real /\ closed real /\ ~(exists a. real = {a}) [sufficient4] by (REWRITE_TAC [CONNECTED_REAL; CLOSED_REAL] THEN MESON_TAC [UNBOUNDED_REAL; BOUNDED_SING]);
  z limit_point_of real <=> z IN real [sufficient3] by MATCH_MP_TAC CONNECTED_IMP_PERFECT_CLOSED, sufficient4;
  z limit_point_of real <=> real z [sufficient2] by GEN_REWRITE_TAC RAND_CONV [GSYM IN], sufficient3;
  ~(z limit_point_of real) <=> ~real z [sufficient] by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [TRIVIAL_LIMIT_WITHIN], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Complex-specific uniform limit composition theorems.                      *)
(* ------------------------------------------------------------------------- *)

let UNIFORM_LIM_COMPLEX_MUL = Miz3_inline.prove
 (`!net:(A)net P f g l m b1 b2.
        eventually (\x. !n. P n ==> norm(l n) <= b1) net /\
        eventually (\x. !n. P n ==> norm(m n) <= b2) net /\
        (!e. &0 < e
             ==> eventually (\x. !n:B. P n ==> norm(f n x - l n) < e) net) /\
        (!e. &0 < e
             ==> eventually (\x. !n. P n ==> norm(g n x - m n) < e) net)
        ==> !e. &0 < e
                ==> eventually
                     (\x. !n. P n
                              ==> norm(f n x * g n x - l n * m n) < e)
                     net`,
  ("@binding:Multivariate/canal.ml:218:4:UNIFORM_LIM_COMPLEX_MUL:0", {miz|!(net:(A)net) (P:B->bool) f g l m b1 b2. (eventually (\x. forall n. P n ==> norm (l n) <= b1) net /\
eventually (\x. forall n. P n ==> norm (m n) <= b2) net /\
(forall e.
     &0 < e
     ==> eventually (\x. forall n. P n ==> norm (f n x - l n) < e) net) /\
(forall e.
     &0 < e
     ==> eventually (\x. forall n. P n ==> norm (g n x - m n) < e) net)
==> (forall e.
         &0 < e
         ==> eventually
             (\x.
                  forall n.
                      P n ==> norm (f n x * g n x - l n * m n) < e)
             net))
proof
  let net be (A)net;
  let P be B->bool;
  let f g be B->A->real^2;
  let l m be B->real^2;
  let b1 b2 be real;
qed by (DISCH_THEN ((o) MP_TAC (CONJ BILINEAR_COMPLEX_MUL)) THEN REWRITE_TAC [UNIFORM_LIM_BILINEAR]);
|miz}));;

let UNIFORM_LIM_COMPLEX_INV = Miz3_inline.prove
 (`!net:(A)net P f l b.
        (!e. &0 < e
             ==> eventually (\x. !n:B. P n ==> norm(f n x - l n) < e) net) /\
        &0 < b /\ eventually (\x. !n. P n ==> b <= norm(l n)) net
        ==> !e. &0 < e
                ==> eventually
                    (\x. !n. P n ==> norm(inv(f n x) - inv(l n)) < e) net`,
  ("@binding:Multivariate/canal.ml:235:4:UNIFORM_LIM_COMPLEX_INV:0", {miz|!net P (f :B->A->real^2) l b.
    (!e.
         real_lt (real_of_num 0) e
         ==> eventually
             (\x.
                  !n.
                      P n
                      ==> real_lt
                          (vector_norm
                          (vector_sub ((f :B->A->real^2) n x) (l n)))
                          e)
             net) /\
    real_lt (real_of_num 0) b /\
    eventually (\x. !n. P n ==> real_le b (vector_norm (l n))) net
    ==> (!e.
             real_lt (real_of_num 0) e
             ==> eventually
                 (\x.
                      !n.
                          P n
                          ==> real_lt
                              (vector_norm
                              (vector_sub
                               (complex_inv ((f :B->A->real^2) n x))
                              (complex_inv (l n))))
                              e)
                 net) [1]
proof
  !b e (P :B->bool) f l (net :(A)net).
      real_lt (real_of_num 0) e
      ==> eventually
          (\x. !n. (P :B->bool) n ==> real_le b (vector_norm (l n)))
          (net :(A)net)
      ==> real_lt (real_of_num 0) b
      ==> (!e.
               real_lt (real_of_num 0) e
               ==> eventually
                   (\x.
                        !n.
                            (P :B->bool) n
                            ==> real_lt
                                (vector_norm
                                (vector_sub (f n x) (l n)))
                                e)
                   (net :(A)net))
      ==> eventually
          (\x.
               !n.
                   (P :B->bool) n
                   ==> real_lt
                       (vector_norm
                       (vector_sub (complex_inv (f n x))
                       (complex_inv (l n))))
                       e)
          (net :(A)net) [2]
  proof
    let b e be real;
    let P be B->bool;
    let f be B->A->real^2;
    let l be B->real^2;
    let net be (A)net;
    assume real_lt (real_of_num 0) e [3];
    assume eventually (\x. !n. P n ==> real_le b (vector_norm (l n)))
           net [4];
    assume real_lt (real_of_num 0) b [5];
    assume !e.
               real_lt (real_of_num 0) e
               ==> eventually
                   (\x.
                        !n.
                            P n
                            ==> real_lt
                                (vector_norm
                                (vector_sub (f n x) (l n)))
                                e)
                   net [6];
    !x.
    (!n. P n ==> real_le b (vector_norm (l n))) /\
    (!n. P n ==> real_le (real_div b (real_of_num 2)) (vector_norm (f n x))) /\
    (!n.
    P n
    ==> real_lt (vector_norm (vector_sub (f n x) (l n)))
       (real_mul e (real_div (real_pow b 2) (real_of_num 2))))
    ==> (!n.
       P n
       ==> real_lt
           (vector_norm
           (vector_sub (complex_inv (f n x)) (complex_inv (l n))))
           e) [7]
    proof
      let x be A;
      (!n.
           P n
           ==> real_lt (vector_norm (vector_sub (f n x) (l n)))
               (real_mul e (real_div (real_pow b 2) (real_of_num 2))))
      ==> (!n.
               P n
               ==> real_le (real_div b (real_of_num 2))
                   (vector_norm (f n x)))
      ==> (!n. P n ==> real_le b (vector_norm (l n)))
      ==> (!n.
               P n
               ==> real_lt
                   (vector_norm
                   (vector_sub (complex_inv (f n x))
                   (complex_inv (l n))))
                   e) [8]
      proof
        assume !n.
                   P n
                   ==> real_lt (vector_norm (vector_sub (f n x) (l n)))
                       (real_mul e
                       (real_div (real_pow b 2) (real_of_num 2))) [9];
        assume !n.
                   P n
                   ==> real_le (real_div b (real_of_num 2))
                       (vector_norm (f n x)) [10];
        assume !n. P n ==> real_le b (vector_norm (l n)) [11];
        !n.
            P n
            ==> real_lt
                (vector_norm
                (vector_sub (complex_inv (f n x)) (complex_inv (l n))))
                e [12]
        proof
          let n be B;
          P n
          ==> real_lt
              (vector_norm
              (vector_sub (complex_inv (f n x)) (complex_inv (l n))))
              e [13]
          proof
            assume P n [14];
            real_lt (vector_norm (vector_sub (f n x) (l n)))
            (real_mul e (real_div (real_pow b 2) (real_of_num 2)))
            ==> real_le (real_div b (real_of_num 2))
                (vector_norm (f n x))
            ==> real_le b (vector_norm (l n))
            ==> real_lt
                (vector_norm
                (vector_sub (complex_inv (f n x)) (complex_inv (l n))))
                e [15]
            proof
              assume real_lt (vector_norm (vector_sub (f n x) (l n)))
                     (real_mul e
                     (real_div (real_pow b 2) (real_of_num 2))) [16];
              assume real_le (real_div b (real_of_num 2))
                     (vector_norm (f n x)) [17];
              assume real_le b (vector_norm (l n)) [18];
              real_lt
              (vector_norm (vector_sub (Cx (real_of_num 0)) (l n)))
              (real_mul e (real_div (real_pow b 2) (real_of_num 2)))
              ==> real_le (real_div b (real_of_num 2))
                  (vector_norm (Cx (real_of_num 0)))
              ==> F [19]
              proof
                assume real_lt
                       (vector_norm
                       (vector_sub (Cx (real_of_num 0)) (l n)))
                       (real_mul e
                       (real_div (real_pow b 2) (real_of_num 2))) [20];
                assume real_le (real_div b (real_of_num 2))
                       (vector_norm (Cx (real_of_num 0))) [21];
                real_lt
                (vector_norm (vector_sub (Cx (real_of_num 0)) (l n)))
                (real_mul e (real_div (real_pow b 2) (real_of_num 2)))
                ==> real_le (real_div b (real_of_num 2))
                    (real_abs (real_of_num 0))
                ==> F [22]
                proof
                  assume real_lt
                         (vector_norm
                         (vector_sub (Cx (real_of_num 0)) (l n)))
                         (real_mul e
                         (real_div (real_pow b 2) (real_of_num 2))) [23];
                  assume real_le (real_div b (real_of_num 2))
                         (real_abs (real_of_num 0)) [24];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,3,14,18,24,23;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [COMPLEX_NORM_CX])),6,5,4,3,14,18,21,20,22;
              ~(f n x = Cx (real_of_num 0)) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),6,5,4,3,14,18,17,16,19;
              real_lt
              (vector_norm (vector_sub (f n x) (Cx (real_of_num 0))))
              (real_mul e (real_div (real_pow b 2) (real_of_num 2)))
              ==> real_le (real_div b (real_of_num 2))
                  (vector_norm (f n x))
              ==> real_le b (vector_norm (Cx (real_of_num 0)))
              ==> F [26]
              proof
                assume real_lt
                       (vector_norm
                       (vector_sub (f n x) (Cx (real_of_num 0))))
                       (real_mul e
                       (real_div (real_pow b 2) (real_of_num 2))) [27];
                assume real_le (real_div b (real_of_num 2))
                       (vector_norm (f n x)) [28];
                assume real_le b (vector_norm (Cx (real_of_num 0))) [29];
                real_lt
                (vector_norm (vector_sub (f n x) (Cx (real_of_num 0))))
                (real_mul e (real_div (real_pow b 2) (real_of_num 2)))
                ==> real_le (real_div b (real_of_num 2))
                    (vector_norm (f n x))
                ==> real_le b (real_abs (real_of_num 0))
                ==> F [30]
                proof
                  assume real_lt
                         (vector_norm
                         (vector_sub (f n x) (Cx (real_of_num 0))))
                         (real_mul e
                         (real_div (real_pow b 2) (real_of_num 2))) [31];
                  assume real_le (real_div b (real_of_num 2))
                         (vector_norm (f n x)) [32];
                  assume real_le b (real_abs (real_of_num 0)) [33];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,3,14,33,32,31;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [COMPLEX_NORM_CX])),6,5,4,3,14,29,28,27,30;
              ~(l n = Cx (real_of_num 0)) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),6,5,4,3,14,18,17,16,26;
              ~(f n x = Cx (real_of_num 0)) /\
              ~(l n = Cx (real_of_num 0)) [35]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,14,18,17,16,25,34;
              ~(l n = Cx (real_of_num 0))
              ==> ~(f n x = Cx (real_of_num 0))
              ==> real_lt
                  (vector_norm
                  (vector_sub (complex_inv (f n x))
                  (complex_inv (l n))))
                  e [36]
              proof
                assume ~(l n = Cx (real_of_num 0)) [37];
                assume ~(f n x = Cx (real_of_num 0)) [38];
                real_le (real_of_num 0) (real_div b (real_of_num 2)) /\
                real_le (real_div b (real_of_num 2))
                (vector_norm (f n x)) /\
                real_le (real_of_num 0) b /\
                real_le b (vector_norm (l n)) [39]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,3,14,18,17,38,37;
                real_le (real_mul (real_div b (real_of_num 2)) b)
                (real_mul (vector_norm (f n x)) (vector_norm (l n))) [40]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),6,5,4,3,14,18,17,38,37,39;
                real_le (real_mul (real_div b (real_of_num 2)) b)
                (vector_norm (complex_mul (f n x) (l n))) [41]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_MUL]),6,5,4,3,14,18,17,38,37,40;
                real_le
                (real_mul e (real_div (real_pow b 2) (real_of_num 2)))
                (real_mul e (vector_norm (complex_mul (f n x) (l n)))) [42]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_LE_LMUL_EQ; REAL_ARITH (parse_term "b pow 2 / &2 = b / &2 * b")]),6,5,4,3,14,18,17,38,37,41;
                real_lt (vector_norm (vector_sub (f n x) (l n)))
                (real_mul e (vector_norm (complex_mul (f n x) (l n)))) [43]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] REAL_LTE_TRANS)))),6,5,4,3,14,18,17,16,38,37,42;
                real_lt (vector_norm (vector_sub (l n) (f n x)))
                (real_mul e (vector_norm (complex_mul (f n x) (l n)))) [44]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [NORM_SUB]),6,5,4,3,14,18,17,16,38,37,43;
                real_lt
                (vector_norm
                (complex_div (vector_sub (l n) (f n x))
                (complex_mul (f n x) (l n))))
                e [45]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [COMPLEX_NORM_DIV; REAL_LT_LDIV_EQ; COMPLEX_NORM_NZ; COMPLEX_ENTIRE]),6,5,4,3,14,18,17,16,38,37,44;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [COMPLEX_FIELD
     (parse_term
        "~(x = Cx(&0)) /\\ ~(y = Cx(&0))\n      ==> inv x - inv y = (y - x) / (x * y)")]),6,5,4,3,14,18,17,16,38,37,45;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "~((f:B->A->complex) n x = Cx(&0)) /\\ ~(l n = Cx(&0))")
  STRIP_ASSUME_TAC),6,5,4,3,14,18,17,16,35,36;
            real_le b (vector_norm (l n))
            ==> real_le (real_div b (real_of_num 2))
                (vector_norm (f n x))
            ==> real_lt (vector_norm (vector_sub (f n x) (l n)))
                (real_mul e (real_div (real_pow b 2) (real_of_num 2)))
            ==> real_lt
                (vector_norm
                (vector_sub (complex_inv (f n x)) (complex_inv (l n))))
                e [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT DISCH_TAC),6,5,4,3,14,15;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (then_ (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n:B"))))
     (ASM_REWRITE_TAC []))),6,5,4,3,11,10,9,14,46;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,11,10,9,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "n:B")),6,5,4,3,11,10,9,12;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,8;
    !x.
    (!n. P n ==> real_le b (vector_norm (l n))) /\
    (!n.
    P n
    ==> real_lt (vector_norm (vector_sub (f n x) (l n)))
       (real_div b (real_of_num 2)))
    ==> (!n.
       P n
       ==> real_le (real_div b (real_of_num 2)) (vector_norm (f n x))) [47]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [NORM_ARITH
     (parse_term "b <= norm l /\\ norm(f - l) < b / &2 ==> b / &2 <= norm f")]),5,3;
    !x.
    (\x.
    (\x. !n. P n ==> real_le b (vector_norm (l n))) x /\
    (\x.
        !n.
            P n
            ==> real_lt (vector_norm (vector_sub (f n x) (l n)))
                (real_div b (real_of_num 2)))
    x)
    x
    ==> (\x.
       !n.
           P n
           ==> real_le (real_div b (real_of_num 2))
               (vector_norm (f n x)))
    x [48]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [])),5,3,47;
    eventually
    (\x.
    (\x. !n. P n ==> real_le b (vector_norm (l n))) x /\
    (\x.
    !n.
        P n
        ==> real_lt (vector_norm (vector_sub (f n x) (l n)))
            (real_div b (real_of_num 2)))
    x)
    net
    ==> eventually
    (\x.
    !n.
       P n
       ==> real_le (real_div b (real_of_num 2)) (vector_norm (f n x)))
    net [49]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] EVENTUALLY_MONO))),5,3,48;
    eventually
    (\x.
    !n.
    P n
    ==> real_lt (vector_norm (vector_sub (f n x) (l n)))
       (real_div b (real_of_num 2)))
    net
    ==> eventually
    (\x.
    !n.
       P n
       ==> real_le (real_div b (real_of_num 2)) (vector_norm (f n x)))
    net [50] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     then_ (then_ (MP_TAC th) (REWRITE_TAC [IMP_IMP]))
       (GEN_REWRITE_TAC LAND_CONV [GSYM EVENTUALLY_AND]))),5,4,3,49;
    (real_lt (real_of_num 0) (real_div b (real_of_num 2))
    ==> eventually
    (\x.
    !n.
        P n
        ==> real_lt (vector_norm (vector_sub (f n x) (l n)))
            (real_div b (real_of_num 2)))
    net)
    ==> eventually
    (\x.
    !n.
       P n
       ==> real_le (real_div b (real_of_num 2)) (vector_norm (f n x)))
    net [51]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_HALF]),5,4,3,50;
    eventually
    (\x. !n. P n ==> real_le (real_div b (real_of_num 2)) (vector_norm (f n x)))
    net [52]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "b / &2")))),6,5,4,3,51;
    real_lt (real_of_num 0)
    (real_mul e (real_div (real_pow b 2) (real_of_num 2))) [53]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [REAL_HALF; REAL_POW_LT; REAL_LT_MUL]),5,4,3;
    eventually
    (\x.
    !n.
    P n
    ==> real_lt (vector_norm (vector_sub (f n x) (l n)))
       (real_mul e (real_div (real_pow b 2) (real_of_num 2))))
    net [54]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),6,5,4,3,53;
    eventually
    (\x. !n. P n ==> real_le (real_div b (real_of_num 2)) (vector_norm (f n x)))
    net /\
    eventually
    (\x.
    !n.
    P n
    ==> real_lt (vector_norm (vector_sub (f n x) (l n)))
       (real_mul e (real_div (real_pow b 2) (real_of_num 2))))
    net [55]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,52,54;
    eventually
    (\x.
    (!n. P n ==> real_le b (vector_norm (l n))) /\
    (!n. P n ==> real_le (real_div b (real_of_num 2)) (vector_norm (f n x))) /\
    (!n.
    P n
    ==> real_lt (vector_norm (vector_sub (f n x) (l n)))
        (real_mul e (real_div (real_pow b 2) (real_of_num 2)))))
    net [56]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EVENTUALLY_AND]),6,5,4,3,55;
    (!x.
    (!n. P n ==> real_le b (vector_norm (l n))) /\
    (!n. P n ==> real_le (real_div b (real_of_num 2)) (vector_norm (f n x))) /\
    (!n.
    P n
    ==> real_lt (vector_norm (vector_sub (f n x) (l n)))
        (real_mul e (real_div (real_pow b 2) (real_of_num 2))))
    ==> (!n.
        P n
        ==> real_lt
            (vector_norm
            (vector_sub (complex_inv (f n x)) (complex_inv (l n))))
            e)) /\
    eventually
    (\x.
    (!n. P n ==> real_le b (vector_norm (l n))) /\
    (!n. P n ==> real_le (real_div b (real_of_num 2)) (vector_norm (f n x))) /\
    (!n.
    P n
    ==> real_lt (vector_norm (vector_sub (f n x) (l n)))
        (real_mul e (real_div (real_pow b 2) (real_of_num 2)))))
    net [57]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,7,56;
    (!x.
    (!n.
    (P n ==> real_le b (vector_norm (l n))) /\
    (P n
     ==> real_le (real_div b (real_of_num 2)) (vector_norm (f n x))) /\
    (P n
     ==> real_lt (vector_norm (vector_sub (f n x) (l n)))
         (real_mul e (real_div (real_pow b 2) (real_of_num 2)))))
    ==> (!n.
        P n
        ==> real_lt
            (vector_norm
            (vector_sub (complex_inv (f n x)) (complex_inv (l n))))
            e)) /\
    eventually
    (\x.
    !n.
    (P n ==> real_le b (vector_norm (l n))) /\
    (P n ==> real_le (real_div b (real_of_num 2)) (vector_norm (f n x))) /\
    (P n
    ==> real_lt (vector_norm (vector_sub (f n x) (l n)))
        (real_mul e (real_div (real_pow b 2) (real_of_num 2)))))
    net [58]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_AND_THM]),6,5,4,3,57;
    (!x.
    (\x.
    !n.
        P n
        ==> real_le b (vector_norm (l n)) /\
            real_le (real_div b (real_of_num 2)) (vector_norm (f n x)) /\
            real_lt (vector_norm (vector_sub (f n x) (l n)))
            (real_mul e (real_div (real_pow b 2) (real_of_num 2))))
    x
    ==> (\x.
        !n.
            P n
            ==> real_lt
                (vector_norm
                (vector_sub (complex_inv (f n x)) (complex_inv (l n))))
                e)
    x) /\
    eventually
    (\x.
    !n.
    P n
    ==> real_le b (vector_norm (l n)) /\
       real_le (real_div b (real_of_num 2)) (vector_norm (f n x)) /\
       real_lt (vector_norm (vector_sub (f n x) (l n)))
       (real_mul e (real_div (real_pow b 2) (real_of_num 2))))
    net [59]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "(p ==> q /\\ r) <=> (p ==> q) /\\ (p ==> r)")])),6,5,4,3,58;
    ?p.
    (!x.
    p x
    ==> (\x.
            !n.
                P n
                ==> real_lt
                    (vector_norm
                    (vector_sub (complex_inv (f n x))
                    (complex_inv (l n))))
                    e)
       x) /\
    eventually p net [60]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\x. !n. P n ==> b <= norm(l n) /\\\n                    b / &2 <= norm((f:B->A->complex) n x) /\\\n                    norm(f n x - l n) < e * b pow 2 / &2"))),6,5,4,3,59;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC EVENTUALLY_MONO),6,5,4,3,60;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let UNIFORM_LIM_COMPLEX_DIV = Miz3_inline.prove
 (`!net:(A)net P f g l m b1 b2.
        eventually (\x. !n. P n ==> norm(l n) <= b1) net /\
        &0 < b2 /\ eventually (\x. !n. P n ==> b2 <= norm(m n)) net /\
        (!e. &0 < e
             ==> eventually (\x. !n:B. P n ==> norm(f n x - l n) < e) net) /\
        (!e. &0 < e
             ==> eventually (\x. !n. P n ==> norm(g n x - m n) < e) net)
        ==> !e. &0 < e
                ==> eventually
                     (\x. !n. P n
                              ==> norm(f n x / g n x - l n / m n) < e)
                     net`,
  ("@binding:Multivariate/canal.ml:281:4:UNIFORM_LIM_COMPLEX_DIV:0", {miz|!(net:(A)net) (P:B->bool) f g l m b1 b2. (eventually (\x. forall n. P n ==> norm (l n) <= b1) net /\
&0 < b2 /\
eventually (\x. forall n. P n ==> b2 <= norm (m n)) net /\
(forall e.
     &0 < e
     ==> eventually (\x. forall n. P n ==> norm (f n x - l n) < e) net) /\
(forall e.
     &0 < e
     ==> eventually (\x. forall n. P n ==> norm (g n x - m n) < e) net)
==> (forall e.
         &0 < e
         ==> eventually
             (\x.
                  forall n.
                      P n ==> norm (f n x / g n x - l n / m n) < e)
             net))
proof
  let net be (A)net;
  let P be B->bool;
  let f g be B->A->real^2;
  let l m be B->real^2;
  let b1 b2 be real;
  assume eventually (\x. forall n. P n ==> norm (l n) <= b1) net /\
  &0 < b2 /\
  eventually (\x. forall n. P n ==> b2 <= norm (m n)) net /\
  (forall e.
       &0 < e
       ==> eventually (\x. forall n. P n ==> norm (f n x - l n) < e) net) /\
  (forall e.
       &0 < e
       ==> eventually (\x. forall n. P n ==> norm (g n x - m n) < e) net) [hyp];
  eventually (\x. forall n. P n ==> norm (inv (m n)) <= inv b2) net /\
  (forall e.
       &0 < e
       ==> eventually
           (\x. forall n. P n ==> norm (inv (g n x) - inv (m n)) < e)
           net) [sufficient4]
  proof
    thus eventually (\x. forall n. P n ==> norm (inv (m n)) <= inv b2) net
    proof
      now [sufficient6]
        assume &0 < b2 [hyp2];
        thus eventually (\x. forall n. P n ==> b2 <= norm (m n)) net
        ==> eventually (\x. forall n. P n ==> norm (inv (m n)) <= inv b2) net
        proof
          forall (x :A).
              (\(x :A). forall n. P n ==> b2 <= norm (m n)) (x :A)
              ==> (\(x :A). forall n. P n ==> norm (inv (m n)) <= inv b2) (x :A) [sufficient7]
          proof
            let x be A;
            forall n.
                (P n ==> b2 <= norm (m n)) ==> P n ==> norm (inv (m n)) <= inv b2 [sufficient9]
            proof
              let n be B;
              assume P n ==> b2 <= norm (m n) [hyp3];
              assume P n [hyp4];
              &0 < b2 /\ b2 <= norm (m n) [sufficient11] by ASM_SIMP_TAC [], hyp2, hyp3, hyp4;
              inv (norm (m n)) <= inv b2 [sufficient10] by MATCH_MP_TAC REAL_LE_INV2, sufficient11;
            qed by REWRITE_TAC [COMPLEX_NORM_INV], sufficient10;
            (forall n. P n ==> b2 <= norm (m n))
            ==> (forall n. P n ==> norm (inv (m n)) <= inv b2) [sufficient8] by MATCH_MP_TAC MONO_FORALL, sufficient9;
          qed by REWRITE_TAC [], sufficient8;
        qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] EVENTUALLY_MONO), sufficient7;
      end;
    qed by FIRST_X_ASSUM
      ((o) (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC CONJUNCT1)) CONJUNCT2), hyp, sufficient6;
    thus forall e.
        &0 < e
        ==> eventually
            (\x. forall n. P n ==> norm (inv (g n x) - inv (m n)) < e)
            net
    proof
      exists b.
          (forall e.
               &0 < e
               ==> eventually (\x. forall n. P n ==> norm (g n x - m n) < e)
                   net) /\
          &0 < b /\
          eventually (\x. forall n. P n ==> b <= norm (m n)) net [sufficient5]
      proof
        take b2;
      qed by ASM_REWRITE_TAC [], hyp;
    qed by MATCH_MP_TAC UNIFORM_LIM_COMPLEX_INV, sufficient5;
  end;
  eventually (\x. forall n. P n ==> norm (l n) <= b1) net /\
  eventually (\x. forall n. P n ==> norm (inv (m n)) <= inv b2) net /\
  (forall e.
       &0 < e
       ==> eventually (\x. forall n. P n ==> norm (f n x - l n) < e) net) /\
  (forall e.
       &0 < e
       ==> eventually
           (\x. forall n. P n ==> norm (inv (g n x) - inv (m n)) < e)
           net) [sufficient3] by ASM_REWRITE_TAC [], hyp, sufficient4;
  exists b1 b2.
      eventually (\x. forall n. P n ==> norm (l n) <= b1) net /\
      eventually (\x. forall n. P n ==> norm (inv (m n)) <= b2) net /\
      (forall e.
           &0 < e
           ==> eventually (\x. forall n. P n ==> norm (f n x - l n) < e)
               net) /\
      (forall e.
           &0 < e
           ==> eventually
               (\x. forall n. P n ==> norm (inv (g n x) - inv (m n)) < e)
               net) [sufficient2] by MAP_EVERY EXISTS_TAC [`b1:real`; `inv(b2):real`], hyp, sufficient3;
  forall e.
      &0 < e
      ==> eventually
          (\x.
               forall n.
                   P n
                   ==> norm (f n x * inv (g n x) - l n * inv (m n)) < e)
          net [sufficient] by MATCH_MP_TAC UNIFORM_LIM_COMPLEX_MUL, sufficient2;
qed by REWRITE_TAC [complex_div], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The usual non-uniform versions.                                           *)
(* ------------------------------------------------------------------------- *)

let LIM_COMPLEX_MUL = Miz3_inline.prove
 (`!net:(A)net f g l m.
         (f --> l) net /\ (g --> m) net ==> ((\x. f x * g x) --> l * m) net`,
  ("@binding:Multivariate/canal.ml:311:4:LIM_COMPLEX_MUL:0", {miz|!(net:(A)net) f g l m. ((f --> l) net /\ (g --> m) net ==> ((\x. f x * g x) --> l * m) net) by SIMP_TAC [LIM_BILINEAR; BILINEAR_COMPLEX_MUL];
|miz}));;

let LIM_COMPLEX_INV = Miz3_inline.prove
 (`!net:(A)net f g l m.
         (f --> l) net /\ ~(l = Cx(&0)) ==> ((\x. inv(f x)) --> inv(l)) net`,
  ("@binding:Multivariate/canal.ml:316:4:LIM_COMPLEX_INV:0", {miz|!(net:(A)net) f (g:?1666905) l (m:?1666913). ((f --> l) net /\ ~(l = Cx (&0)) ==> ((\x. inv (f x)) --> inv l) net)
proof
  let net be (A)net;
  let f be A->real^2;
  let g be ?1666905;
  let l be real^2;
  let m be ?1666913;
  assume (f --> l) net /\ ~(l = Cx (&0)) [hyp];
  ((forall e.
        &0 < e
        ==> eventually
            (\x.
                 forall (n :one).
                     (\x. true) (n :one)
                     ==> norm
                         ((\(n :one). f) (n :one) x -
                          (\(n :one). l) (n :one)) <
                         e)
            net) /\
   &0 < norm l /\
   eventually
   (\x.
        forall (n :one).
            (\x. true) (n :one)
            ==> norm l <= norm ((\(n :one). l) (n :one)))
   net
   ==> (forall e.
            &0 < e
            ==> eventually
                (\x.
                     forall (n :one).
                         (\x. true) (n :one)
                         ==> norm
                             (inv ((\(n :one). f) (n :one) x) -
                              inv ((\(n :one). l) (n :one))) <
                             e)
                net))
  ==> ((\x. inv (f x)) --> inv l) net [sufficient] by ASM_REWRITE_TAC [REAL_LE_REFL; EVENTUALLY_TRUE; GSYM dist; GSYM tendsto; COMPLEX_NORM_NZ], hyp;
qed by MP_TAC
  (ISPECL
     [`net:(A)net`;
     `\x:one. T`;
     `\n:one. (f:A->complex)`;
     `\n:one. (l:complex)`;
     `norm(l:complex)`] UNIFORM_LIM_COMPLEX_INV), hyp, sufficient;
|miz}));;

let LIM_COMPLEX_DIV = Miz3_inline.prove
 (`!net:(A)net f g l m.
         (f --> l) net /\ (g --> m) net /\ ~(m = Cx(&0))
         ==> ((\x. f x / g x) --> l / m) net`,
  ("@binding:Multivariate/canal.ml:328:4:LIM_COMPLEX_DIV:0", {miz|!(net:(A)net) f g l m. ((f --> l) net /\ (g --> m) net /\ ~(m = Cx (&0))
==> ((\x. f x / g x) --> l / m) net)
proof
  let net be (A)net;
  let f g be A->real^2;
  let l m be real^2;
  assume (f --> l) net /\ (g --> m) net /\ ~(m = Cx (&0)) [hyp];
  (f --> l) net /\ ((\x. inv (g x)) --> inv m) net [sufficient2] by ASM_SIMP_TAC [LIM_COMPLEX_INV], hyp;
  ((\x. f x * inv (g x)) --> l * inv m) net [sufficient] by MATCH_MP_TAC LIM_COMPLEX_MUL, sufficient2;
qed by REWRITE_TAC [complex_div], sufficient;
|miz}));;

let LIM_COMPLEX_POW = Miz3_inline.prove
 (`!net:(A)net f l n.
         (f --> l) net ==> ((\x. f(x) pow n) --> l pow n) net`,
  ("@binding:Multivariate/canal.ml:335:4:LIM_COMPLEX_POW:0", {miz|!(net:(A)net) f l n. ((f --> l) net ==> ((\x. f x pow n) --> l pow n) net)
proof
  forall net (f :A->real^2) l.
      ((f :A->real^2) --> l) net
      ==> (forall n. ((\x. (f :A->real^2) x pow n) --> l pow n) net) [sufficient]
  proof
    let net be (A)net;
    let f be A->real^2;
    let l be real^2;
    assume (f --> l) net [hyp];
    ((\x. f x pow 0) --> l pow 0) net [base] by ASM_SIMP_TAC [LIM_COMPLEX_MUL; complex_pow; LIM_CONST];
    now [step]
      let n be num;
      assume ((\x. f x pow n) --> l pow n) net [hyp2];
      thus ((\x. f x pow SUC n) --> l pow SUC n) net by ASM_SIMP_TAC [LIM_COMPLEX_MUL; complex_pow; LIM_CONST], hyp, hyp2;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let LIM_COMPLEX_LMUL = Miz3_inline.prove
 (`!f l c. (f --> l) net ==> ((\x. c * f x) --> c * l) net`,
  ("@binding:Multivariate/canal.ml:341:4:LIM_COMPLEX_LMUL:0", {miz|parameter net be (?1667069)net;
forall f l c. (f --> l) net ==> ((\x. c * f x) --> c * l) net by SIMP_TAC [LIM_COMPLEX_MUL; LIM_CONST];
|miz}));;

let LIM_COMPLEX_RMUL = Miz3_inline.prove
 (`!f l c. (f --> l) net ==> ((\x. f x * c) --> l * c) net`,
  ("@binding:Multivariate/canal.ml:345:4:LIM_COMPLEX_RMUL:0", {miz|parameter net be (?1667103)net;
forall f l c. (f --> l) net ==> ((\x. f x * c) --> l * c) net by SIMP_TAC [LIM_COMPLEX_MUL; LIM_CONST];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Mapping real limits between C and R^1.                                    *)
(* ------------------------------------------------------------------------- *)

let LIM_CX_LIFT = Miz3_inline.prove
 (`!net f l.
     ((\x. Cx(f x)) --> Cx l) net <=> ((\x. lift(f x)) --> lift l) net`,
  ("@binding:Multivariate/canal.ml:353:4:LIM_CX_LIFT:0", {miz|!(net:(?1667140)net) f l. (((\x. Cx (f x)) --> Cx l) net <=> ((\x. lift (f x)) --> lift l) net) by REWRITE_TAC [tendsto; DIST_LIFT; DIST_CX];
|miz}));;

let SERIES_CX_LIFT = Miz3_inline.prove
 (`!f s x.
     ((\x. Cx(f x)) sums (Cx x)) s <=> ((\x. lift(f x)) sums (lift x)) s`,
  ("@binding:Multivariate/canal.ml:358:4:SERIES_CX_LIFT:0", {miz|forall f s x.
    ((\x. Cx (f x)) sums Cx x) s <=> ((\x. lift (f x)) sums lift x) s by (SIMP_TAC [sums; LIM_CX_LIFT; VSUM_CX; FINITE_INTER; FINITE_NUMSEG] THEN REWRITE_TAC [REWRITE_RULE [o_DEF] (GSYM LIFT_SUM)]);
|miz}));;

let LIM_INFINITY_POSINFINITY_CX = Miz3_inline.prove
 (`!f l:real^N. (f --> l) at_infinity ==> ((f o Cx) --> l) at_posinfinity`,
  ("@binding:Multivariate/canal.ml:364:4:LIM_INFINITY_POSINFINITY_CX:0", {miz|!(f:real^2->real^N) l. ((f --> l) at_infinity ==> (f o Cx --> l) at_posinfinity)
proof
  forall (f :real^2->real^N) l.
      (forall e.
           &0 < e
           ==> (exists b.
                    forall x.
                        norm x >= b
                        ==> dist ((f :real^2->real^N) x,l) < e))
      ==> (forall e.
               &0 < e
               ==> (exists b.
                        forall x.
                            x >= b
                            ==> dist ((f :real^2->real^N) (Cx x),l) < e)) [sufficient] by MESON_TAC [COMPLEX_NORM_CX; REAL_ARITH `x >= b ==> abs(x) >= b`];
qed by REWRITE_TAC [LIM_AT_INFINITY; LIM_AT_POSINFINITY; o_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Special cases of null limits.                                             *)
(* ------------------------------------------------------------------------- *)

let LIM_NULL_COMPLEX = Miz3_inline.prove
 (`!net f. (f --> l) net <=> ((\x. f x - l) --> Cx(&0)) net`,
  ("@binding:Multivariate/canal.ml:373:4:LIM_NULL_COMPLEX:0", {miz|parameter l be real^2;
!(net:(?1667239)net) f. ((f --> l) net <=> ((\x. f x - l) --> Cx (&0)) net) by REWRITE_TAC [GSYM COMPLEX_VEC_0; GSYM LIM_NULL];
|miz}));;

let LIM_NULL_COMPLEX_NORM = Miz3_inline.prove
 (`!net f. (f --> Cx(&0)) net <=> ((\x. Cx(norm(f x))) --> Cx(&0)) net`,
  ("@binding:Multivariate/canal.ml:377:4:LIM_NULL_COMPLEX_NORM:0", {miz|!(net:(?1667272)net) f. ((f --> Cx (&0)) net <=> ((\x. Cx (norm (f x))) --> Cx (&0)) net)
proof
  forall net (f :?1667272->real^2).
      ((f :?1667272->real^2) --> vec 0) net <=>
      ((\x. Cx (norm ((f :?1667272->real^2) x))) --> vec 0) net [sufficient] by (ONCE_REWRITE_TAC [LIM_NULL_NORM] THEN REWRITE_TAC [COMPLEX_NORM_CX; REAL_ABS_NORM]);
qed by REWRITE_TAC [GSYM COMPLEX_VEC_0], sufficient;
|miz}));;

let LIM_NULL_COMPLEX_NEG = Miz3_inline.prove
 (`!net f. (f --> Cx(&0)) net ==> ((\x. --(f x)) --> Cx(&0)) net`,
  ("@binding:Multivariate/canal.ml:383:4:LIM_NULL_COMPLEX_NEG:0", {miz|!(net:(?1667306)net) f. ((f --> Cx (&0)) net ==> ((\x. --f x) --> Cx (&0)) net)
proof
  let net be (?1667306)net;
  let f be ?1667306->real^2;
qed by (DISCH_THEN ((o) MP_TAC (MATCH_MP LIM_NEG)) THEN REWRITE_TAC [COMPLEX_NEG_0]);
|miz}));;

let LIM_NULL_COMPLEX_ADD = Miz3_inline.prove
 (`!net f g. (f --> Cx(&0)) net /\ (g --> Cx(&0)) net
             ==> ((\x. f x + g x) --> Cx(&0)) net`,
  ("@binding:Multivariate/canal.ml:388:4:LIM_NULL_COMPLEX_ADD:0", {miz|!(net:(?1667354)net) f g. ((f --> Cx (&0)) net /\ (g --> Cx (&0)) net
==> ((\x. f x + g x) --> Cx (&0)) net)
proof
  let net be (?1667354)net;
  let f g be ?1667354->real^2;
qed by (DISCH_THEN ((o) MP_TAC (MATCH_MP LIM_ADD)) THEN REWRITE_TAC [COMPLEX_ADD_LID]);
|miz}));;

let LIM_NULL_COMPLEX_SUB = Miz3_inline.prove
 (`!net f g. (f --> Cx(&0)) net /\ (g --> Cx(&0)) net
             ==> ((\x. f x - g x) --> Cx(&0)) net`,
  ("@binding:Multivariate/canal.ml:395:4:LIM_NULL_COMPLEX_SUB:0", {miz|!(net:(?1667402)net) f g. ((f --> Cx (&0)) net /\ (g --> Cx (&0)) net
==> ((\x. f x - g x) --> Cx (&0)) net)
proof
  let net be (?1667402)net;
  let f g be ?1667402->real^2;
qed by (DISCH_THEN ((o) MP_TAC (MATCH_MP LIM_SUB)) THEN REWRITE_TAC [COMPLEX_SUB_REFL]);
|miz}));;

let LIM_NULL_COMPLEX_MUL = Miz3_inline.prove
 (`!net f g. (f --> Cx(&0)) net /\ (g --> Cx(&0)) net
             ==> ((\x. f x * g x) --> Cx(&0)) net`,
  ("@binding:Multivariate/canal.ml:402:4:LIM_NULL_COMPLEX_MUL:0", {miz|!(net:(?1667450)net) f g. ((f --> Cx (&0)) net /\ (g --> Cx (&0)) net
==> ((\x. f x * g x) --> Cx (&0)) net)
proof
  let net be (?1667450)net;
  let f g be ?1667450->real^2;
qed by (DISCH_THEN ((o) MP_TAC (MATCH_MP LIM_COMPLEX_MUL)) THEN REWRITE_TAC [COMPLEX_MUL_LZERO]);
|miz}));;

let LIM_NULL_COMPLEX_LMUL = Miz3_inline.prove
 (`!net f c. (f --> Cx(&0)) net ==> ((\x. c * f x) --> Cx(&0)) net`,
  ("@binding:Multivariate/canal.ml:409:4:LIM_NULL_COMPLEX_LMUL:0", {miz|!(net:(?1667500)net) f c. ((f --> Cx (&0)) net ==> ((\x. c * f x) --> Cx (&0)) net)
proof
  let net be (?1667500)net;
  let f be ?1667500->real^2;
  let c be real^2;
  assume (f --> Cx (&0)) net [hyp];
qed by (SUBST1_TAC (COMPLEX_RING `Cx(&0) = c * Cx(&0)`) THEN ASM_SIMP_TAC [LIM_COMPLEX_LMUL]), hyp;
|miz}));;

let LIM_NULL_COMPLEX_RMUL = Miz3_inline.prove
 (`!net f c. (f --> Cx(&0)) net ==> ((\x. f x * c) --> Cx(&0)) net`,
  ("@binding:Multivariate/canal.ml:414:4:LIM_NULL_COMPLEX_RMUL:0", {miz|!(net:(?1667550)net) f c. ((f --> Cx (&0)) net ==> ((\x. f x * c) --> Cx (&0)) net)
proof
  let net be (?1667550)net;
  let f be ?1667550->real^2;
  let c be real^2;
  assume (f --> Cx (&0)) net [hyp];
qed by (SUBST1_TAC (COMPLEX_RING `Cx(&0) = Cx(&0) * c`) THEN ASM_SIMP_TAC [LIM_COMPLEX_RMUL]), hyp;
|miz}));;

let LIM_NULL_COMPLEX_POW = Miz3_inline.prove
 (`!net f n. (f --> Cx(&0)) net /\ ~(n = 0)
             ==> ((\x. (f x) pow n) --> Cx(&0)) net`,
  ("@binding:Multivariate/canal.ml:419:4:LIM_NULL_COMPLEX_POW:0", {miz|!(net:(?1667594)net) f n. ((f --> Cx (&0)) net /\ ~(n = 0) ==> ((\x. f x pow n) --> Cx (&0)) net)
proof
  let net be (?1667594)net;
  let f be ?1667594->real^2;
  let n be num;
  assume (f --> Cx (&0)) net /\ ~(n = 0) [hyp];
  (f --> Cx (&0)) net [part] by MESON_TAC, hyp;
  ~(n = 0) [part2] by MESON_TAC, hyp;
  ((\x. f x pow n) --> Cx (&0) pow n) net
  ==> ((\x. f x pow n) --> Cx (&0)) net [sufficient] by ASM_REWRITE_TAC [COMPLEX_POW_ZERO], part2;
qed by FIRST_X_ASSUM
  ((o) ((o) MP_TAC (SPEC `n:num`)) (MATCH_MP LIM_COMPLEX_POW)), part, part2, sufficient;
|miz}));;

let SUMS_COMPLEX_0 = Miz3_inline.prove
 (`!f s. (!n. n IN s ==> f n = Cx(&0)) ==> (f sums Cx(&0)) s`,
  ("@binding:Multivariate/canal.ml:426:4:SUMS_COMPLEX_0:0", {miz|forall f s. (forall n. n IN s ==> f n = Cx (&0)) ==> (f sums Cx (&0)) s by REWRITE_TAC [GSYM COMPLEX_VEC_0; SUMS_0];
|miz}));;

let LIM_NULL_COMPLEX_RMUL_BOUNDED = Miz3_inline.prove
 (`!net f g B.
        (f --> Cx(&0)) net /\
        eventually (\a. f a = Cx(&0) \/ norm(g a) <= B) net
        ==> ((\z. f(z) * g(z)) --> Cx(&0)) net`,
  ("@binding:Multivariate/canal.ml:430:4:LIM_NULL_COMPLEX_RMUL_BOUNDED:0", {miz|!(net:(?1667693)net) f g B. ((f --> Cx (&0)) net /\
eventually (\a. f a = Cx (&0) \/ norm (g a) <= B) net
==> ((\z. f z * g z) --> Cx (&0)) net)
proof
  forall net (f :?1667693->real^2) (g :?1667693->real^2) B.
      ((\x. lift (norm ((f :?1667693->real^2) x))) --> vec 0) net /\
      eventually
      (\a.
           (f :?1667693->real^2) a = vec 0 \/
           norm ((g :?1667693->real^2) a) <= B)
      net
      ==> ((\x.
                norm ((f :?1667693->real^2) x) %
                lift (norm ((g :?1667693->real^2) x))) -->
           vec 0)
          net [sufficient3]
  proof
    let net be (?1667693)net;
    let f g be ?1667693->real^2;
    let B be real;
    assume ((\x. lift (norm (f x))) --> vec 0) net /\
    eventually (\a. f a = vec 0 \/ norm (g a) <= B) net [hyp];
    exists B.
        (lift o (\x. norm (f x)) --> vec 0) net /\
        eventually (\a. norm (f a) = &0 \/ norm (lift (norm (g a))) <= B)
        net [sufficient4] by (EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC [o_DEF; NORM_LIFT; REAL_ABS_NORM; NORM_EQ_0]), hyp;
  qed by MATCH_MP_TAC LIM_NULL_VMUL_BOUNDED, sufficient4;
  forall net (f :?1667693->real^2) g B.
      ((\x. lift (norm ((f :?1667693->real^2) x))) --> vec 0) net /\
      eventually (\a. (f :?1667693->real^2) a = vec 0 \/ norm (g a) <= B)
      net
      ==> ((\x. lift (norm ((\z. (f :?1667693->real^2) z * g z) x))) -->
           vec 0)
          net [sufficient2] by REWRITE_TAC [LIFT_CMUL; COMPLEX_NORM_MUL], sufficient3;
  forall net (f :?1667693->real^2) g B.
      ((f :?1667693->real^2) --> vec 0) net /\
      eventually (\a. (f :?1667693->real^2) a = vec 0 \/ norm (g a) <= B)
      net
      ==> ((\z. (f :?1667693->real^2) z * g z) --> vec 0) net [sufficient] by ONCE_REWRITE_TAC [LIM_NULL_NORM], sufficient2;
qed by REWRITE_TAC [GSYM COMPLEX_VEC_0], sufficient;
|miz}));;

let LIM_NULL_COMPLEX_LMUL_BOUNDED = Miz3_inline.prove
 (`!net f g B.
        eventually (\a. norm(f a) <= B \/ g a = Cx(&0)) net /\
        (g --> Cx(&0)) net
        ==> ((\z. f(z) * g(z)) --> Cx(&0)) net`,
  ("@binding:Multivariate/canal.ml:442:4:LIM_NULL_COMPLEX_LMUL_BOUNDED:0", {miz|!(net:(?1667759)net) f g B. (eventually (\a. norm (f a) <= B \/ g a = Cx (&0)) net /\
(g --> Cx (&0)) net
==> ((\z. f z * g z) --> Cx (&0)) net)
proof
  forall net f (g :?1667759->real^2) B.
      eventually
      (\a. (g :?1667759->real^2) a = Cx (&0) \/ norm (f a) <= B)
      net /\
      ((g :?1667759->real^2) --> Cx (&0)) net
      ==> ((\z. (g :?1667759->real^2) z * f z) --> Cx (&0)) net [sufficient]
  proof
    let net be (?1667759)net;
    let f g be ?1667759->real^2;
    let B be real;
    assume eventually (\a. g a = Cx (&0) \/ norm (f a) <= B) net /\
    (g --> Cx (&0)) net [hyp];
    exists B.
        (g --> Cx (&0)) net /\
        eventually (\a. g a = Cx (&0) \/ norm (f a) <= B) net [sufficient2] by ASM_MESON_TAC [], hyp;
  qed by MATCH_MP_TAC LIM_NULL_COMPLEX_RMUL_BOUNDED, sufficient2;
qed by ONCE_REWRITE_TAC [DISJ_SYM; COMPLEX_MUL_SYM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Bound results for real and imaginary components of limits.                *)
(* ------------------------------------------------------------------------- *)

let LIM_RE_UBOUND = Miz3_inline.prove
 (`!net:(A)net f l b.
        ~(trivial_limit net) /\ (f --> l) net /\
        eventually (\x. Re(f x) <= b) net
        ==> Re(l) <= b`,
  ("@binding:Multivariate/canal.ml:455:4:LIM_RE_UBOUND:0", {miz|!(net:(A)net) f l b. (~trivial_limit net /\
(f --> l) net /\
eventually (\x. Re (f x) <= b) net
==> Re l <= b)
proof
  forall net (f :A->real^2) l b.
      ~trivial_limit net /\
      ((f :A->real^2) --> l) net /\
      eventually (\x. (f :A->real^2) x$1 <= b) net
      ==> l$1 <= b [sufficient]
  proof
    let net be (A)net;
    let f be A->real^2;
    let l be real^2;
    let b be real;
    assume ~trivial_limit net /\ (f --> l) net /\ eventually (\x. f x$1 <= b) net [hyp];
    (~trivial_limit net /\
     (f --> l) net /\
     eventually (\x. f x$1 <= b) net /\
     1 <= 1 /\
     1 <= dimindex (:2)
     ==> l$1 <= b)
    ==> l$1 <= b [sufficient2] by ASM_REWRITE_TAC [DIMINDEX_2; ARITH], hyp;
  qed by MP_TAC
    (ISPECL
       [`net:(A)net`;
       `f:A->complex`;
       `l:complex`;
       `b:real`;
       `1`] LIM_COMPONENT_UBOUND), hyp, sufficient2;
qed by REWRITE_TAC [RE_DEF], sufficient;
|miz}));;

let LIM_RE_LBOUND = Miz3_inline.prove
 (`!net:(A)net f l b.
        ~(trivial_limit net) /\ (f --> l) net /\
        eventually (\x. b <= Re(f x)) net
        ==> b <= Re(l)`,
  ("@binding:Multivariate/canal.ml:465:4:LIM_RE_LBOUND:0", {miz|!(net:(A)net) f l b. (~trivial_limit net /\
(f --> l) net /\
eventually (\x. b <= Re (f x)) net
==> b <= Re l)
proof
  forall net (f :A->real^2) l b.
      ~trivial_limit net /\
      ((f :A->real^2) --> l) net /\
      eventually (\x. b <= (f :A->real^2) x$1) net
      ==> b <= l$1 [sufficient]
  proof
    let net be (A)net;
    let f be A->real^2;
    let l be real^2;
    let b be real;
    assume ~trivial_limit net /\ (f --> l) net /\ eventually (\x. b <= f x$1) net [hyp];
    (~trivial_limit net /\
     (f --> l) net /\
     eventually (\x. b <= f x$1) net /\
     1 <= 1 /\
     1 <= dimindex (:2)
     ==> b <= l$1)
    ==> b <= l$1 [sufficient2] by ASM_REWRITE_TAC [DIMINDEX_2; ARITH], hyp;
  qed by MP_TAC
    (ISPECL
       [`net:(A)net`;
       `f:A->complex`;
       `l:complex`;
       `b:real`;
       `1`] LIM_COMPONENT_LBOUND), hyp, sufficient2;
qed by REWRITE_TAC [RE_DEF], sufficient;
|miz}));;

let LIM_IM_UBOUND = Miz3_inline.prove
 (`!net:(A)net f l b.
        ~(trivial_limit net) /\ (f --> l) net /\
        eventually (\x. Im(f x) <= b) net
        ==> Im(l) <= b`,
  ("@binding:Multivariate/canal.ml:475:4:LIM_IM_UBOUND:0", {miz|!(net:(A)net) f l b. (~trivial_limit net /\
(f --> l) net /\
eventually (\x. Im (f x) <= b) net
==> Im l <= b)
proof
  forall net (f :A->real^2) l b.
      ~trivial_limit net /\
      ((f :A->real^2) --> l) net /\
      eventually (\x. (f :A->real^2) x$2 <= b) net
      ==> l$2 <= b [sufficient]
  proof
    let net be (A)net;
    let f be A->real^2;
    let l be real^2;
    let b be real;
    assume ~trivial_limit net /\ (f --> l) net /\ eventually (\x. f x$2 <= b) net [hyp];
    (~trivial_limit net /\
     (f --> l) net /\
     eventually (\x. f x$2 <= b) net /\
     1 <= 2 /\
     2 <= dimindex (:2)
     ==> l$2 <= b)
    ==> l$2 <= b [sufficient2] by ASM_REWRITE_TAC [DIMINDEX_2; ARITH], hyp;
  qed by MP_TAC
    (ISPECL
       [`net:(A)net`;
       `f:A->complex`;
       `l:complex`;
       `b:real`;
       `2`] LIM_COMPONENT_UBOUND), hyp, sufficient2;
qed by REWRITE_TAC [IM_DEF], sufficient;
|miz}));;

let LIM_IM_LBOUND = Miz3_inline.prove
 (`!net:(A)net f l b.
        ~(trivial_limit net) /\ (f --> l) net /\
        eventually (\x. b <= Im(f x)) net
        ==> b <= Im(l)`,
  ("@binding:Multivariate/canal.ml:485:4:LIM_IM_LBOUND:0", {miz|!(net:(A)net) f l b. (~trivial_limit net /\
(f --> l) net /\
eventually (\x. b <= Im (f x)) net
==> b <= Im l)
proof
  forall net (f :A->real^2) l b.
      ~trivial_limit net /\
      ((f :A->real^2) --> l) net /\
      eventually (\x. b <= (f :A->real^2) x$2) net
      ==> b <= l$2 [sufficient]
  proof
    let net be (A)net;
    let f be A->real^2;
    let l be real^2;
    let b be real;
    assume ~trivial_limit net /\ (f --> l) net /\ eventually (\x. b <= f x$2) net [hyp];
    (~trivial_limit net /\
     (f --> l) net /\
     eventually (\x. b <= f x$2) net /\
     1 <= 2 /\
     2 <= dimindex (:2)
     ==> b <= l$2)
    ==> b <= l$2 [sufficient2] by ASM_REWRITE_TAC [DIMINDEX_2; ARITH], hyp;
  qed by MP_TAC
    (ISPECL
       [`net:(A)net`;
       `f:A->complex`;
       `l:complex`;
       `b:real`;
       `2`] LIM_COMPONENT_LBOUND), hyp, sufficient2;
qed by REWRITE_TAC [IM_DEF], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Case analysis for limit of reciprocal of a function. This can be true     *)
(* degenerately, and it's a bit tiresome to show otherwise that it means     *)
(* what you expect.                                                          *)
(* ------------------------------------------------------------------------- *)

let LIM_COMPLEX_INV_NONDEGENERATE = Miz3_inline.prove
 (`!f:real^N->complex s a l.
        2 <= dimindex(:N) /\
        a IN s /\ open s /\
        f continuous_on (s DELETE a) /\
        ((inv o f) --> l) (at a)
        ==> ?t. open t /\ t SUBSET s /\
                ((!x. x IN t DELETE a ==> f x = Cx(&0)) /\ l = Cx(&0) \/
                 (!x. x IN t DELETE a ==> ~(f x = Cx(&0))))`,
  ("@binding:Multivariate/canal.ml:501:4:LIM_COMPLEX_INV_NONDEGENERATE:0", {miz|!f s (a :real^N) l.
    2 <= dimindex (:N) /\
    (a :real^N) IN s /\
    open s /\
    f continuous_on s DELETE (a :real^N) /\
    (complex_inv o f --> l) (at (a :real^N))
    ==> (?t.
             open t /\
             t SUBSET s /\
             ((!x.
                   x IN t DELETE (a :real^N)
                   ==> f x = Cx (real_of_num 0)) /\
              l = Cx (real_of_num 0) \/
              (!x.
                   x IN t DELETE (a :real^N)
                   ==> ~(f x = Cx (real_of_num 0))))) [1]
proof
  !s l a (f :real^N->real^2).
      (complex_inv o (f :real^N->real^2) --> l) (at a)
      ==> (f :real^N->real^2) continuous_on s DELETE a
      ==> open s
      ==> a IN s
      ==> 2 <= dimindex (:N)
      ==> (?t.
               open t /\
               t SUBSET s /\
               ((!x.
                     x IN t DELETE a
                     ==> (f :real^N->real^2) x = Cx (real_of_num 0)) /\
                l = Cx (real_of_num 0) \/
                (!x.
                     x IN t DELETE a
                     ==> ~((f :real^N->real^2) x = Cx (real_of_num 0))))) [2]
  proof
    let s be real^N->bool;
    let l be real^2;
    let a be real^N;
    let f be real^N->real^2;
    assume (complex_inv o f --> l) (at a) [3];
    assume f continuous_on s DELETE a [4];
    assume open s [5];
    assume a IN s [6];
    assume 2 <= dimindex (:N) [7];
    (!e.
    real_lt (real_of_num 0) e
    ==> (?z.
        real_lt (vector_norm (vector_sub z a)) e /\
        ~(z = a) /\
        f z = Cx (real_of_num 0)))
    ==> (?t.
    open t /\
    t SUBSET s /\
    ((!x. x IN t DELETE a ==> f x = Cx (real_of_num 0)) /\
    l = Cx (real_of_num 0) \/
    (!x. x IN t DELETE a ==> ~(f x = Cx (real_of_num 0))))) [8]
    proof
      assume !e.
                 real_lt (real_of_num 0) e
                 ==> (?z.
                          real_lt (vector_norm (vector_sub z a)) e /\
                          ~(z = a) /\
                          f z = Cx (real_of_num 0)) [9];
      ~(l = Cx (real_of_num 0))
      ==> ~(!e.
                real_lt (real_of_num 0) e
                ==> (?d.
                         real_lt (real_of_num 0) d /\
                         (!x.
                              real_lt (real_of_num 0) (distance (x,a)) /\
                              real_lt (distance (x,a)) d
                              ==> real_lt
                                  (distance ((complex_inv o f) x,l))
                                  e))) [10]
      proof
        assume ~(l = Cx (real_of_num 0)) [11];
        !d.
            (!x.
                 real_lt (real_of_num 0) (vector_norm (vector_sub x a)) /\
                 real_lt (vector_norm (vector_sub x a)) d
                 ==> real_lt
                     (vector_norm (vector_sub ((complex_inv o f) x) l))
                     (vector_norm l))
            ==> real_lt (real_of_num 0) d
            ==> F [12]
        proof
          let d be real;
          assume !x.
                     real_lt (real_of_num 0)
                     (vector_norm (vector_sub x a)) /\
                     real_lt (vector_norm (vector_sub x a)) d
                     ==> real_lt
                         (vector_norm
                         (vector_sub ((complex_inv o f) x) l))
                         (vector_norm l) [13];
          assume real_lt (real_of_num 0) d [14];
          !z.
              f z = Cx (real_of_num 0)
              ==> ~(z = a)
              ==> real_lt (vector_norm (vector_sub z a)) d
              ==> F [15]
          proof
            let z be real^N;
            assume f z = Cx (real_of_num 0) [16];
            assume ~(z = a) [17];
            assume real_lt (vector_norm (vector_sub z a)) d [18];
            ~real_lt (vector_norm (vector_sub (Cx (real_of_num 0)) l))
             (vector_norm l) [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [COMPLEX_SUB_LZERO; NORM_NEG; REAL_LT_REFL]),7,6,5,4,11,14,18,17,16;
            (real_lt (real_of_num 0) (vector_norm (vector_sub z a)) /\
             real_lt (vector_norm (vector_sub z a)) d
             ==> real_lt
                 (vector_norm (vector_sub ((complex_inv o f) z) l))
                 (vector_norm l))
            ==> F [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NORM_POS_LT; o_THM; VECTOR_SUB_EQ; COMPLEX_INV_0]),7,6,5,4,11,14,18,17,16,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "z:real^N")))),7,6,5,4,11,14,13,18,17,16,20;
          ~(?z.
                real_lt (vector_norm (vector_sub z a)) d /\
                ~(z = a) /\
                f z = Cx (real_of_num 0)) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "z:real^N") STRIP_ASSUME_TAC)),7,6,5,4,11,14,13,15;
          (real_lt (real_of_num 0) d
           ==> (?z.
                    real_lt (vector_norm (vector_sub z a)) d /\
                    ~(z = a) /\
                    f z = Cx (real_of_num 0)))
          ==> F [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,11,14,13,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "d:real")))),7,6,5,4,9,11,14,13,22;
        ~(?d.
              real_lt (real_of_num 0) d /\
              (!x.
                   real_lt (real_of_num 0)
                   (vector_norm (vector_sub x a)) /\
                   real_lt (vector_norm (vector_sub x a)) d
                   ==> real_lt
                       (vector_norm
                       (vector_sub ((complex_inv o f) x) l))
                       (vector_norm l))) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:real") STRIP_ASSUME_TAC)),7,6,5,4,9,11,12;
        (real_lt (real_of_num 0) (vector_norm l)
         ==> (?d.
                  real_lt (real_of_num 0) d /\
                  (!x.
                       real_lt (real_of_num 0) (distance (x,a)) /\
                       real_lt (distance (x,a)) d
                       ==> real_lt (distance ((complex_inv o f) x,l))
                           (vector_norm l))))
        ==> F [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [COMPLEX_NORM_NZ; dist]),7,6,5,4,9,11,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "norm(l:complex)")))),7,6,5,4,9,11,24;
      (!e.
           real_lt (real_of_num 0) e
           ==> (?d.
                    real_lt (real_of_num 0) d /\
                    (!x.
                         real_lt (real_of_num 0) (distance (x,a)) /\
                         real_lt (distance (x,a)) d
                         ==> real_lt (distance ((complex_inv o f) x,l))
                             e)))
      ==> l = Cx (real_of_num 0) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),7,6,5,4,9,10;
      l = Cx (real_of_num 0) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [LIM_AT]))),7,6,5,4,3,9,25;
      (!e.
           real_lt (real_of_num 0) e
           ==> (?z.
                    real_lt (vector_norm (vector_sub z a)) e /\
                    ~(z = a) /\
                    f z = Cx (real_of_num 0)))
      ==> (complex_inv o f --> Cx (real_of_num 0)) (at a)
      ==> (?t.
               open t /\
               t SUBSET s /\
               ((!x. x IN t DELETE a ==> f x = Cx (real_of_num 0)) /\
                Cx (real_of_num 0) = Cx (real_of_num 0) \/
                (!x. x IN t DELETE a ==> ~(f x = Cx (real_of_num 0))))) [27]
      proof
        assume !e.
                   real_lt (real_of_num 0) e
                   ==> (?z.
                            real_lt (vector_norm (vector_sub z a)) e /\
                            ~(z = a) /\
                            f z = Cx (real_of_num 0)) [28];
        assume (complex_inv o f --> Cx (real_of_num 0)) (at a) [29];
        !d.
            (!x.
                 real_lt (real_of_num 0) (vector_norm (vector_sub x a)) /\
                 real_lt (vector_norm (vector_sub x a)) d
                 ==> real_lt (vector_norm (complex_inv (f x)))
                     (real_of_num 1))
            ==> real_lt (real_of_num 0) d
            ==> (?e.
                     real_lt (real_of_num 0) e /\
                     (!z.
                          real_lt (vector_norm (vector_sub z a)) e /\
                          ~(z = a)
                          ==> z IN s /\
                              (f z = Cx (real_of_num 0) \/
                               real_ge (vector_norm (f z))
                               (real_of_num 1)))) [30]
        proof
          let d be real;
          assume !x.
                     real_lt (real_of_num 0)
                     (vector_norm (vector_sub x a)) /\
                     real_lt (vector_norm (vector_sub x a)) d
                     ==> real_lt (vector_norm (complex_inv (f x)))
                         (real_of_num 1) [31];
          assume real_lt (real_of_num 0) d [32];
          !e.
              (!x'.
                   real_lt (vector_norm (vector_sub x' a)) e
                   ==> x' IN s)
              ==> real_lt (real_of_num 0) e
              ==> (?e.
                       real_lt (real_of_num 0) e /\
                       (!z.
                            real_lt (vector_norm (vector_sub z a)) e /\
                            ~(z = a)
                            ==> z IN s /\
                                (f z = Cx (real_of_num 0) \/
                                 real_ge (vector_norm (f z))
                                 (real_of_num 1)))) [33]
          proof
            let e be real;
            assume !x'.
                       real_lt (vector_norm (vector_sub x' a)) e
                       ==> x' IN s [34];
            assume real_lt (real_of_num 0) e [35];
            !z.
                (real_lt (vector_norm (vector_sub z a)) d /\
                 real_lt (vector_norm (vector_sub z a)) e) /\
                ~(z = a)
                ==> f z = Cx (real_of_num 0) \/
                    real_ge (vector_norm (f z)) (real_of_num 1) [36]
            proof
              let z be real^N;
              (real_lt (vector_norm (vector_sub z a)) d /\
               real_lt (vector_norm (vector_sub z a)) e) /\
              ~(z = a)
              ==> f z = Cx (real_of_num 0) \/
                  real_ge (vector_norm (f z)) (real_of_num 1) [37]
              proof
                assume (real_lt (vector_norm (vector_sub z a)) d /\
                        real_lt (vector_norm (vector_sub z a)) e) /\
                       ~(z = a) [38];
                ~(f z = Cx (real_of_num 0))
                ==> real_ge (vector_norm (f z)) (real_of_num 1) [39]
                proof
                  assume ~(f z = Cx (real_of_num 0)) [40];
                  z IN s
                  ==> real_lt (vector_norm (complex_inv (f z)))
                      (real_of_num 1)
                  ==> real_ge (vector_norm (f z)) (real_of_num 1) [41]
                  proof
                    assume z IN s [42];
                    assume real_lt (vector_norm (complex_inv (f z)))
                           (real_of_num 1) [43];
                    real_lt (real_of_num 0)
                    (vector_norm (complex_inv (f z))) [44]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [NORM_POS_LT; COMPLEX_INV_EQ_0; COMPLEX_VEC_0]),7,6,4,28,32,35,38,40,43,42;
                    real_lt (real_of_num 0)
                    (real_inv (vector_norm (f z))) /\
                    real_le (real_inv (vector_norm (f z)))
                    (real_of_num 1) [45]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM COMPLEX_NORM_INV; REAL_LT_IMP_LE]),7,6,4,28,32,35,38,40,43,42,44;
                    real_le (real_inv (real_of_num 1))
                    (real_inv (real_inv (vector_norm (f z)))) [46]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),7,6,4,28,32,35,38,40,43,42,45;
                    real_le (real_inv (real_of_num 1))
                    (vector_norm (f z)) [47]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV]),7,6,4,28,32,35,38,40,43,42,46;
                    real_ge (vector_norm (f z))
                    (real_inv (real_of_num 1)) [48]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_ge]),7,6,4,28,32,35,38,40,43,42,47;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (REAL_ARITH (parse_term "&1 = inv(&1)"))),7,6,4,28,32,35,38,40,43,42,48;
                  real_lt (vector_norm (complex_inv (f z)))
                  (real_of_num 1)
                  ==> z IN s
                  ==> real_ge (vector_norm (f z)) (real_of_num 1) [49]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT DISCH_TAC),7,6,4,28,32,35,38,40,41;
                  (real_lt (real_of_num 0)
                   (vector_norm (vector_sub z a)) /\
                   real_lt (vector_norm (vector_sub z a)) d
                   ==> real_lt (vector_norm (complex_inv (f z)))
                       (real_of_num 1))
                  ==> (real_lt (vector_norm (vector_sub z a)) e
                       ==> z IN s)
                  ==> real_ge (vector_norm (f z)) (real_of_num 1) [50]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NORM_POS_LT; VECTOR_SUB_EQ]),7,6,4,28,32,35,38,40,49;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "z:real^N"))))),7,6,4,28,32,31,35,34,38,40,50;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "p \\/ q <=> ~p ==> q")]),7,6,4,28,32,31,35,34,38,39;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),7,6,4,28,32,31,35,34,37;
            real_lt (real_of_num 0) (real_min d e) /\
            (!z.
                 real_lt (vector_norm (vector_sub z a)) (real_min d e) /\
                 ~(z = a)
                 ==> z IN s /\
                     (f z = Cx (real_of_num 0) \/
                      real_ge (vector_norm (f z)) (real_of_num 1))) [51]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_MIN]),7,6,4,28,32,31,35,34,36;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "min d e:real")),7,6,4,28,32,31,35,34,51;
          (?e.
               real_lt (real_of_num 0) e /\
               (!x'.
                    real_lt (vector_norm (vector_sub x' a)) e
                    ==> x' IN s))
          ==> (?e.
                   real_lt (real_of_num 0) e /\
                   (!z.
                        real_lt (vector_norm (vector_sub z a)) e /\
                        ~(z = a)
                        ==> z IN s /\
                            (f z = Cx (real_of_num 0) \/
                             real_ge (vector_norm (f z))
                             (real_of_num 1)))) [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "e:real") STRIP_ASSUME_TAC)),7,6,4,28,32,31,33;
          (a IN s
           ==> (?e.
                    real_lt (real_of_num 0) e /\
                    (!x'. real_lt (distance (x',a)) e ==> x' IN s)))
          ==> (?e.
                   real_lt (real_of_num 0) e /\
                   (!z.
                        real_lt (vector_norm (vector_sub z a)) e /\
                        ~(z = a)
                        ==> z IN s /\
                            (f z = Cx (real_of_num 0) \/
                             real_ge (vector_norm (f z))
                             (real_of_num 1)))) [53]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [dist]),7,6,4,28,32,31,52;
          (!x.
               x IN s
               ==> (?e.
                        real_lt (real_of_num 0) e /\
                        (!x'. real_lt (distance (x',x)) e ==> x' IN s)))
          ==> (?e.
                   real_lt (real_of_num 0) e /\
                   (!z.
                        real_lt (vector_norm (vector_sub z a)) e /\
                        ~(z = a)
                        ==> z IN s /\
                            (f z = Cx (real_of_num 0) \/
                             real_ge (vector_norm (f z))
                             (real_of_num 1)))) [54]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "a:real^N")))),7,6,4,28,32,31,53;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [open_def]))),7,6,5,4,28,32,31,54;
        (?d.
             real_lt (real_of_num 0) d /\
             (!x.
                  real_lt (real_of_num 0)
                  (vector_norm (vector_sub x a)) /\
                  real_lt (vector_norm (vector_sub x a)) d
                  ==> real_lt (vector_norm (complex_inv (f x)))
                      (real_of_num 1)))
        ==> (?e.
                 real_lt (real_of_num 0) e /\
                 (!z.
                      real_lt (vector_norm (vector_sub z a)) e /\
                      ~(z = a)
                      ==> z IN s /\
                          (f z = Cx (real_of_num 0) \/
                           real_ge (vector_norm (f z)) (real_of_num 1)))) [55]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:real") STRIP_ASSUME_TAC)),7,6,5,4,28,30;
        (?d.
             real_lt (real_of_num 0) d /\
             (!x.
                  real_lt (real_of_num 0) (distance (x,a)) /\
                  real_lt (distance (x,a)) d
                  ==> real_lt
                      (distance
                      ((complex_inv o f) x,Cx (real_of_num 0)))
                      (real_of_num 1)))
        ==> (?e.
                 real_lt (real_of_num 0) e /\
                 (!z.
                      real_lt (vector_norm (vector_sub z a)) e /\
                      ~(z = a)
                      ==> z IN s /\
                          (f z = Cx (real_of_num 0) \/
                           real_ge (vector_norm (f z)) (real_of_num 1)))) [56]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM; VECTOR_SUB_EQ; dist; COMPLEX_SUB_RZERO]),7,6,5,4,28,55;
        (real_lt (real_of_num 0) (real_of_num 1)
         ==> (?d.
                  real_lt (real_of_num 0) d /\
                  (!x.
                       real_lt (real_of_num 0) (distance (x,a)) /\
                       real_lt (distance (x,a)) d
                       ==> real_lt
                           (distance
                           ((complex_inv o f) x,Cx (real_of_num 0)))
                           (real_of_num 1))))
        ==> (?e.
                 real_lt (real_of_num 0) e /\
                 (!z.
                      real_lt (vector_norm (vector_sub z a)) e /\
                      ~(z = a)
                      ==> z IN s /\
                          (f z = Cx (real_of_num 0) \/
                           real_ge (vector_norm (f z)) (real_of_num 1)))) [57]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LT_01]),7,6,5,4,28,56;
        (!e.
             real_lt (real_of_num 0) e
             ==> (?d.
                      real_lt (real_of_num 0) d /\
                      (!x.
                           real_lt (real_of_num 0) (distance (x,a)) /\
                           real_lt (distance (x,a)) d
                           ==> real_lt
                               (distance
                               ((complex_inv o f) x,Cx (real_of_num 0)))
                               e)))
        ==> (?e.
                 real_lt (real_of_num 0) e /\
                 (!z.
                      real_lt (vector_norm (vector_sub z a)) e /\
                      ~(z = a)
                      ==> z IN s /\
                          (f z = Cx (real_of_num 0) \/
                           real_ge (vector_norm (f z)) (real_of_num 1)))) [58]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "&1")))),7,6,5,4,28,57;
        ?e.
            real_lt (real_of_num 0) e /\
            (!z.
                 real_lt (vector_norm (vector_sub z a)) e /\ ~(z = a)
                 ==> z IN s /\
                     (f z = Cx (real_of_num 0) \/
                      real_ge (vector_norm (f z)) (real_of_num 1))) [59]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [LIM_AT]))),7,6,5,4,29,28,58;
        !e.
            (!z.
                 real_lt (vector_norm (vector_sub z a)) e /\ ~(z = a)
                 ==> z IN s /\
                     (f z = Cx (real_of_num 0) \/
                      real_ge (vector_norm (f z)) (real_of_num 1)))
            ==> real_lt (real_of_num 0) e
            ==> (?t.
                     open t /\
                     t SUBSET s /\
                     ((!x.
                           x IN t DELETE a ==> f x = Cx (real_of_num 0)) \/
                      (!x.
                           x IN t DELETE a
                           ==> ~(f x = Cx (real_of_num 0))))) [60]
        proof
          let e be real;
          assume !z.
                     real_lt (vector_norm (vector_sub z a)) e /\
                     ~(z = a)
                     ==> z IN s /\
                         (f z = Cx (real_of_num 0) \/
                          real_ge (vector_norm (f z)) (real_of_num 1)) [61];
          assume real_lt (real_of_num 0) e [62];
          !x. real_lt (vector_norm (vector_sub a x)) e ==> x IN s [63]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NORM_SUB]),7,6,5,4,29,28,62,61;
          !z.
              real_lt (vector_norm (vector_sub a z)) e /\ ~(z = a)
              ==> f z = Cx (real_of_num 0) [64]
          proof
            let z be real^N;
            ~(z = a)
            ==> real_lt (vector_norm (vector_sub a z)) e
            ==> f z = Cx (real_of_num 0) [65]
            proof
              assume ~(z = a) [66];
              assume real_lt (vector_norm (vector_sub a z)) e [67];
              f z = Cx (real_of_num 0) ==> f z = Cx (real_of_num 0) [68]
              proof
                assume f z = Cx (real_of_num 0) [69];
              qed by ACCEPT_TAC,69;
              ~(f z = Cx (real_of_num 0)) ==> f z = Cx (real_of_num 0) [70]
              proof
                assume ~(f z = Cx (real_of_num 0)) [71];
                !w.
                    f w = Cx (real_of_num 0)
                    ==> ~(w = a)
                    ==> real_lt (vector_norm (vector_sub w a)) e
                    ==> F [72]
                proof
                  let w be real^N;
                  assume f w = Cx (real_of_num 0) [73];
                  assume ~(w = a) [74];
                  assume real_lt (vector_norm (vector_sub w a)) e [75];
                  !x.
                      real_lt (vector_norm (vector_sub a x)) e /\
                      ~(x = a)
                      ==> x IN s /\ ~(x = a) [76]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NORM_SUB]),7,6,5,29,62,61,67,66,71,75,74,73;
                  ball (a,e) DELETE a SUBSET s DELETE a [77]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_DELETE; IN_BALL; dist]),7,6,5,29,62,61,67,66,71,75,74,73,76;
                  f continuous_on ball (a,e) DELETE a [78]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] CONTINUOUS_ON_SUBSET)))),7,6,5,4,29,62,61,67,66,71,75,74,73,77;
                  (\x. lift (vector_norm (f x))) continuous_on
                  ball (a,e) DELETE a [79]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE),7,6,5,4,29,62,61,67,66,71,75,74,73,78;
                  lift o vector_norm o f continuous_on
                  ball (a,e) DELETE a /\
                  connected (ball (a,e) DELETE a) [80]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CONNECTED_PUNCTURED_BALL; o_DEF]),7,6,5,4,29,62,61,67,66,71,75,74,73,79;
                  connected
                  (IMAGE (lift o vector_norm o f)
                  (ball (a,e) DELETE a)) [81]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONNECTED_CONTINUOUS_IMAGE),7,6,5,4,29,62,61,67,66,71,75,74,73,80;
                  real_lt (vector_norm (vector_sub a w)) e /\ ~(w = a) [82]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NORM_SUB]),7,6,5,4,29,62,61,67,66,71,75,74,73;
                  real_ge (vector_norm (f z)) (real_of_num 1) [83]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NORM_SUB]),7,6,5,4,29,62,61,67,66,71,75,74,73;
                  real_le (real_div (real_of_num 1) (real_of_num 2))
                  (vector_norm (f z)) [84]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "x >= &1 ==> &1 / &2 <= x"))),7,6,5,4,29,62,61,67,66,71,75,74,73,83;
                  !x.
                      ~(a = x)
                      ==> real_lt (vector_norm (vector_sub a x)) e
                      ==> vector_norm (f x) =
                          real_div (real_of_num 1) (real_of_num 2)
                      ==> F [85]
                  proof
                    let x be real^N;
                    assume ~(a = x) [86];
                    assume real_lt (vector_norm (vector_sub a x)) e [87];
                    assume vector_norm (f x) =
                           real_div (real_of_num 1) (real_of_num 2) [88];
                    ~(a = x)
                    ==> real_lt (vector_norm (vector_sub a x)) e
                    ==> vector_norm (Cx (real_of_num 0)) =
                        real_div (real_of_num 1) (real_of_num 2)
                    ==> F [89]
                    proof
                      assume ~(a = x) [90];
                      assume real_lt (vector_norm (vector_sub a x)) e [91];
                      assume vector_norm (Cx (real_of_num 0)) =
                             real_div (real_of_num 1) (real_of_num 2) [92];
                      ~(a = x)
                      ==> real_lt (vector_norm (vector_sub a x)) e
                      ==> (real_of_num 0) =
                          real_div (real_of_num 1) (real_of_num 2)
                      ==> F [93]
                      proof
                        assume ~(a = x) [94];
                        assume real_lt (vector_norm (vector_sub a x)) e [95];
                        assume (real_of_num 0) =
                               real_div (real_of_num 1) (real_of_num 2) [96];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),7,6,5,4,29,62,67,66,71,75,74,73,96,95,94;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [COMPLEX_NORM_0])),7,6,5,4,29,62,67,66,71,75,74,73,92,91,90,93;
                    ~(x IN s /\ f x = Cx (real_of_num 0)) [97]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC CONJUNCT2)),7,6,5,4,29,62,67,66,71,75,74,73,88,87,86,89;
                    ~(real_lt (vector_norm (vector_sub a x)) e
                      ==> x IN s /\ f x = Cx (real_of_num 0)) [98]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,29,62,67,66,71,75,74,73,88,87,86,97;
                    ~(real_lt (vector_norm (vector_sub a x)) e
                      ==> x IN s /\
                          (f x = Cx (real_of_num 0) \/
                           real_ge
                           (real_div (real_of_num 1) (real_of_num 2))
                           (real_of_num 1))) [99]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),7,6,5,4,29,62,67,66,71,75,74,73,88,87,86,98;
                    ~(real_lt (vector_norm (vector_sub x a)) e
                      ==> x IN s /\
                          (f x = Cx (real_of_num 0) \/
                           real_ge
                           (real_div (real_of_num 1) (real_of_num 2))
                           (real_of_num 1))) [100]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [NORM_SUB]),7,6,5,4,29,62,67,66,71,75,74,73,88,87,86,99;
                    (real_lt (vector_norm (vector_sub x a)) e /\
                     ~(x = a)
                     ==> x IN s /\
                         (f x = Cx (real_of_num 0) \/
                          real_ge (vector_norm (f x)) (real_of_num 1)))
                    ==> F [101]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,29,62,67,66,71,75,74,73,88,87,86,100;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "x:real^N")))),7,6,5,4,29,62,61,67,66,71,75,74,73,88,87,86,101;
                  ~(?x.
                        real_div (real_of_num 1) (real_of_num 2) =
                        vector_norm (f x) /\
                        real_lt (vector_norm (vector_sub a x)) e /\
                        ~(x = a)) [102]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "x:real^N") ((o) STRIP_ASSUME_TAC GSYM))),7,6,5,4,29,62,61,67,66,71,75,74,73,85;
                  ~(lift (real_div (real_of_num 1) (real_of_num 2)) IN
                    IMAGE (lift o vector_norm o f)
                    (ball (a,e) DELETE a)) [103]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; o_THM; LIFT_EQ; IN_BALL; IN_DELETE; dist]),7,6,5,4,29,62,61,67,66,71,75,74,73,102;
                  real_le (real_div (real_of_num 1) (real_of_num 2))
                  (vector_norm (f z)) /\
                  ~(lift (real_div (real_of_num 1) (real_of_num 2)) IN
                    IMAGE (lift o vector_norm o f)
                    (ball (a,e) DELETE a)) [104]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,29,62,61,67,66,71,75,74,73,84,103;
                  real_le (real_of_num 0)
                  (real_div (real_of_num 1) (real_of_num 2)) /\
                  real_le (real_div (real_of_num 1) (real_of_num 2))
                  (vector_norm (f z)) /\
                  ~(lift (real_div (real_of_num 1) (real_of_num 2)) IN
                    IMAGE (lift o vector_norm o f)
                    (ball (a,e) DELETE a)) [105]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),7,6,5,4,29,62,61,67,66,71,75,74,73,104;
                  (real_le (real_of_num 0)
                   (drop
                   (lift (real_div (real_of_num 1) (real_of_num 2))))
                   ==> real_le
                       (drop
                       (lift
                       (real_div (real_of_num 1) (real_of_num 2))))
                       (vector_norm (f z))
                   ==> lift (real_div (real_of_num 1) (real_of_num 2)) IN
                       IMAGE (lift o vector_norm o f)
                       (ball (a,e) DELETE a))
                  ==> F [106]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LIFT_DROP; NOT_IMP]),7,6,5,4,29,62,61,67,66,71,75,74,73,105;
                  ~(!x.
                        real_le (real_of_num 0) (drop x)
                        ==> real_le (drop x) (vector_norm (f z))
                        ==> x IN
                            IMAGE (lift o vector_norm o f)
                            (ball (a,e) DELETE a)) [107]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "lift(&1 / &2)")))),7,6,5,4,29,62,61,67,66,71,75,74,73,106;
                  (real_lt (vector_norm (vector_sub a z)) e /\ ~(z = a)
                   ==> (!x.
                            real_le (drop ((lift o vector_norm o f) w))
                            (drop x)
                            ==> real_le (drop x)
                                (drop ((lift o vector_norm o f) z))
                            ==> x IN
                                IMAGE (lift o vector_norm o f)
                                (ball (a,e) DELETE a)))
                  ==> F [108]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [o_THM; LIFT_DROP; COMPLEX_NORM_0]),7,6,5,4,29,62,61,67,66,71,75,74,73,107;
                  (!x'.
                       real_lt (vector_norm (vector_sub a x')) e /\
                       ~(x' = a)
                       ==> (!x.
                                real_le
                                (drop ((lift o vector_norm o f) w))
                                (drop x)
                                ==> real_le (drop x)
                                    (drop
                                    ((lift o vector_norm o f) x'))
                                ==> x IN
                                    IMAGE (lift o vector_norm o f)
                                    (ball (a,e) DELETE a)))
                  ==> F [109]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "z:real^N")))),7,6,5,4,29,62,61,67,66,71,75,74,73,108;
                  (real_lt (vector_norm (vector_sub a w)) e /\ ~(w = a)
                   ==> (!x'.
                            real_lt (vector_norm (vector_sub a x')) e /\
                            ~(x' = a)
                            ==> (!x.
                                     real_le
                                     (drop
                                     ((lift o vector_norm o f) w))
                                     (drop x)
                                     ==> real_le (drop x)
                                         (drop
                                         ((lift o vector_norm o f) x'))
                                     ==> x IN
                                         IMAGE (lift o vector_norm o f)
                                         (ball (a,e) DELETE a))))
                  ==> F [110]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),7,6,5,4,29,62,61,67,66,71,75,74,73,82,109;
                  ~(!x.
                        real_lt (vector_norm (vector_sub a x)) e /\
                        ~(x = a)
                        ==> (!x'.
                                 real_lt
                                 (vector_norm (vector_sub a x'))
                                 e /\
                                 ~(x' = a)
                                 ==> (!x''.
                                          real_le
                                          (drop
                                          ((lift o vector_norm o f) x))
                                          (drop x'')
                                          ==> real_le (drop x'')
                                              (drop
                                              ((lift o vector_norm o f)
                                              x'))
                                          ==> x'' IN
                                              IMAGE
                                              (lift o vector_norm o f)
                                              (ball (a,e) DELETE a)))) [111]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "w:real^N")))),7,6,5,4,29,62,61,67,66,71,75,74,73,110;
                  ~(!a'.
                        a' IN
                        IMAGE (lift o vector_norm o f)
                        (ball (a,e) DELETE a)
                        ==> (!b.
                                 b IN
                                 IMAGE (lift o vector_norm o f)
                                 (ball (a,e) DELETE a)
                                 ==> (!x.
                                          real_le (drop a') (drop x)
                                          ==> real_le (drop x) (drop b)
                                          ==> x IN
                                              IMAGE
                                              (lift o vector_norm o f)
                                              (ball (a,e) DELETE a)))) [112]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_IMAGE; IN_DELETE; IN_BALL; dist]),7,6,5,4,29,62,61,67,66,71,75,74,73,111;
                  ~is_interval
                   (IMAGE (lift o vector_norm o f)
                   (ball (a,e) DELETE a)) [113]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IS_INTERVAL_1; IMP_CONJ; RIGHT_FORALL_IMP_THM]),7,6,5,4,29,62,61,67,66,71,75,74,73,112;
                  connected
                  (IMAGE (lift o vector_norm o f)
                  (ball (a,e) DELETE a))
                  ==> F [114]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM IS_INTERVAL_CONNECTED_1]),7,6,5,4,29,62,61,67,66,71,75,74,73,113;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "connected (IMAGE (lift o norm o (f:real^N->complex)) (ball(a,e) DELETE a))")
  MP_TAC),7,6,5,4,29,62,61,67,66,71,75,74,73,81,114;
                ~(?z.
                      real_lt (vector_norm (vector_sub z a)) e /\
                      ~(z = a) /\
                      f z = Cx (real_of_num 0)) [115]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "w:real^N") STRIP_ASSUME_TAC)),7,6,5,4,29,62,61,67,66,71,72;
                (real_lt (real_of_num 0) e
                 ==> (?z.
                          real_lt (vector_norm (vector_sub z a)) e /\
                          ~(z = a) /\
                          f z = Cx (real_of_num 0)))
                ==> F [116]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,29,62,61,67,66,71,115;
                F [117]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "e:real")))),7,6,5,4,29,28,62,61,67,66,71,116;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,29,28,62,61,67,66,71,117;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "f(z:real^N) = Cx(&0)")),7,6,5,4,29,28,62,61,67,66,68,70;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,29,28,62,61,65;
          !x.
              real_lt (vector_norm (vector_sub a x)) e /\ ~(x = a)
              ==> f x = Cx (real_of_num 0) [118]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:real^N")),7,6,5,4,29,28,62,61,64;
          (!x.
               real_lt (vector_norm (vector_sub a x)) e /\ ~(x = a)
               ==> f x = Cx (real_of_num 0)) \/
          (!x.
               real_lt (vector_norm (vector_sub a x)) e /\ ~(x = a)
               ==> ~(f x = Cx (real_of_num 0))) [119]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),7,6,5,4,29,28,62,61,118;
          (!x. real_lt (vector_norm (vector_sub a x)) e ==> x IN s) /\
          ((!x.
                real_lt (vector_norm (vector_sub a x)) e /\ ~(x = a)
                ==> f x = Cx (real_of_num 0)) \/
           (!x.
                real_lt (vector_norm (vector_sub a x)) e /\ ~(x = a)
                ==> ~(f x = Cx (real_of_num 0)))) [120]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,29,28,62,61,63,119;
          open (ball (a,e)) /\
          ball (a,e) SUBSET s /\
          ((!x. x IN ball (a,e) DELETE a ==> f x = Cx (real_of_num 0)) \/
           (!x.
                x IN ball (a,e) DELETE a
                ==> ~(f x = Cx (real_of_num 0)))) [121]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [OPEN_BALL; SUBSET; IN_DELETE; IN_BALL; dist]),7,6,5,4,29,28,62,61,120;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ball(a:real^N,e)")),7,6,5,4,29,28,62,61,121;
        ?t.
            open t /\
            t SUBSET s /\
            ((!x. x IN t DELETE a ==> f x = Cx (real_of_num 0)) \/
             (!x. x IN t DELETE a ==> ~(f x = Cx (real_of_num 0)))) [122] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?e. &0 < e /\\\n        !z:real^N. norm(z - a) < e /\\ ~(z = a)\n                   ==> z IN s /\\ (f z = Cx(&0) \\/ norm(f z) >= &1)")
  STRIP_ASSUME_TAC),7,6,5,4,29,28,59,60;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),7,6,5,4,29,28,122;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "l = Cx(&0)") SUBST_ALL_TAC),7,6,5,4,3,9,26,27;
    ~(!e.
    real_lt (real_of_num 0) e
    ==> (?z.
         real_lt (vector_norm (vector_sub z a)) e /\
         ~(z = a) /\
         f z = Cx (real_of_num 0)))
    ==> (?t.
    open t /\
    t SUBSET s /\
    ((!x. x IN t DELETE a ==> f x = Cx (real_of_num 0)) /\
    l = Cx (real_of_num 0) \/
    (!x. x IN t DELETE a ==> ~(f x = Cx (real_of_num 0))))) [123]
    proof
      assume ~(!e.
                   real_lt (real_of_num 0) e
                   ==> (?z.
                            real_lt (vector_norm (vector_sub z a)) e /\
                            ~(z = a) /\
                            f z = Cx (real_of_num 0))) [124];
      !e.
          real_lt (real_of_num 0) e /\
          (!z.
               real_lt (vector_norm (vector_sub z a)) e
               ==> ~(z = a)
               ==> ~(f z = Cx (real_of_num 0)))
          ==> (?t.
                   open t /\
                   t SUBSET s /\
                   ((!x. x IN t DELETE a ==> f x = Cx (real_of_num 0)) /\
                    l = Cx (real_of_num 0) \/
                    (!x.
                         x IN t DELETE a
                         ==> ~(f x = Cx (real_of_num 0))))) [125]
      proof
        let e be real;
        (!z.
             real_lt (vector_norm (vector_sub z a)) e
             ==> ~(z = a)
             ==> ~(f z = Cx (real_of_num 0)))
        ==> real_lt (real_of_num 0) e
        ==> (?t.
                 open t /\
                 t SUBSET s /\
                 ((!x. x IN t DELETE a ==> f x = Cx (real_of_num 0)) /\
                  l = Cx (real_of_num 0) \/
                  (!x. x IN t DELETE a ==> ~(f x = Cx (real_of_num 0))))) [126]
        proof
          assume !z.
                     real_lt (vector_norm (vector_sub z a)) e
                     ==> ~(z = a)
                     ==> ~(f z = Cx (real_of_num 0)) [127];
          assume real_lt (real_of_num 0) e [128];
          !x.
              (x IN s /\ real_lt (vector_norm (vector_sub a x)) e) /\
              ~(x = a)
              ==> ~(f x = Cx (real_of_num 0)) [129]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NORM_SUB]),7,6,5,4,3,128,127;
          !x.
              x IN (s INTER ball (a,e)) DELETE a
              ==> ~(f x = Cx (real_of_num 0)) [130]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DELETE; IN_INTER; IN_BALL; dist]),7,6,5,4,3,128,127,129;
          (!x.
               x IN (s INTER ball (a,e)) DELETE a
               ==> f x = Cx (real_of_num 0)) /\
          l = Cx (real_of_num 0) \/
          (!x.
               x IN (s INTER ball (a,e)) DELETE a
               ==> ~(f x = Cx (real_of_num 0))) [131]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),7,6,5,4,3,128,127,130;
          open (s INTER ball (a,e)) /\
          s INTER ball (a,e) SUBSET s /\
          ((!x.
                x IN (s INTER ball (a,e)) DELETE a
                ==> f x = Cx (real_of_num 0)) /\
           l = Cx (real_of_num 0) \/
           (!x.
                x IN (s INTER ball (a,e)) DELETE a
                ==> ~(f x = Cx (real_of_num 0)))) [132]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INTER_SUBSET; OPEN_INTER; OPEN_BALL]),7,6,5,4,3,128,127,131;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s INTER ball(a:real^N,e)")),7,6,5,4,3,128,127,132;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,3,126;
      !e.
          real_lt (real_of_num 0) e /\
          (!z.
               ~(real_lt (vector_norm (vector_sub z a)) e /\
                 ~(z = a) /\
                 f z = Cx (real_of_num 0)))
          ==> (?t.
                   open t /\
                   t SUBSET s /\
                   ((!x. x IN t DELETE a ==> f x = Cx (real_of_num 0)) /\
                    l = Cx (real_of_num 0) \/
                    (!x.
                         x IN t DELETE a
                         ==> ~(f x = Cx (real_of_num 0))))) [133]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~(a /\\ b) <=> a ==> ~b")]),7,6,5,4,3,125;
      (?e.
           ~(real_lt (real_of_num 0) e
             ==> (?z.
                      real_lt (vector_norm (vector_sub z a)) e /\
                      ~(z = a) /\
                      f z = Cx (real_of_num 0))))
      ==> (?t.
               open t /\
               t SUBSET s /\
               ((!x. x IN t DELETE a ==> f x = Cx (real_of_num 0)) /\
                l = Cx (real_of_num 0) \/
                (!x. x IN t DELETE a ==> ~(f x = Cx (real_of_num 0))))) [134]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP; NOT_EXISTS_THM; LEFT_IMP_EXISTS_THM]),7,6,5,4,3,133;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_FORALL_THM]))),7,6,5,4,3,124,134;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term
     "!e. &0 < e ==> ?z:real^N. norm(z - a) < e /\\ ~(z = a) /\\ f(z) = Cx(&0)")),7,6,5,4,3,8,123;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Multiplication of complex series.                                         *)
(* ------------------------------------------------------------------------- *)

let SERIES_COMPLEX_LMUL = Miz3_inline.prove
 (`!f l c s. (f sums l) s ==> ((\x. c * f x) sums c * l) s`,
  ("@binding:Multivariate/canal.ml:598:4:SERIES_COMPLEX_LMUL:0", {miz|forall f l c s. (f sums l) s ==> ((\x. c * f x) sums c * l) s
proof
  let f be num->real^2;
  let l c be real^2;
  let s be num->bool;
  assume (f sums l) s [hyp];
  linear ((*) c) [sufficient2] by (GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN REWRITE_TAC [LINEAR_COMPLEX_MUL]), hyp;
  (f sums l) s /\ linear ((*) c) [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MATCH_MP_TAC SERIES_LINEAR, sufficient;
|miz}));;

let SERIES_COMPLEX_RMUL = Miz3_inline.prove
 (`!f l c s. (f sums l) s ==> ((\x. f x * c) sums l * c) s`,
  ("@binding:Multivariate/canal.ml:604:4:SERIES_COMPLEX_RMUL:0", {miz|forall f l c s. (f sums l) s ==> ((\x. f x * c) sums l * c) s by (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN REWRITE_TAC [SERIES_COMPLEX_LMUL]);
|miz}));;

let SERIES_COMPLEX_DIV = Miz3_inline.prove
 (`!f l c s. (f sums l) s ==> ((\x. f x / c) sums (l / c)) s`,
  ("@binding:Multivariate/canal.ml:608:4:SERIES_COMPLEX_DIV:0", {miz|forall f l c s. (f sums l) s ==> ((\x. f x / c) sums l / c) s by REWRITE_TAC [complex_div; SERIES_COMPLEX_RMUL];
|miz}));;

let SUMMABLE_COMPLEX_LMUL = Miz3_inline.prove
 (`!f c s. summable s f ==> summable s (\x. c * f x)`,
  ("@binding:Multivariate/canal.ml:612:4:SUMMABLE_COMPLEX_LMUL:0", {miz|forall f c s. summable s f ==> summable s (\x. c * f x) by (REWRITE_TAC [summable] THEN MESON_TAC [SERIES_COMPLEX_LMUL]);
|miz}));;

let SUMMABLE_COMPLEX_RMUL = Miz3_inline.prove
 (`!f c s. summable s f ==> summable s (\x. f x * c)`,
  ("@binding:Multivariate/canal.ml:616:4:SUMMABLE_COMPLEX_RMUL:0", {miz|forall f c s. summable s f ==> summable s (\x. f x * c) by (REWRITE_TAC [summable] THEN MESON_TAC [SERIES_COMPLEX_RMUL]);
|miz}));;

let SUMMABLE_COMPLEX_DIV = Miz3_inline.prove
 (`!f c s. summable s f ==> summable s (\x. f x / c)`,
  ("@binding:Multivariate/canal.ml:620:4:SUMMABLE_COMPLEX_DIV:0", {miz|forall f c s. summable s f ==> summable s (\x. f x / c) by (REWRITE_TAC [summable] THEN MESON_TAC [SERIES_COMPLEX_DIV]);
|miz}));;

let SERIES_COMPLEX_MUL = Miz3_inline.prove
 (`!x y a b.
        (x sums a) (from 0) /\ (y sums b) (from 0) /\
        (summable (from 0) (\n. lift(norm(x n))) \/
         summable (from 0) (\n. lift(norm(y n))))
        ==> ((\n. vsum(0..n) (\i. x i * y(n - i))) sums (a * b))
            (from 0)`,
  ("@binding:Multivariate/canal.ml:624:4:SERIES_COMPLEX_MUL:0", {miz|!x y a b. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
       (x :num->real^2)) (a :real^2))
     ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))
   ((((/\) :bool->bool->bool)
     (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
        (y :num->real^2)) (b :real^2))
      ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))
    ((((\/) :bool->bool->bool)
      (((summable :(num->bool)->(num->real^1)->bool)
        ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
       (\(n :num).
        ((lift :real->real^1)
         ((vector_norm :real^2->real) ((x :num->real^2) (n :num)))))))
     (((summable :(num->bool)->(num->real^1)->bool)
       ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
      (\(n :num).
       ((lift :real->real^1)
        ((vector_norm :real^2->real) ((y :num->real^2) (n :num))))))))))
 (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
    (\(n :num).
     (((vsum :(num->bool)->(num->real^2)->real^2)
       ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
        (n :num)))
      (\(i :num).
       (((complex_mul :real^2->real^2->real^2)
         ((x :num->real^2) (i :num)))
        ((y :num->real^2) ((((-) :num->num->num) (n :num)) (i :num))))))))
   (((complex_mul :real^2->real^2->real^2) (a :real^2)) (b :real^2)))
  ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))) by (MP_TAC (ISPEC `( * ):complex->complex->complex` SERIES_BILINEAR) THEN REWRITE_TAC [BILINEAR_COMPLEX_MUL]);
|miz}));;

let SERIES_COMPLEX_MUL_UNIQUE = Miz3_inline.prove
 (`!x y a b c.
        (x sums a) (from 0) /\ (y sums b) (from 0) /\
        ((\n. vsum (0..n) (\i. x i * y(n - i))) sums c) (from 0)
        ==> a * b = c`,
  ("@binding:Multivariate/canal.ml:634:4:SERIES_COMPLEX_MUL_UNIQUE:0", {miz|!x y a b c. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
       (x :num->real^2)) (a :real^2))
     ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))
   ((((/\) :bool->bool->bool)
     (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
        (y :num->real^2)) (b :real^2))
      ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))
    (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
       (\(n :num).
        (((vsum :(num->bool)->(num->real^2)->real^2)
          ((((..) :num->num->num->bool)
            ((NUMERAL :num->num) (_0 :num))) (n :num)))
         (\(i :num).
          (((complex_mul :real^2->real^2->real^2)
            ((x :num->real^2) (i :num)))
           ((y :num->real^2)
            ((((-) :num->num->num) (n :num)) (i :num))))))))
      (c :real^2))
     ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))))
 ((((=) :real^2->real^2->bool)
   (((complex_mul :real^2->real^2->real^2) (a :real^2)) (b :real^2)))
  (c :real^2)))) by (MP_TAC
  (ISPEC `( * ):complex->complex->complex`
     SERIES_BILINEAR_UNIQUE) THEN REWRITE_TAC [BILINEAR_COMPLEX_MUL]);
|miz}));;

let SUMMABLE_COMPLEX_MUL_LEFT = Miz3_inline.prove
 (`!x y m n p.
        summable (from m) (\n. lift(norm(x n))) /\ summable (from n) y
        ==> summable (from p) (\n. vsum(0..n) (\i. x i * y(n - i)))`,
  ("@binding:Multivariate/canal.ml:642:4:SUMMABLE_COMPLEX_MUL_LEFT:0", {miz|!x y m n p. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    (((summable :(num->bool)->(num->real^1)->bool)
      ((from :num->num->bool) (m :num)))
     (\(n :num).
      ((lift :real->real^1)
       ((vector_norm :real^2->real) ((x :num->real^2) (n :num)))))))
   (((summable :(num->bool)->(num->real^2)->bool)
     ((from :num->num->bool) (n :num))) (y :num->real^2))))
 (((summable :(num->bool)->(num->real^2)->bool)
   ((from :num->num->bool) (p :num)))
  (\(n :num).
   (((vsum :(num->bool)->(num->real^2)->real^2)
     ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
      (n :num)))
    (\(i :num).
     (((complex_mul :real^2->real^2->real^2)
       ((x :num->real^2) (i :num)))
      ((y :num->real^2) ((((-) :num->num->num) (n :num)) (i :num)))))))))) by (MP_TAC
  (ISPEC `( * ):complex->complex->complex`
     SUMMABLE_BILINEAR_LEFT) THEN REWRITE_TAC [BILINEAR_COMPLEX_MUL]);
|miz}));;

let SUMMABLE_COMPLEX_MUL_RIGHT = Miz3_inline.prove
 (`!x y m n p.
        summable (from m) x /\ summable (from n) (\n. lift(norm(y n)))
        ==> summable (from p) (\n. vsum(0..n) (\i. x i * y(n - i)))`,
  ("@binding:Multivariate/canal.ml:650:4:SUMMABLE_COMPLEX_MUL_RIGHT:0", {miz|!x y m n p. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    (((summable :(num->bool)->(num->real^2)->bool)
      ((from :num->num->bool) (m :num))) (x :num->real^2)))
   (((summable :(num->bool)->(num->real^1)->bool)
     ((from :num->num->bool) (n :num)))
    (\(n :num).
     ((lift :real->real^1)
      ((vector_norm :real^2->real) ((y :num->real^2) (n :num))))))))
 (((summable :(num->bool)->(num->real^2)->bool)
   ((from :num->num->bool) (p :num)))
  (\(n :num).
   (((vsum :(num->bool)->(num->real^2)->real^2)
     ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
      (n :num)))
    (\(i :num).
     (((complex_mul :real^2->real^2->real^2)
       ((x :num->real^2) (i :num)))
      ((y :num->real^2) ((((-) :num->num->num) (n :num)) (i :num)))))))))) by (MP_TAC
  (ISPEC `( * ):complex->complex->complex`
     SUMMABLE_BILINEAR_RIGHT) THEN REWRITE_TAC [BILINEAR_COMPLEX_MUL]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Complex-specific continuity closures.                                     *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_COMPLEX_MUL = Miz3_inline.prove
 (`!net f g.
    f continuous net /\ g continuous net ==> (\x. f(x) * g(x)) continuous net`,
  ("@binding:Multivariate/canal.ml:662:4:CONTINUOUS_COMPLEX_MUL:0", {miz|!(net:(?1668873)net) f g. (f continuous net /\ g continuous net ==> (\x. f x * g x) continuous net) by SIMP_TAC [continuous; LIM_COMPLEX_MUL];
|miz}));;

let CONTINUOUS_COMPLEX_LMUL = Miz3_inline.prove
 (`!c f net. f continuous net ==> (\x. c * f x) continuous net`,
  ("@binding:Multivariate/canal.ml:667:4:CONTINUOUS_COMPLEX_LMUL:0", {miz|!c (f:?1668902->real^2) net. (f continuous net ==> (\x. c * f x) continuous net) by SIMP_TAC [CONTINUOUS_COMPLEX_MUL; CONTINUOUS_CONST];
|miz}));;

let CONTINUOUS_COMPLEX_RMUL = Miz3_inline.prove
 (`!c f net. f continuous net ==> (\x. f x * c) continuous net`,
  ("@binding:Multivariate/canal.ml:671:4:CONTINUOUS_COMPLEX_RMUL:0", {miz|!c (f:?1668931->real^2) net. (f continuous net ==> (\x. f x * c) continuous net) by SIMP_TAC [CONTINUOUS_COMPLEX_MUL; CONTINUOUS_CONST];
|miz}));;

let CONTINUOUS_COMPLEX_INV = Miz3_inline.prove
 (`!net f.
    f continuous net /\ ~(f(netlimit net) = Cx(&0))
    ==> (\x. inv(f x)) continuous net`,
  ("@binding:Multivariate/canal.ml:675:4:CONTINUOUS_COMPLEX_INV:0", {miz|!(net:(?1668967)net) f. (f continuous net /\ ~(f (netlimit net) = Cx (&0))
==> (\x. inv (f x)) continuous net) by SIMP_TAC [continuous; LIM_COMPLEX_INV];
|miz}));;

let CONTINUOUS_COMPLEX_DIV = Miz3_inline.prove
 (`!net f g.
    f continuous net /\ g continuous net /\ ~(g(netlimit net) = Cx(&0))
    ==> (\x. f(x) / g(x)) continuous net`,
  ("@binding:Multivariate/canal.ml:681:4:CONTINUOUS_COMPLEX_DIV:0", {miz|!(net:(?1669015)net) f g. (f continuous net /\ g continuous net /\ ~(g (netlimit net) = Cx (&0))
==> (\x. f x / g x) continuous net) by SIMP_TAC [continuous; LIM_COMPLEX_DIV];
|miz}));;

let CONTINUOUS_COMPLEX_POW = Miz3_inline.prove
 (`!net f n. f continuous net ==> (\x. f(x) pow n) continuous net`,
  ("@binding:Multivariate/canal.ml:687:4:CONTINUOUS_COMPLEX_POW:0", {miz|!(net:(?1669044)net) f n. (f continuous net ==> (\x. f x pow n) continuous net) by SIMP_TAC [continuous; LIM_COMPLEX_POW];
|miz}));;

let CONTINUOUS_CPRODUCT = Miz3_inline.prove
 (`!(net:(real^N)net) f k:A->bool.
        FINITE k /\
        (!i. i IN k ==> f i continuous net)
        ==> (\z. cproduct k (\i. f i z)) continuous net`,
  ("@binding:Multivariate/canal.ml:691:4:CONTINUOUS_CPRODUCT:0", {miz|!net (f:A->real^N->real^2) k. (FINITE k /\ (forall i. i IN k ==> f i continuous net)
==> (\z. cproduct k (\i. f i z)) continuous net)
proof
  let net be (real^N)net;
  let f be A->real^N->real^2;
  ((forall i. i IN {} ==> f i continuous net)
   ==> (\z. cproduct {} (\i. f i z)) continuous net) /\
  (forall x k.
       ((forall i. i IN k ==> f i continuous net)
        ==> (\z. cproduct k (\i. f i z)) continuous net) /\
       ~(x IN k) /\
       FINITE k
       ==> (forall i. i IN x INSERT k ==> f i continuous net)
       ==> (\z. cproduct (x INSERT k) (\i. f i z)) continuous net) [sufficient2] by SIMP_TAC
    [CPRODUCT_CLAUSES;
    CONTINUOUS_CONST;
    FORALL_IN_INSERT;
    ETA_AX;
    CONTINUOUS_COMPLEX_MUL];
  forall k.
      FINITE k
      ==> (forall i. i IN k ==> f i continuous net)
      ==> (\z. cproduct k (\i. f i z)) continuous net [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Write away the netlimit, which is otherwise a bit tedious.                *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_COMPLEX_INV_WITHIN = Miz3_inline.prove
 (`!f s a.
    f continuous (at a within s) /\ ~(f a = Cx(&0))
    ==> (\x. inv(f x)) continuous (at a within s)`,
  ("@binding:Multivariate/canal.ml:705:4:CONTINUOUS_COMPLEX_INV_WITHIN:0", {miz|!(f:real^?1669138->real^2) s a. (f continuous at a within s /\ ~(f a = Cx (&0))
==> (\x. inv (f x)) continuous at a within s) by MESON_TAC [CONTINUOUS_COMPLEX_INV; CONTINUOUS_TRIVIAL_LIMIT; NETLIMIT_WITHIN];
|miz}));;

let CONTINUOUS_COMPLEX_INV_AT = Miz3_inline.prove
 (`!f a.
    f continuous (at a) /\ ~(f a = Cx(&0))
    ==> (\x. inv(f x)) continuous (at a)`,
  ("@binding:Multivariate/canal.ml:712:4:CONTINUOUS_COMPLEX_INV_AT:0", {miz|!(f:real^?1669176->real^2) a. (f continuous at a /\ ~(f a = Cx (&0))
==> (\x. inv (f x)) continuous at a) by SIMP_TAC [CONTINUOUS_COMPLEX_INV; NETLIMIT_AT];
|miz}));;

let CONTINUOUS_COMPLEX_DIV_WITHIN = Miz3_inline.prove
 (`!f g s a.
    f continuous (at a within s) /\ g continuous (at a within s) /\
    ~(g a = Cx(&0))
    ==> (\x. f x / g x) continuous (at a within s)`,
  ("@binding:Multivariate/canal.ml:718:4:CONTINUOUS_COMPLEX_DIV_WITHIN:0", {miz|!(f:real^?1669241->real^2) g s a. (f continuous at a within s /\
g continuous at a within s /\
~(g a = Cx (&0))
==> (\x. f x / g x) continuous at a within s) by MESON_TAC [CONTINUOUS_COMPLEX_DIV; CONTINUOUS_TRIVIAL_LIMIT; NETLIMIT_WITHIN];
|miz}));;

let CONTINUOUS_COMPLEX_DIV_AT = Miz3_inline.prove
 (`!f g a.
    f continuous at a /\ g continuous at a /\ ~(g a = Cx(&0))
    ==> (\x. f x / g x) continuous at a`,
  ("@binding:Multivariate/canal.ml:726:4:CONTINUOUS_COMPLEX_DIV_AT:0", {miz|!(f:real^?1669293->real^2) g a. (f continuous at a /\ g continuous at a /\ ~(g a = Cx (&0))
==> (\x. f x / g x) continuous at a) by SIMP_TAC [CONTINUOUS_COMPLEX_DIV; NETLIMIT_AT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Also prove "on" variants as needed.                                       *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_ON_COMPLEX_MUL = Miz3_inline.prove
 (`!f g s. f continuous_on s /\ g continuous_on s
           ==> (\x. f(x) * g(x)) continuous_on s`,
  ("@binding:Multivariate/canal.ml:736:4:CONTINUOUS_ON_COMPLEX_MUL:0", {miz|!(f:real^?1669322->real^2) g s. (f continuous_on s /\ g continuous_on s
==> (\x. f x * g x) continuous_on s) by (REWRITE_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN SIMP_TAC [CONTINUOUS_COMPLEX_MUL]);
|miz}));;

let CONTINUOUS_ON_COMPLEX_LMUL = Miz3_inline.prove
 (`!f:real^N->complex s. f continuous_on s ==> (\x. c * f(x)) continuous_on s`,
  ("@binding:Multivariate/canal.ml:742:4:CONTINUOUS_ON_COMPLEX_LMUL:0", {miz|parameter c be real^2;
!(f:real^N->real^2) s. (f continuous_on s ==> (\x. c * f x) continuous_on s) by (REWRITE_TAC [CONTINUOUS_ON] THEN SIMP_TAC [LIM_COMPLEX_MUL; LIM_CONST]);
|miz}));;

let CONTINUOUS_ON_COMPLEX_RMUL = Miz3_inline.prove
 (`!f:real^N->complex s. f continuous_on s ==> (\x. f(x) * c) continuous_on s`,
  ("@binding:Multivariate/canal.ml:746:4:CONTINUOUS_ON_COMPLEX_RMUL:0", {miz|parameter c be real^2;
!(f:real^N->real^2) s. (f continuous_on s ==> (\x. f x * c) continuous_on s) by (REWRITE_TAC [CONTINUOUS_ON] THEN SIMP_TAC [LIM_COMPLEX_MUL; LIM_CONST]);
|miz}));;

let CONTINUOUS_ON_COMPLEX_INV = Miz3_inline.prove
 (`!f:real^N->complex.
        f continuous_on s /\
        (!x. x IN s ==> ~(f x = Cx(&0)))
        ==> (\x. inv(f x)) continuous_on s`,
  ("@binding:Multivariate/canal.ml:750:4:CONTINUOUS_ON_COMPLEX_INV:0", {miz|parameter s be real^N->bool;
forall f.
    f continuous_on s /\ (forall x. x IN s ==> ~(f x = Cx (&0)))
    ==> (\x. inv (f x)) continuous_on s by SIMP_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; CONTINUOUS_COMPLEX_INV_WITHIN];
|miz}));;

let CONTINUOUS_ON_COMPLEX_DIV = Miz3_inline.prove
 (`!f g s. f continuous_on s /\ g continuous_on s /\
           (!x. x IN s ==> ~(g x = Cx(&0)))
           ==> (\x. f(x) / g(x)) continuous_on s`,
  ("@binding:Multivariate/canal.ml:758:4:CONTINUOUS_ON_COMPLEX_DIV:0", {miz|!(f:real^?1669466->real^2) g s. (f continuous_on s /\
g continuous_on s /\
(forall x. x IN s ==> ~(g x = Cx (&0)))
==> (\x. f x / g x) continuous_on s) by (REWRITE_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN SIMP_TAC [CONTINUOUS_COMPLEX_DIV_WITHIN]);
|miz}));;

let CONTINUOUS_ON_COMPLEX_POW = Miz3_inline.prove
 (`!f n s. f continuous_on s ==> (\x. f(x) pow n) continuous_on s`,
  ("@binding:Multivariate/canal.ml:765:4:CONTINUOUS_ON_COMPLEX_POW:0", {miz|!(f:real^?1669496->real^2) n s. (f continuous_on s ==> (\x. f x pow n) continuous_on s) by SIMP_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; CONTINUOUS_COMPLEX_POW];
|miz}));;

let CONTINUOUS_ON_CPRODUCT = Miz3_inline.prove
 (`!f k:A->bool s.
        FINITE k /\
        (!i. i IN k ==> f i continuous_on s)
        ==> (\z. cproduct k (\i. f i z)) continuous_on s`,
  ("@binding:Multivariate/canal.ml:769:4:CONTINUOUS_ON_CPRODUCT:0", {miz|!(f:A->real^?1669539->real^2) k s. (FINITE k /\ (forall i. i IN k ==> f i continuous_on s)
==> (\z. cproduct k (\i. f i z)) continuous_on s) by SIMP_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; CONTINUOUS_CPRODUCT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And also uniform versions.                                                *)
(* ------------------------------------------------------------------------- *)

let UNIFORMLY_CONTINUOUS_ON_COMPLEX_MUL = Miz3_inline.prove
 (`!f g s:real^N->bool.
        f uniformly_continuous_on s /\ g uniformly_continuous_on s /\
        bounded(IMAGE f s) /\ bounded(IMAGE g s)
        ==> (\x. f(x) * g(x)) uniformly_continuous_on s`,
  ("@binding:Multivariate/canal.ml:780:4:UNIFORMLY_CONTINUOUS_ON_COMPLEX_MUL:0", {miz|!(f:real^N->real^2) g s. (f uniformly_continuous_on s /\
g uniformly_continuous_on s /\
bounded (IMAGE f s) /\
bounded (IMAGE g s)
==> (\x. f x * g x) uniformly_continuous_on s)
proof
  let f g be real^N->real^2;
  let s be real^N->bool;
  assume f uniformly_continuous_on s /\
  g uniformly_continuous_on s /\
  bounded (IMAGE f s) /\
  bounded (IMAGE g s) [hyp];
  (f uniformly_continuous_on s /\
   g uniformly_continuous_on s /\
   bilinear (*) /\
   bounded (IMAGE f s) /\
   bounded (IMAGE g s)
   ==> (\x. f x * g x) uniformly_continuous_on s)
  ==> (\x. f x * g x) uniformly_continuous_on s [sufficient] by ASM_REWRITE_TAC [BILINEAR_COMPLEX_MUL], hyp;
qed by MP_TAC
  (ISPECL
     [`f:real^N->complex`;
     `g:real^N->complex`;
     `( * ):complex->complex->complex`;
     `s:real^N->bool`] BILINEAR_UNIFORMLY_CONTINUOUS_ON_COMPOSE), hyp, sufficient;
|miz}));;

let UNIFORMLY_CONTINUOUS_ON_COMPLEX_LMUL = Miz3_inline.prove
 (`!f c s:real^N->bool.
      f uniformly_continuous_on s ==> (\x. c * f x) uniformly_continuous_on s`,
  ("@binding:Multivariate/canal.ml:792:4:UNIFORMLY_CONTINUOUS_ON_COMPLEX_LMUL:0", {miz|!(f:real^N->real^2) c s. (f uniformly_continuous_on s ==> (\x. c * f x) uniformly_continuous_on s)
proof
  let f be real^N->real^2;
  let c be real^2;
  let s be real^N->bool;
  ((\x. c * x) uniformly_continuous_on IMAGE f s
   ==> (\x. c * x) o f uniformly_continuous_on s)
  ==> (\x. c * f x) uniformly_continuous_on s [sufficient] by ASM_SIMP_TAC [o_DEF; LINEAR_COMPLEX_MUL; LINEAR_UNIFORMLY_CONTINUOUS_ON];
qed by DISCH_THEN
  ((o) ((o) MP_TAC (ISPEC `\x:complex. c * x`))
     (MATCH_MP (REWRITE_RULE [IMP_CONJ] UNIFORMLY_CONTINUOUS_ON_COMPOSE))), sufficient;
|miz}));;

let UNIFORMLY_CONTINUOUS_ON_COMPLEX_RMUL = Miz3_inline.prove
 (`!f c s:real^N->bool.
      f uniformly_continuous_on s ==> (\x. f x * c) uniformly_continuous_on s`,
  ("@binding:Multivariate/canal.ml:800:4:UNIFORMLY_CONTINUOUS_ON_COMPLEX_RMUL:0", {miz|!(f:real^N->real^2) c s. (f uniformly_continuous_on s ==> (\x. f x * c) uniformly_continuous_on s) by (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN REWRITE_TAC [UNIFORMLY_CONTINUOUS_ON_COMPLEX_LMUL]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Continuity prover (not just for complex numbers but with more for them).  *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_TAC =
  let ETA_THM = Miz3_inline.prove
   (`f continuous net <=> (\x. f x) continuous net`,
    ("@binding:Multivariate/canal.ml:811:16:__miz3_local_35102:0", {miz|parameter f be ?1669683->real^?1669675;
parameter net be (?1669683)net;
f continuous net <=> (\x. f x) continuous net by REWRITE_TAC [ETA_AX];
|miz})) in
  let ETA_TWEAK =
    GEN_REWRITE_RULE (LAND_CONV o ONCE_DEPTH_CONV) [ETA_THM] o SPEC_ALL in
  let tac_base =
    MATCH_ACCEPT_TAC CONTINUOUS_CONST ORELSE
    MATCH_ACCEPT_TAC CONTINUOUS_AT_ID ORELSE
    MATCH_ACCEPT_TAC CONTINUOUS_WITHIN_ID
  and tac_1 =
    MATCH_MP_TAC(ETA_TWEAK CONTINUOUS_CMUL) ORELSE
    MATCH_MP_TAC(ETA_TWEAK CONTINUOUS_NEG) ORELSE
    MATCH_MP_TAC(ETA_TWEAK CONTINUOUS_COMPLEX_POW)
  and tac_2 =
    MATCH_MP_TAC(ETA_TWEAK CONTINUOUS_ADD) ORELSE
    MATCH_MP_TAC(ETA_TWEAK CONTINUOUS_SUB) ORELSE
    MATCH_MP_TAC(ETA_TWEAK CONTINUOUS_COMPLEX_MUL)
  and tac_1' = MATCH_MP_TAC (ETA_TWEAK CONTINUOUS_COMPLEX_INV)
  and tac_2' = MATCH_MP_TAC (ETA_TWEAK CONTINUOUS_COMPLEX_DIV) in
  let rec CONTINUOUS_TAC gl =
   (tac_base ORELSE
    (tac_1 THEN CONTINUOUS_TAC) ORELSE
    (tac_2 THEN CONJ_TAC THEN CONTINUOUS_TAC) ORELSE
    (tac_1' THEN CONJ_TAC THENL
     [CONTINUOUS_TAC; REWRITE_TAC[NETLIMIT_AT; NETLIMIT_WITHIN]]) ORELSE
    (tac_2' THEN REPEAT CONJ_TAC THENL
     [CONTINUOUS_TAC; CONTINUOUS_TAC;
      REWRITE_TAC[NETLIMIT_AT; NETLIMIT_WITHIN]]) ORELSE
    ALL_TAC) gl in
  CONTINUOUS_TAC;;

(* ------------------------------------------------------------------------- *)
(* Hence a limit calculator                                                  *)
(* ------------------------------------------------------------------------- *)

let LIM_TAC =
  MATCH_MP_TAC LIM_CONTINUOUS THEN CONJ_TAC THENL
   [CONTINUOUS_TAC; REWRITE_TAC[NETLIMIT_AT; NETLIMIT_WITHIN]];;

(* ------------------------------------------------------------------------- *)
(* Continuity of the norm.                                                   *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_AT_CX_NORM = Miz3_inline.prove
 (`!z:real^N. (\z. Cx(norm z)) continuous at z`,
  ("@binding:Multivariate/canal.ml:854:4:CONTINUOUS_AT_CX_NORM:0", {miz|!(z:real^N). ((\z. Cx (norm z)) continuous at z)
proof
  forall z e.
      &0 < e
      ==> (exists d.
               &0 < d /\
               (forall (x' :real^N).
                    norm ((x' :real^N) - z) < d
                    ==> abs (norm (x' :real^N) - norm z) < e)) [sufficient] by MESON_TAC
    [NORM_ARITH
       `norm(a - b:real^N) < d ==> abs(norm a - norm b) < d`];
qed by REWRITE_TAC [continuous_at; dist; GSYM CX_SUB; COMPLEX_NORM_CX], sufficient;
|miz}));;

let CONTINUOUS_WITHIN_CX_NORM = Miz3_inline.prove
 (`!z:real^N s. (\z. Cx(norm z)) continuous (at z within s)`,
  ("@binding:Multivariate/canal.ml:859:4:CONTINUOUS_WITHIN_CX_NORM:0", {miz|!(z:real^N) s. ((\z. Cx (norm z)) continuous at z within s) by SIMP_TAC [CONTINUOUS_AT_CX_NORM; CONTINUOUS_AT_WITHIN];
|miz}));;

let CONTINUOUS_ON_CX_NORM = Miz3_inline.prove
 (`!s. (\z. Cx(norm z)) continuous_on s`,
  ("@binding:Multivariate/canal.ml:863:4:CONTINUOUS_ON_CX_NORM:0", {miz|!(s:real^?1669770->bool). ((\z. Cx (norm z)) continuous_on s) by SIMP_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; CONTINUOUS_WITHIN_CX_NORM];
|miz}));;

let CONTINUOUS_AT_CX_DOT = Miz3_inline.prove
 (`!c z:real^N. (\z. Cx(c dot z)) continuous at z`,
  ("@binding:Multivariate/canal.ml:867:4:CONTINUOUS_AT_CX_DOT:0", {miz|!(c:real^N) z. ((\z. Cx (c dot z)) continuous at z)
proof
  let c z be real^N;
  linear (\z. Cx (c dot z)) [sufficient] by REWRITE_TAC [linear; DOT_RADD; DOT_RMUL; CX_ADD; COMPLEX_CMUL; CX_MUL];
qed by MATCH_MP_TAC LINEAR_CONTINUOUS_AT, sufficient;
|miz}));;

let CONTINUOUS_WITHIN_CX_DOT = Miz3_inline.prove
 (`!c z:real^N s. (\z. Cx(c dot z)) continuous (at z within s)`,
  ("@binding:Multivariate/canal.ml:872:4:CONTINUOUS_WITHIN_CX_DOT:0", {miz|!(c:real^N) z s. ((\z. Cx (c dot z)) continuous at z within s) by SIMP_TAC [CONTINUOUS_AT_CX_DOT; CONTINUOUS_AT_WITHIN];
|miz}));;

let CONTINUOUS_ON_CX_DOT = Miz3_inline.prove
 (`!s c:real^N. (\z. Cx(c dot z)) continuous_on s`,
  ("@binding:Multivariate/canal.ml:876:4:CONTINUOUS_ON_CX_DOT:0", {miz|!(s:real^N->bool) c. ((\z. Cx (c dot z)) continuous_on s) by SIMP_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; CONTINUOUS_WITHIN_CX_DOT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Continuity switching range between complex and real^1                     *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_CX_DROP = Miz3_inline.prove
 (`!net f. f continuous net ==> (\x. Cx(drop(f x))) continuous net`,
  ("@binding:Multivariate/canal.ml:884:4:CONTINUOUS_CX_DROP:0", {miz|!(net:(?1669869)net) f. (f continuous net ==> (\x. Cx (drop (f x))) continuous net)
proof
  forall net (f :?1669869->real^1).
      (forall e.
           &0 < e
           ==> eventually
               (\x.
                    dist
                    ((f :?1669869->real^1) x,
                     (f :?1669869->real^1) (netlimit net)) <
                    e)
               net)
      ==> (forall e.
               &0 < e
               ==> eventually
                   (\x.
                        dist
                        (Cx (drop ((f :?1669869->real^1) x)),
                         Cx (drop ((f :?1669869->real^1) (netlimit net)))) <
                        e)
                   net) [sufficient] by REWRITE_TAC [dist; GSYM CX_SUB; COMPLEX_NORM_CX; GSYM DROP_SUB; GSYM NORM_1];
qed by REWRITE_TAC [continuous; tendsto], sufficient;
|miz}));;

let CONTINUOUS_ON_CX_DROP = Miz3_inline.prove
 (`!f s. f continuous_on s ==> (\x. Cx(drop(f x))) continuous_on s`,
  ("@binding:Multivariate/canal.ml:890:4:CONTINUOUS_ON_CX_DROP:0", {miz|!(f:real^?1669888->real^1) s. (f continuous_on s ==> (\x. Cx (drop (f x))) continuous_on s) by SIMP_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; CONTINUOUS_CX_DROP];
|miz}));;

let CONTINUOUS_CX_LIFT = Miz3_inline.prove
 (`!f. (\x. Cx(f x)) continuous net <=> (\x. lift(f x)) continuous net`,
  ("@binding:Multivariate/canal.ml:894:4:CONTINUOUS_CX_LIFT:0", {miz|parameter net be (?1669916)net;
forall f.
    (\x. Cx (f x)) continuous net <=> (\x. lift (f x)) continuous net by REWRITE_TAC [continuous; tendsto; dist; GSYM CX_SUB; GSYM LIFT_SUB; COMPLEX_NORM_CX; NORM_LIFT];
|miz}));;

let CONTINUOUS_ON_CX_LIFT = Miz3_inline.prove
 (`!f s. (\x. Cx(f x)) continuous_on s <=> (\x. lift(f x)) continuous_on s`,
  ("@binding:Multivariate/canal.ml:899:4:CONTINUOUS_ON_CX_LIFT:0", {miz|!(f:real^?1669939->real) s. ((\x. Cx (f x)) continuous_on s <=> (\x. lift (f x)) continuous_on s) by REWRITE_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; CONTINUOUS_CX_LIFT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Linearity and continuity of the components.                               *)
(* ------------------------------------------------------------------------- *)

let LINEAR_CX_RE = Miz3_inline.prove
 (`linear(Cx o Re)`,
  ("@binding:Multivariate/canal.ml:907:4:LINEAR_CX_RE:0", {miz|linear (Cx o Re) by SIMP_TAC [linear; o_THM; COMPLEX_CMUL; RE_ADD; RE_MUL_CX; CX_MUL; CX_ADD];
|miz}));;

let CONTINUOUS_AT_CX_RE = Miz3_inline.prove
 (`!z. (Cx o Re) continuous at z`,
  ("@binding:Multivariate/canal.ml:911:4:CONTINUOUS_AT_CX_RE:0", {miz|forall z. Cx o Re continuous at z by SIMP_TAC [LINEAR_CONTINUOUS_AT; LINEAR_CX_RE];
|miz}));;

let CONTINUOUS_ON_CX_RE = Miz3_inline.prove
 (`!s. (Cx o Re) continuous_on s`,
  ("@binding:Multivariate/canal.ml:915:4:CONTINUOUS_ON_CX_RE:0", {miz|forall s. Cx o Re continuous_on s by SIMP_TAC [LINEAR_CONTINUOUS_ON; LINEAR_CX_RE];
|miz}));;

let LINEAR_CX_IM = Miz3_inline.prove
 (`linear(Cx o Im)`,
  ("@binding:Multivariate/canal.ml:919:4:LINEAR_CX_IM:0", {miz|linear (Cx o Im) by SIMP_TAC [linear; o_THM; COMPLEX_CMUL; IM_ADD; IM_MUL_CX; CX_MUL; CX_ADD];
|miz}));;

let CONTINUOUS_AT_CX_IM = Miz3_inline.prove
 (`!z. (Cx o Im) continuous at z`,
  ("@binding:Multivariate/canal.ml:923:4:CONTINUOUS_AT_CX_IM:0", {miz|forall z. Cx o Im continuous at z by SIMP_TAC [LINEAR_CONTINUOUS_AT; LINEAR_CX_IM];
|miz}));;

let CONTINUOUS_ON_CX_IM = Miz3_inline.prove
 (`!s. (Cx o Im) continuous_on s`,
  ("@binding:Multivariate/canal.ml:927:4:CONTINUOUS_ON_CX_IM:0", {miz|forall s. Cx o Im continuous_on s by SIMP_TAC [LINEAR_CONTINUOUS_ON; LINEAR_CX_IM];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Complex differentiability.                                                *)
(* ------------------------------------------------------------------------- *)

parse_as_infix ("has_complex_derivative",(12,"right"));;
parse_as_infix ("complex_differentiable",(12,"right"));;
parse_as_infix ("holomorphic_on",(12,"right"));;

let has_complex_derivative = new_definition
 `(f has_complex_derivative f') net <=> (f has_derivative (\x. f' * x)) net`;;

let complex_differentiable = new_definition
 `f complex_differentiable net <=> ?f'. (f has_complex_derivative f') net`;;

let complex_derivative = new_definition
 `complex_derivative f x = @f'. (f has_complex_derivative f') (at x)`;;

let higher_complex_derivative = define
 `higher_complex_derivative 0 f = f /\
  (!n. higher_complex_derivative (SUC n) f =
                complex_derivative (higher_complex_derivative n f))`;;

let holomorphic_on = new_definition
 `f holomorphic_on s <=>
     !x. x IN s ==> ?f'. (f has_complex_derivative f') (at x within s)`;;

let HOLOMORPHIC_ON_EMPTY = Miz3_inline.prove
 (`!f. f holomorphic_on {}`,
  ("@binding:Multivariate/canal.ml:957:4:HOLOMORPHIC_ON_EMPTY:0", {miz|forall f. f holomorphic_on {} by REWRITE_TAC [holomorphic_on; NOT_IN_EMPTY];
|miz}));;

let HOLOMORPHIC_ON_DIFFERENTIABLE = Miz3_inline.prove
 (`!f s. f holomorphic_on s <=>
         !x. x IN s ==> f complex_differentiable (at x within s)`,
  ("@binding:Multivariate/canal.ml:961:4:HOLOMORPHIC_ON_DIFFERENTIABLE:0", {miz|forall f s.
    f holomorphic_on s <=>
    (forall x. x IN s ==> f complex_differentiable at x within s) by REWRITE_TAC [holomorphic_on; complex_differentiable];
|miz}));;

let HOLOMORPHIC_ON_OPEN = Miz3_inline.prove
 (`!f s. open s
         ==> (f holomorphic_on s <=>
              !x. x IN s ==> ?f'. (f has_complex_derivative f') (at x))`,
  ("@binding:Multivariate/canal.ml:966:4:HOLOMORPHIC_ON_OPEN:0", {miz|!f s. (open s
==> (f holomorphic_on s <=>
     (forall x.
          x IN s ==> (exists f'. (f has_complex_derivative f') (at x)))))
proof
  forall f s.
      open s
      ==> ((forall x.
                x IN s
                ==> (exists f'.
                         (f has_derivative (\x. f' * x)) (at x within s))) <=>
           (forall x.
                x IN s
                ==> (exists f'. (f has_derivative (\x. f' * x)) (at x)))) [sufficient] by (REWRITE_TAC [has_derivative_at; has_derivative_within] THEN SIMP_TAC [LIM_WITHIN_OPEN]);
qed by REWRITE_TAC [holomorphic_on; has_complex_derivative], sufficient;
|miz}));;

let HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_WITHIN = Miz3_inline.prove
 (`!f s x. f holomorphic_on s /\ x IN s
           ==> f complex_differentiable (at x within s)`,
  ("@binding:Multivariate/canal.ml:974:4:HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_WITHIN:0", {miz|forall f s x.
    f holomorphic_on s /\ x IN s
    ==> f complex_differentiable at x within s by MESON_TAC [HOLOMORPHIC_ON_DIFFERENTIABLE];
|miz}));;

let HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT = Miz3_inline.prove
 (`!f s x. f holomorphic_on s /\ open s /\ x IN s
           ==> f complex_differentiable (at x)`,
  ("@binding:Multivariate/canal.ml:979:4:HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT:0", {miz|forall f s x.
    f holomorphic_on s /\ open s /\ x IN s
    ==> f complex_differentiable at x by MESON_TAC [HOLOMORPHIC_ON_OPEN; complex_differentiable];
|miz}));;

let HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT = Miz3_inline.prove
 (`!f f' x. (f has_complex_derivative f') (at x) ==> f continuous at x`,
  ("@binding:Multivariate/canal.ml:984:4:HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT:0", {miz|forall f f' x.
    (f has_complex_derivative f') (at x) ==> f continuous at x by (REWRITE_TAC [has_complex_derivative] THEN MESON_TAC [differentiable; DIFFERENTIABLE_IMP_CONTINUOUS_AT]);
|miz}));;

let HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_WITHIN = Miz3_inline.prove
 (`!f f' x s. (f has_complex_derivative f') (at x within s)
              ==> f continuous (at x within s)`,
  ("@binding:Multivariate/canal.ml:989:4:HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_WITHIN:0", {miz|forall f f' x s.
    (f has_complex_derivative f') (at x within s)
    ==> f continuous at x within s by (REWRITE_TAC [has_complex_derivative] THEN MESON_TAC [differentiable; DIFFERENTIABLE_IMP_CONTINUOUS_WITHIN]);
|miz}));;

let COMPLEX_DIFFERENTIABLE_IMP_DIFFERENTIABLE = Miz3_inline.prove
 (`!net f. f complex_differentiable net ==> f differentiable net`,
  ("@binding:Multivariate/canal.ml:995:4:COMPLEX_DIFFERENTIABLE_IMP_DIFFERENTIABLE:0", {miz|forall net f. f complex_differentiable net ==> f differentiable net by (SIMP_TAC [complex_differentiable; differentiable; has_complex_derivative] THEN MESON_TAC []);
|miz}));;

let COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT = Miz3_inline.prove
 (`!f x. f complex_differentiable at x ==> f continuous at x`,
  ("@binding:Multivariate/canal.ml:1000:4:COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT:0", {miz|forall f x. f complex_differentiable at x ==> f continuous at x by MESON_TAC [HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT; complex_differentiable];
|miz}));;

let COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_WITHIN = Miz3_inline.prove
 (`!f x s. f complex_differentiable (at x within s)
           ==> f continuous (at x within s)`,
  ("@binding:Multivariate/canal.ml:1004:4:COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_WITHIN:0", {miz|forall f x s.
    f complex_differentiable at x within s
    ==> f continuous at x within s by MESON_TAC
  [COMPLEX_DIFFERENTIABLE_IMP_DIFFERENTIABLE;
  DIFFERENTIABLE_IMP_CONTINUOUS_WITHIN];
|miz}));;

let HOLOMORPHIC_ON_IMP_CONTINUOUS_ON = Miz3_inline.prove
 (`!f s. f holomorphic_on s ==> f continuous_on s`,
  ("@binding:Multivariate/canal.ml:1010:4:HOLOMORPHIC_ON_IMP_CONTINUOUS_ON:0", {miz|forall f s. f holomorphic_on s ==> f continuous_on s
proof
  forall f s.
      (forall x.
           x IN s
           ==> (exists f'. (f has_complex_derivative f') (at x within s)))
      ==> (forall x. x IN s ==> f continuous at x within s) [sufficient] by (REWRITE_TAC [has_complex_derivative] THEN MESON_TAC [DIFFERENTIABLE_IMP_CONTINUOUS_WITHIN; differentiable]);
qed by REWRITE_TAC [holomorphic_on; CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN], sufficient;
|miz}));;

let HOLOMORPHIC_ON_SUBSET = Miz3_inline.prove
 (`!f s t. f holomorphic_on s /\ t SUBSET s ==> f holomorphic_on t`,
  ("@binding:Multivariate/canal.ml:1016:4:HOLOMORPHIC_ON_SUBSET:0", {miz|forall f s t. f holomorphic_on s /\ t SUBSET s ==> f holomorphic_on t by (REWRITE_TAC [holomorphic_on; has_complex_derivative] THEN MESON_TAC [SUBSET; HAS_DERIVATIVE_WITHIN_SUBSET]);
|miz}));;

let HAS_COMPLEX_DERIVATIVE_WITHIN_SUBSET = Miz3_inline.prove
 (`!f s t x. (f has_complex_derivative f') (at x within s) /\ t SUBSET s
             ==> (f has_complex_derivative f') (at x within t)`,
  ("@binding:Multivariate/canal.ml:1021:4:HAS_COMPLEX_DERIVATIVE_WITHIN_SUBSET:0", {miz|parameter f' be real^2;
forall f s t x.
    (f has_complex_derivative f') (at x within s) /\ t SUBSET s
    ==> (f has_complex_derivative f') (at x within t) by REWRITE_TAC [has_complex_derivative; HAS_DERIVATIVE_WITHIN_SUBSET];
|miz}));;

let COMPLEX_DIFFERENTIABLE_WITHIN_SUBSET = Miz3_inline.prove
 (`!f s t. f complex_differentiable (at x within s) /\ t SUBSET s
           ==> f complex_differentiable (at x within t)`,
  ("@binding:Multivariate/canal.ml:1026:4:COMPLEX_DIFFERENTIABLE_WITHIN_SUBSET:0", {miz|parameter x be real^2;
forall f s t.
    f complex_differentiable at x within s /\ t SUBSET s
    ==> f complex_differentiable at x within t by (REWRITE_TAC [complex_differentiable] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_WITHIN_SUBSET]);
|miz}));;

let HAS_COMPLEX_DERIVATIVE_AT_WITHIN = Miz3_inline.prove
 (`!f f' x s. (f has_complex_derivative f') (at x)
              ==> (f has_complex_derivative f') (at x within s)`,
  ("@binding:Multivariate/canal.ml:1032:4:HAS_COMPLEX_DERIVATIVE_AT_WITHIN:0", {miz|forall f f' x s.
    (f has_complex_derivative f') (at x)
    ==> (f has_complex_derivative f') (at x within s) by REWRITE_TAC [has_complex_derivative; HAS_DERIVATIVE_AT_WITHIN];
|miz}));;

let HAS_COMPLEX_DERIVATIVE_WITHIN_OPEN = Miz3_inline.prove
 (`!f f' a s.
         a IN s /\ open s
         ==> ((f has_complex_derivative f') (at a within s) <=>
              (f has_complex_derivative f') (at a))`,
  ("@binding:Multivariate/canal.ml:1037:4:HAS_COMPLEX_DERIVATIVE_WITHIN_OPEN:0", {miz|forall f f' a s.
    a IN s /\ open s
    ==> ((f has_complex_derivative f') (at a within s) <=>
         (f has_complex_derivative f') (at a)) by REWRITE_TAC [has_complex_derivative; HAS_DERIVATIVE_WITHIN_OPEN];
|miz}));;

let COMPLEX_DIFFERENTIABLE_AT_WITHIN = Miz3_inline.prove
 (`!f s z. f complex_differentiable (at z)
           ==> f complex_differentiable (at z within s)`,
  ("@binding:Multivariate/canal.ml:1044:4:COMPLEX_DIFFERENTIABLE_AT_WITHIN:0", {miz|forall f s z.
    f complex_differentiable at z
    ==> f complex_differentiable at z within s by (REWRITE_TAC [complex_differentiable] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_AT_WITHIN]);
|miz}));;

let HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN = Miz3_inline.prove
 (`!f f' g x s d.
       &0 < d /\ x IN s /\
       (!x'. x' IN s /\ dist (x',x) < d ==> f x' = g x') /\
       (f has_complex_derivative f') (at x within s)
       ==> (g has_complex_derivative f') (at x within s)`,
  ("@binding:Multivariate/canal.ml:1050:4:HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN:0", {miz|forall f f' g x s d.
    &0 < d /\
    x IN s /\
    (forall x'. x' IN s /\ dist (x',x) < d ==> f x' = g x') /\
    (f has_complex_derivative f') (at x within s)
    ==> (g has_complex_derivative f') (at x within s) by (REWRITE_TAC [has_complex_derivative] THEN MESON_TAC [HAS_DERIVATIVE_TRANSFORM_WITHIN]);
|miz}));;

let HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN = Miz3_inline.prove
  (`!f g f' s z. open s /\ z IN s /\ (!w. w IN s ==> f w = g w) /\
                 (f has_complex_derivative f') (at z)
                 ==> (g has_complex_derivative f') (at z)`,
   ("@binding:Multivariate/canal.ml:1059:4:HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN:0", {miz|forall f g f' s z.
    open s /\
    z IN s /\
    (forall w. w IN s ==> f w = g w) /\
    (f has_complex_derivative f') (at z)
    ==> (g has_complex_derivative f') (at z) by (REWRITE_TAC [has_complex_derivative] THEN ASM_MESON_TAC [HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN]);
|miz}));;

let HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT = Miz3_inline.prove
 (`!f f' g x d.
       &0 < d /\ (!x'. dist (x',x) < d ==> f x' = g x') /\
       (f has_complex_derivative f') (at x)
       ==> (g has_complex_derivative f') (at x)`,
  ("@binding:Multivariate/canal.ml:1066:4:HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT:0", {miz|forall f f' g x d.
    &0 < d /\
    (forall x'. dist (x',x) < d ==> f x' = g x') /\
    (f has_complex_derivative f') (at x)
    ==> (g has_complex_derivative f') (at x) by (ONCE_REWRITE_TAC [GSYM WITHIN_UNIV] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN; IN_UNIV]);
|miz}));;

let HAS_COMPLEX_DERIVATIVE_ZERO_CONSTANT = Miz3_inline.prove
 (`!f s.
        convex s /\
        (!x. x IN s ==> (f has_complex_derivative Cx(&0)) (at x within s))
        ==> ?c. !x. x IN s ==> f(x) = c`,
  ("@binding:Multivariate/canal.ml:1074:4:HAS_COMPLEX_DERIVATIVE_ZERO_CONSTANT:0", {miz|forall f s.
    convex s /\
    (forall x.
         x IN s ==> (f has_complex_derivative Cx (&0)) (at x within s))
    ==> (exists c. forall x. x IN s ==> f x = c) by REWRITE_TAC [has_complex_derivative; COMPLEX_MUL_LZERO; GSYM COMPLEX_VEC_0; HAS_DERIVATIVE_ZERO_CONSTANT];
|miz}));;

let HAS_COMPLEX_DERIVATIVE_ZERO_UNIQUE = Miz3_inline.prove
 (`!f s c a.
        convex s /\ a IN s /\ f a = c /\
        (!x. x IN s ==> (f has_complex_derivative Cx(&0)) (at x within s))
        ==> !x. x IN s ==> f(x) = c`,
  ("@binding:Multivariate/canal.ml:1082:4:HAS_COMPLEX_DERIVATIVE_ZERO_UNIQUE:0", {miz|forall f s c a.
    convex s /\
    a IN s /\
    f a = c /\
    (forall x.
         x IN s ==> (f has_complex_derivative Cx (&0)) (at x within s))
    ==> (forall x. x IN s ==> f x = c) by REWRITE_TAC [has_complex_derivative; COMPLEX_MUL_LZERO; GSYM COMPLEX_VEC_0; HAS_DERIVATIVE_ZERO_UNIQUE];
|miz}));;

let HAS_COMPLEX_DERIVATIVE_ZERO_CONNECTED_CONSTANT = Miz3_inline.prove
 (`!f s.
        open s /\ connected s /\
        (!x. x IN s ==> (f has_complex_derivative Cx(&0)) (at x))
        ==> ?c. !x. x IN s ==> f(x) = c`,
  ("@binding:Multivariate/canal.ml:1090:4:HAS_COMPLEX_DERIVATIVE_ZERO_CONNECTED_CONSTANT:0", {miz|forall f s.
    open s /\
    connected s /\
    (forall x. x IN s ==> (f has_complex_derivative Cx (&0)) (at x))
    ==> (exists c. forall x. x IN s ==> f x = c) by REWRITE_TAC [has_complex_derivative; COMPLEX_MUL_LZERO; GSYM COMPLEX_VEC_0; HAS_DERIVATIVE_ZERO_CONNECTED_CONSTANT];
|miz}));;

let HAS_COMPLEX_DERIVATIVE_ZERO_CONNECTED_UNIQUE = Miz3_inline.prove
 (`!f s c a.
        open s /\ connected s /\ a IN s /\ f a = c /\
        (!x. x IN s ==> (f has_complex_derivative Cx(&0)) (at x))
        ==> !x. x IN s ==> f(x) = c`,
  ("@binding:Multivariate/canal.ml:1098:4:HAS_COMPLEX_DERIVATIVE_ZERO_CONNECTED_UNIQUE:0", {miz|forall f s c a.
    open s /\
    connected s /\
    a IN s /\
    f a = c /\
    (forall x. x IN s ==> (f has_complex_derivative Cx (&0)) (at x))
    ==> (forall x. x IN s ==> f x = c) by REWRITE_TAC [has_complex_derivative; COMPLEX_MUL_LZERO; GSYM COMPLEX_VEC_0; HAS_DERIVATIVE_ZERO_CONNECTED_UNIQUE];
|miz}));;

let COMPLEX_DIFF_CHAIN_WITHIN = Miz3_inline.prove
 (`!f g f' g' x s.
        (f has_complex_derivative f') (at x within s) /\
        (g has_complex_derivative g') (at (f x) within (IMAGE f s))
        ==> ((g o f) has_complex_derivative (g' * f'))(at x within s)`,
  ("@binding:Multivariate/canal.ml:1106:4:COMPLEX_DIFF_CHAIN_WITHIN:0", {miz|forall f g f' g' x s.
    (f has_complex_derivative f') (at x within s) /\
    (g has_complex_derivative g') (at (f x) within IMAGE f s)
    ==> (g o f has_complex_derivative g' * f') (at x within s)
proof
  let f g be real^2->real^2;
  let f' g' x be real^2;
  let s be real^2->bool;
  (f has_derivative (\x. f' * x)) (at x within s) /\
  (g has_derivative (\x. g' * x)) (at (f x) within IMAGE f s)
  ==> (g o f has_derivative (\x. (g' * f') * x)) (at x within s) [sufficient] by (DISCH_THEN ((o) MP_TAC (MATCH_MP DIFF_CHAIN_WITHIN)) THEN REWRITE_TAC [o_DEF; COMPLEX_MUL_ASSOC]);
qed by REWRITE_TAC [has_complex_derivative], sufficient;
|miz}));;

let COMPLEX_DIFF_CHAIN_AT = Miz3_inline.prove
 (`!f g f' g' x.
        (f has_complex_derivative f') (at x) /\
        (g has_complex_derivative g') (at (f x))
        ==> ((g o f) has_complex_derivative (g' * f')) (at x)`,
  ("@binding:Multivariate/canal.ml:1115:4:COMPLEX_DIFF_CHAIN_AT:0", {miz|forall f g f' g' x.
    (f has_complex_derivative f') (at x) /\
    (g has_complex_derivative g') (at (f x))
    ==> (g o f has_complex_derivative g' * f') (at x)
proof
  forall f g f' g' x.
      (f has_complex_derivative f') (at x within (:real^2)) /\
      (g has_complex_derivative g') (at (f x) within (:real^2))
      ==> (g o f has_complex_derivative g' * f') (at x within (:real^2)) [sufficient] by ASM_MESON_TAC
    [COMPLEX_DIFF_CHAIN_WITHIN;
    SUBSET_UNIV;
    HAS_COMPLEX_DERIVATIVE_WITHIN_SUBSET];
qed by ONCE_REWRITE_TAC [GSYM WITHIN_UNIV], sufficient;
|miz}));;

let HAS_COMPLEX_DERIVATIVE_CHAIN = Miz3_inline.prove
 (`!P f g.
        (!x. P x ==> (g has_complex_derivative g'(x)) (at x))
        ==> (!x s. (f has_complex_derivative f') (at x within s) /\ P(f x)
                   ==> ((\x. g(f x)) has_complex_derivative f' * g'(f x))
                       (at x within s)) /\
            (!x. (f has_complex_derivative f') (at x) /\ P(f x)
                 ==> ((\x. g(f x)) has_complex_derivative f' * g'(f x))
                     (at x))`,
  ("@binding:Multivariate/canal.ml:1124:4:HAS_COMPLEX_DERIVATIVE_CHAIN:0", {miz|parameter f' be real^2;
parameter g' be real^2->real^2;
forall P f g.
    (forall x. P x ==> (g has_complex_derivative g' x) (at x))
    ==> (forall x s.
             (f has_complex_derivative f') (at x within s) /\ P (f x)
             ==> ((\x. g (f x)) has_complex_derivative f' * g' (f x))
                 (at x within s)) /\
        (forall x.
             (f has_complex_derivative f') (at x) /\ P (f x)
             ==> ((\x. g (f x)) has_complex_derivative f' * g' (f x))
                 (at x))
proof
  now [first]
    let P s be real^2->bool;
    let g f be real^2->real^2;
    let x be real^2;
    assume forall x. P x ==> (g has_complex_derivative g' x) (at x) [hyp];
    assume (f has_complex_derivative f') (at x within s) [hyp2];
    assume P (f x) [hyp3];
    thus ((\x. g (f x)) has_complex_derivative f' * g' (f x)) (at x within s)
    proof
      (g o f has_complex_derivative g' (f x) * f') (at x within s) [sufficient2] by ASM_MESON_TAC
        [COMPLEX_DIFF_CHAIN_WITHIN;
        COMPLEX_DIFF_CHAIN_AT;
        HAS_COMPLEX_DERIVATIVE_AT_WITHIN], hyp, hyp2, hyp3;
      (g o f has_complex_derivative f' * g' (f x)) (at x within s) [sufficient] by ONCE_REWRITE_TAC [COMPLEX_MUL_SYM], sufficient2;
    qed by REWRITE_TAC [GSYM o_DEF], sufficient;
  end;
  now [second]
    let P be real^2->bool;
    let g f be real^2->real^2;
    let x be real^2;
    assume forall x. P x ==> (g has_complex_derivative g' x) (at x) [hyp4];
    assume (f has_complex_derivative f') (at x) [hyp5];
    assume P (f x) [hyp6];
    thus ((\x. g (f x)) has_complex_derivative f' * g' (f x)) (at x)
    proof
      (g o f has_complex_derivative g' (f x) * f') (at x) [sufficient4] by ASM_MESON_TAC
        [COMPLEX_DIFF_CHAIN_WITHIN;
        COMPLEX_DIFF_CHAIN_AT;
        HAS_COMPLEX_DERIVATIVE_AT_WITHIN], hyp4, hyp5, hyp6;
      (g o f has_complex_derivative f' * g' (f x)) (at x) [sufficient3] by ONCE_REWRITE_TAC [COMPLEX_MUL_SYM], sufficient4;
    qed by REWRITE_TAC [GSYM o_DEF], sufficient3;
  end;
qed by REPEAT STRIP_TAC, first, second;
|miz}));;

let HAS_COMPLEX_DERIVATIVE_CHAIN_UNIV = Miz3_inline.prove
 (`!f g. (!x. (g has_complex_derivative g'(x)) (at x))
         ==> (!x s. (f has_complex_derivative f') (at x within s)
                    ==> ((\x. g(f x)) has_complex_derivative f' * g'(f x))
                        (at x within s)) /\
             (!x. (f has_complex_derivative f') (at x)
                  ==> ((\x. g(f x)) has_complex_derivative f' * g'(f x))
                      (at x))`,
  ("@binding:Multivariate/canal.ml:1138:4:HAS_COMPLEX_DERIVATIVE_CHAIN_UNIV:0", {miz|parameter f' be real^2;
parameter g' be real^2->real^2;
!f g. ((forall x. (g has_complex_derivative g' x) (at x))
==> (forall x s.
         (f has_complex_derivative f') (at x within s)
         ==> ((\x. g (f x)) has_complex_derivative f' * g' (f x))
             (at x within s)) /\
    (forall x.
         (f has_complex_derivative f') (at x)
         ==> ((\x. g (f x)) has_complex_derivative f' * g' (f x))
             (at x))) by (MP_TAC (SPEC `\x:complex. T` HAS_COMPLEX_DERIVATIVE_CHAIN) THEN SIMP_TAC []);
|miz}));;

let COMPLEX_DERIVATIVE_UNIQUE_AT = Miz3_inline.prove
 (`!f z f' f''.
        (f has_complex_derivative f') (at z) /\
        (f has_complex_derivative f'') (at z)
        ==> f' = f''`,
  ("@binding:Multivariate/canal.ml:1148:4:COMPLEX_DERIVATIVE_UNIQUE_AT:0", {miz|forall f z f' f''.
    (f has_complex_derivative f') (at z) /\
    (f has_complex_derivative f'') (at z)
    ==> f' = f''
proof
  let f be real^2->real^2;
  let z f' f'' be real^2;
  (\x. f' * x) = (\x. f'' * x) ==> f' = f'' [sufficient2] by (DISCH_THEN ((o) MP_TAC (C AP_THM `Cx(&1)`)) THEN REWRITE_TAC [COMPLEX_MUL_RID]);
  (f has_derivative (\x. f' * x)) (at z) /\
  (f has_derivative (\x. f'' * x)) (at z)
  ==> f' = f'' [sufficient] by DISCH_THEN ((o) MP_TAC (MATCH_MP FRECHET_DERIVATIVE_UNIQUE_AT)), sufficient2;
qed by REWRITE_TAC [has_complex_derivative], sufficient;
|miz}));;

let HIGHER_COMPLEX_DERIVATIVE_1 = Miz3_inline.prove
 (`!f z. higher_complex_derivative 1 f z = complex_derivative f z`,
  ("@binding:Multivariate/canal.ml:1158:4:HIGHER_COMPLEX_DERIVATIVE_1:0", {miz|forall f z. higher_complex_derivative 1 f z = complex_derivative f z by REWRITE_TAC [num_CONV `1`; higher_complex_derivative];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A more direct characterization.                                           *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_WITHIN = Miz3_inline.prove
 (`!f s a. (f has_complex_derivative f') (at a within s) <=>
           ((\x. (f(x) - f(a)) / (x - a)) --> f') (at a within s)`,
  ("@binding:Multivariate/canal.ml:1166:4:HAS_COMPLEX_DERIVATIVE_WITHIN:0", {miz|parameter f' be real^2;
forall f s a.
    (f has_complex_derivative f') (at a within s) <=>
    ((\x. (f x - f a) / (x - a)) --> f') (at a within s)
proof
  forall f s a.
      linear (\x. f' * x) /\
      ((\y. inv (norm (y - a)) % (f y - (f a + f' * (y - a)))) --> vec 0)
      (at a within s) <=>
      ((\x. (f x - f a) / (x - a)) --> f') (at a within s) [sufficient]
  proof
    let f be real^2->real^2;
    let s be real^2->bool;
    let a be real^2;
    (forall e.
         &0 < e
         ==> (exists d.
                  &0 < d /\
                  (forall x.
                       x IN s /\ ~(x = a) /\ norm (x - a) < d
                       ==> abs (inv (norm (x - a))) *
                           norm (f x - (f a + f' * (x - a))) <
                           e))) <=>
    (forall e.
         &0 < e
         ==> (exists d.
                  &0 < d /\
                  (forall x.
                       x IN s /\ ~(x = a) /\ norm (x - a) < d
                       ==> norm (inv (x - a) * (f x - f a - f' * (x - a))) <
                           e))) [sufficient6] by REWRITE_TAC
      [REAL_ABS_INV;
      COMPLEX_NORM_MUL;
      REAL_ABS_NORM;
      COMPLEX_NORM_INV;
      VECTOR_ARITH `a:complex - (b + c) = a - b - c`];
    (forall e.
         &0 < e
         ==> (exists d.
                  &0 < d /\
                  (forall x.
                       x IN s /\ ~(x = a) /\ norm (x - a) < d
                       ==> abs (inv (norm (x - a))) *
                           norm (f x - (f a + f' * (x - a))) <
                           e))) <=>
    (forall e.
         &0 < e
         ==> (exists d.
                  &0 < d /\
                  (forall x.
                       x IN s /\ ~(x = a) /\ norm (x - a) < d
                       ==> norm ((f x - f a) / (x - a) - f') < e))) [sufficient5] by SIMP_TAC
      [COMPLEX_FIELD
         `~(x:complex = a) ==> y / (x - a) - z = inv(x - a) * (y - z * (x - a))`], sufficient6;
    (forall e.
         &0 < e
         ==> (exists d.
                  &0 < d /\
                  (forall x.
                       x IN s /\ &0 < norm (x - a) /\ norm (x - a) < d
                       ==> abs (inv (norm (x - a))) *
                           norm (f x - (f a + f' * (x - a))) <
                           e))) <=>
    (forall e.
         &0 < e
         ==> (exists d.
                  &0 < d /\
                  (forall x.
                       x IN s /\ &0 < norm (x - a) /\ norm (x - a) < d
                       ==> norm ((f x - f a) / (x - a) - f') < e))) [sufficient4] by REWRITE_TAC [NORM_POS_LT; VECTOR_SUB_EQ], sufficient5;
    ((\y. inv (norm (y - a)) % (f y - (f a + f' * (y - a)))) --> vec 0)
    (at a within s) <=>
    ((\x. (\x. (f x - f a) / (x - a)) x - f') --> vec 0) (at a within s) [sufficient3] by REWRITE_TAC [LIM_WITHIN; dist; VECTOR_SUB_RZERO; NORM_MUL], sufficient4;
    ((\y. inv (norm (y - a)) % (f y - (f a + f' * (y - a)))) --> vec 0)
    (at a within s) <=>
    ((\x. (f x - f a) / (x - a)) --> f') (at a within s) [sufficient2] by GEN_REWRITE_TAC RAND_CONV [LIM_NULL], sufficient3;
  qed by REWRITE_TAC [LINEAR_COMPLEX_MUL], sufficient2;
qed by REWRITE_TAC [has_complex_derivative; has_derivative_within], sufficient;
|miz}));;

let HAS_COMPLEX_DERIVATIVE_AT = Miz3_inline.prove
 (`!f a. (f has_complex_derivative f') (at a) <=>
         ((\x. (f(x) - f(a)) / (x - a)) --> f') (at a)`,
  ("@binding:Multivariate/canal.ml:1178:4:HAS_COMPLEX_DERIVATIVE_AT:0", {miz|parameter f' be real^2;
forall f a.
    (f has_complex_derivative f') (at a) <=>
    ((\x. (f x - f a) / (x - a)) --> f') (at a) by (ONCE_REWRITE_TAC [GSYM WITHIN_UNIV] THEN REWRITE_TAC [HAS_COMPLEX_DERIVATIVE_WITHIN]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Arithmetical combining theorems.                                          *)
(* ------------------------------------------------------------------------- *)

let HAS_DERIVATIVE_COMPLEX_CMUL = Miz3_inline.prove
 (`!net c. ((\x. c * x) has_derivative (\x. c * x)) net`,
  ("@binding:Multivariate/canal.ml:1188:4:HAS_DERIVATIVE_COMPLEX_CMUL:0", {miz|forall net c. ((\x. c * x) has_derivative (\x. c * x)) net
proof
  let net be (real^2)net;
  let c be real^2;
  linear (\x. c * x) [sufficient] by REWRITE_TAC [LINEAR_COMPLEX_MUL];
qed by MATCH_MP_TAC HAS_DERIVATIVE_LINEAR, sufficient;
|miz}));;

let HAS_COMPLEX_DERIVATIVE_LINEAR = Miz3_inline.prove
 (`!net c. ((\x. c * x) has_complex_derivative c) net`,
  ("@binding:Multivariate/canal.ml:1193:4:HAS_COMPLEX_DERIVATIVE_LINEAR:0", {miz|forall net c. ((\x. c * x) has_complex_derivative c) net
proof
  let net be (real^2)net;
  let c be real^2;
  linear (\x. c * x) [sufficient2] by (REWRITE_TAC [linear; COMPLEX_CMUL] THEN CONV_TAC COMPLEX_RING);
  ((\x. c * x) has_derivative (\x. c * x)) net [sufficient] by MATCH_MP_TAC HAS_DERIVATIVE_LINEAR, sufficient2;
qed by REWRITE_TAC [has_complex_derivative], sufficient;
|miz}));;

let HAS_COMPLEX_DERIVATIVE_LMUL_WITHIN = Miz3_inline.prove
 (`!f f' c x s.
        (f has_complex_derivative f') (at x within s)
        ==> ((\x. c * f(x)) has_complex_derivative (c * f')) (at x within s)`,
  ("@binding:Multivariate/canal.ml:1199:4:HAS_COMPLEX_DERIVATIVE_LMUL_WITHIN:0", {miz|forall f f' c x s.
    (f has_complex_derivative f') (at x within s)
    ==> ((\x. c * f x) has_complex_derivative c * f') (at x within s)
proof
  let f be real^2->real^2;
  let f' c x be real^2;
  let s be real^2->bool;
  (f has_complex_derivative f') (at x within s) /\
  ((\x. c * x) has_complex_derivative c) (at (f x) within IMAGE f s)
  ==> ((\x. c * f x) has_complex_derivative c * f') (at x within s) [sufficient2] by (DISCH_THEN ((o) MP_TAC (MATCH_MP COMPLEX_DIFF_CHAIN_WITHIN)) THEN REWRITE_TAC [o_DEF]);
  ((\x. c * x) has_complex_derivative c) (at (f x) within IMAGE f s)
  ==> (f has_complex_derivative f') (at x within s)
  ==> ((\x. c * f x) has_complex_derivative c * f') (at x within s) [sufficient] by ONCE_REWRITE_TAC [TAUT `a ==> b ==> c <=> b /\ a ==> c`], sufficient2;
qed by MP_TAC
  (ISPECL
     [`at ((f:complex->complex) x) within (IMAGE f s)`;
     `c:complex`] HAS_COMPLEX_DERIVATIVE_LINEAR), sufficient;
|miz}));;

let HAS_COMPLEX_DERIVATIVE_LMUL_AT = Miz3_inline.prove
 (`!f f' c x.
        (f has_complex_derivative f') (at x)
        ==> ((\x. c * f(x)) has_complex_derivative (c * f')) (at x)`,
  ("@binding:Multivariate/canal.ml:1210:4:HAS_COMPLEX_DERIVATIVE_LMUL_AT:0", {miz|forall f f' c x.
    (f has_complex_derivative f') (at x)
    ==> ((\x. c * f x) has_complex_derivative c * f') (at x) by (ONCE_REWRITE_TAC [GSYM WITHIN_UNIV] THEN REWRITE_TAC [HAS_COMPLEX_DERIVATIVE_LMUL_WITHIN]);
|miz}));;

let HAS_COMPLEX_DERIVATIVE_RMUL_WITHIN = Miz3_inline.prove
 (`!f f' c x s.
        (f has_complex_derivative f') (at x within s)
        ==> ((\x. f(x) * c) has_complex_derivative (f' * c)) (at x within s)`,
  ("@binding:Multivariate/canal.ml:1217:4:HAS_COMPLEX_DERIVATIVE_RMUL_WITHIN:0", {miz|forall f f' c x s.
    (f has_complex_derivative f') (at x within s)
    ==> ((\x. f x * c) has_complex_derivative f' * c) (at x within s) by (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN REWRITE_TAC [HAS_COMPLEX_DERIVATIVE_LMUL_WITHIN]);
|miz}));;

let HAS_COMPLEX_DERIVATIVE_RMUL_AT = Miz3_inline.prove
 (`!f f' c x.
        (f has_complex_derivative f') (at x)
        ==> ((\x. f(x) * c) has_complex_derivative (f' * c)) (at x)`,
  ("@binding:Multivariate/canal.ml:1224:4:HAS_COMPLEX_DERIVATIVE_RMUL_AT:0", {miz|forall f f' c x.
    (f has_complex_derivative f') (at x)
    ==> ((\x. f x * c) has_complex_derivative f' * c) (at x) by (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN REWRITE_TAC [HAS_COMPLEX_DERIVATIVE_LMUL_AT]);
|miz}));;

let HAS_COMPLEX_DERIVATIVE_CDIV_WITHIN = Miz3_inline.prove
 (`!f f' c x s.
        (f has_complex_derivative f') (at x within s)
        ==> ((\x. f(x) / c) has_complex_derivative (f' / c)) (at x within s)`,
  ("@binding:Multivariate/canal.ml:1231:4:HAS_COMPLEX_DERIVATIVE_CDIV_WITHIN:0", {miz|forall f f' c x s.
    (f has_complex_derivative f') (at x within s)
    ==> ((\x. f x / c) has_complex_derivative f' / c) (at x within s) by SIMP_TAC [complex_div; HAS_COMPLEX_DERIVATIVE_RMUL_WITHIN];
|miz}));;

let HAS_COMPLEX_DERIVATIVE_CDIV_AT = Miz3_inline.prove
 (`!f f' c x.
        (f has_complex_derivative f') (at x)
        ==> ((\x. f(x) / c) has_complex_derivative (f' / c)) (at x)`,
  ("@binding:Multivariate/canal.ml:1237:4:HAS_COMPLEX_DERIVATIVE_CDIV_AT:0", {miz|forall f f' c x.
    (f has_complex_derivative f') (at x)
    ==> ((\x. f x / c) has_complex_derivative f' / c) (at x) by SIMP_TAC [complex_div; HAS_COMPLEX_DERIVATIVE_RMUL_AT];
|miz}));;

let HAS_COMPLEX_DERIVATIVE_ID = Miz3_inline.prove
 (`!net. ((\x. x) has_complex_derivative Cx(&1)) net`,
  ("@binding:Multivariate/canal.ml:1243:4:HAS_COMPLEX_DERIVATIVE_ID:0", {miz|forall net. ((\x. x) has_complex_derivative Cx (&1)) net by REWRITE_TAC [has_complex_derivative; HAS_DERIVATIVE_ID; COMPLEX_MUL_LID];
|miz}));;

let HAS_COMPLEX_DERIVATIVE_CONST = Miz3_inline.prove
 (`!c net. ((\x. c) has_complex_derivative Cx(&0)) net`,
  ("@binding:Multivariate/canal.ml:1247:4:HAS_COMPLEX_DERIVATIVE_CONST:0", {miz|forall c net. ((\x. c) has_complex_derivative Cx (&0)) net by REWRITE_TAC [has_complex_derivative; COMPLEX_MUL_LZERO; GSYM COMPLEX_VEC_0; HAS_DERIVATIVE_CONST];
|miz}));;

let HAS_COMPLEX_DERIVATIVE_NEG = Miz3_inline.prove
 (`!f f' net. (f has_complex_derivative f') net
            ==> ((\x. --(f(x))) has_complex_derivative (--f')) net`,
  ("@binding:Multivariate/canal.ml:1252:4:HAS_COMPLEX_DERIVATIVE_NEG:0", {miz|forall f f' net.
    (f has_complex_derivative f') net
    ==> ((\x. --f x) has_complex_derivative --f') net by SIMP_TAC [has_complex_derivative; COMPLEX_MUL_LNEG; HAS_DERIVATIVE_NEG];
|miz}));;

let HAS_COMPLEX_DERIVATIVE_ADD = Miz3_inline.prove
 (`!f f' g g' net.
        (f has_complex_derivative f') net /\ (g has_complex_derivative g') net
        ==> ((\x. f(x) + g(x)) has_complex_derivative (f' + g')) net`,
  ("@binding:Multivariate/canal.ml:1257:4:HAS_COMPLEX_DERIVATIVE_ADD:0", {miz|forall f f' g g' net.
    (f has_complex_derivative f') net /\
    (g has_complex_derivative g') net
    ==> ((\x. f x + g x) has_complex_derivative f' + g') net by SIMP_TAC [has_complex_derivative; COMPLEX_ADD_RDISTRIB; HAS_DERIVATIVE_ADD];
|miz}));;

let HAS_COMPLEX_DERIVATIVE_SUB = Miz3_inline.prove
 (`!f f' g g' net.
        (f has_complex_derivative f') net /\ (g has_complex_derivative g') net
        ==> ((\x. f(x) - g(x)) has_complex_derivative (f' - g')) net`,
  ("@binding:Multivariate/canal.ml:1263:4:HAS_COMPLEX_DERIVATIVE_SUB:0", {miz|forall f f' g g' net.
    (f has_complex_derivative f') net /\
    (g has_complex_derivative g') net
    ==> ((\x. f x - g x) has_complex_derivative f' - g') net by SIMP_TAC [has_complex_derivative; COMPLEX_SUB_RDISTRIB; HAS_DERIVATIVE_SUB];
|miz}));;

let HAS_COMPLEX_DERIVATIVE_MUL_WITHIN = Miz3_inline.prove
 (`!f f' g g' x s.
        (f has_complex_derivative f') (at x within s) /\
        (g has_complex_derivative g') (at x within s)
        ==> ((\x. f(x) * g(x)) has_complex_derivative
             (f(x) * g' + f' * g(x))) (at x within s)`,
  ("@binding:Multivariate/canal.ml:1269:4:HAS_COMPLEX_DERIVATIVE_MUL_WITHIN:0", {miz|forall f f' g g' x s.
    (f has_complex_derivative f') (at x within s) /\
    (g has_complex_derivative g') (at x within s)
    ==> ((\x. f x * g x) has_complex_derivative f x * g' + f' * g x)
        (at x within s)
proof
  let f be real^2->real^2;
  let f' be real^2;
  let g be real^2->real^2;
  let g' x be real^2;
  let s be real^2->bool;
  (\d. f x * (\x. g' * x) d + (\x. f' * x) d * g x) =
  (\x'. (f x * g' + f' * g x) * x') [sufficient7] by (REWRITE_TAC [FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING);
  ((\x. f x * g x) has_derivative
   (\d. f x * (\x. g' * x) d + (\x. f' * x) d * g x)) =
  ((\x. f x * g x) has_derivative (\x'. (f x * g' + f' * g x) * x')) [sufficient6] by AP_TERM_TAC, sufficient7;
  ((\x. f x * g x) has_derivative
   (\d. f x * (\x. g' * x) d + (\x. f' * x) d * g x))
  (at x within s) <=>
  ((\x. f x * g x) has_derivative (\x'. (f x * g' + f' * g x) * x'))
  (at x within s) [sufficient5] by AP_THM_TAC, sufficient6;
  ((\x. f x * g x) has_derivative
   (\d. f x * (\x. g' * x) d + (\x. f' * x) d * g x))
  (at x within s)
  ==> ((\x. f x * g x) has_derivative (\x'. (f x * g' + f' * g x) * x'))
      (at x within s) [sufficient4] by MATCH_MP_TAC EQ_IMP, sufficient5;
  (f has_derivative (\x. f' * x)) (at x within s) /\
  (g has_derivative (\x. g' * x)) (at x within s) /\
  bilinear (*)
  ==> ((\x. f x * g x) has_derivative (\x'. (f x * g' + f' * g x) * x'))
      (at x within s) [sufficient3] by DISCH_THEN ((o) MP_TAC (MATCH_MP HAS_DERIVATIVE_BILINEAR_WITHIN)), sufficient4;
  ((f has_derivative (\x. f' * x)) (at x within s) /\
   (g has_derivative (\x. g' * x)) (at x within s)) /\
  bilinear (*)
  ==> ((\x. f x * g x) has_derivative (\x'. (f x * g' + f' * g x) * x'))
      (at x within s) [sufficient2] by REWRITE_TAC [GSYM CONJ_ASSOC], sufficient3;
  (f has_derivative (\x. f' * x)) (at x within s) /\
  (g has_derivative (\x. g' * x)) (at x within s)
  ==> ((\x. f x * g x) has_derivative (\x'. (f x * g' + f' * g x) * x'))
      (at x within s) [sufficient] by DISCH_THEN ((o) MP_TAC (C CONJ BILINEAR_COMPLEX_MUL)), sufficient2;
qed by SIMP_TAC [has_complex_derivative], sufficient;
|miz}));;

let HAS_COMPLEX_DERIVATIVE_MUL_AT = Miz3_inline.prove
 (`!f f' g g' x.
        (f has_complex_derivative f') (at x) /\
        (g has_complex_derivative g') (at x)
        ==> ((\x. f(x) * g(x)) has_complex_derivative
             (f(x) * g' + f' * g(x))) (at x)`,
  ("@binding:Multivariate/canal.ml:1283:4:HAS_COMPLEX_DERIVATIVE_MUL_AT:0", {miz|forall f f' g g' x.
    (f has_complex_derivative f') (at x) /\
    (g has_complex_derivative g') (at x)
    ==> ((\x. f x * g x) has_complex_derivative f x * g' + f' * g x)
        (at x) by (ONCE_REWRITE_TAC [GSYM WITHIN_UNIV] THEN REWRITE_TAC [HAS_COMPLEX_DERIVATIVE_MUL_WITHIN]);
|miz}));;

let HAS_COMPLEX_DERIVATIVE_POW_WITHIN = Miz3_inline.prove
 (`!f f' x s n. (f has_complex_derivative f') (at x within s)
                ==> ((\x. f(x) pow n) has_complex_derivative
                     (Cx(&n) * f(x) pow (n - 1) * f')) (at x within s)`,
  ("@binding:Multivariate/canal.ml:1292:4:HAS_COMPLEX_DERIVATIVE_POW_WITHIN:0", {miz|!f f' x s n.
    (f has_complex_derivative f') (at x within s)
    ==> ((\x. complex_pow (f x) n) has_complex_derivative
         complex_mul (Cx (real_of_num n))
         (complex_mul (complex_pow (f x) (n - 1)) f'))
        (at x within s) [1]
proof
  !f f' x s.
      (f has_complex_derivative f') (at x within s)
      ==> (!n.
               ((\x. complex_pow (f x) n) has_complex_derivative
                complex_mul (Cx (real_of_num n))
                (complex_mul (complex_pow (f x) (n - 1)) f'))
               (at x within s)) [2]
  proof
    let f be real^2->real^2;
    let f' x be real^2;
    let s be real^2->bool;
    (f has_complex_derivative f') (at x within s)
    ==> (!n.
    ((\x. complex_pow (f x) n) has_complex_derivative
    complex_mul (Cx (real_of_num n))
    (complex_mul (complex_pow (f x) (n - 1)) f'))
    (at x within s)) [3]
    proof
      assume (f has_complex_derivative f') (at x within s) [4];
      ((\x. Cx (real_of_num 1)) has_complex_derivative
       complex_mul (Cx (real_of_num 0))
       (complex_mul (complex_pow (f x) (0 - 1)) f'))
      (at x within s) [5]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [HAS_COMPLEX_DERIVATIVE_CONST; COMPLEX_MUL_LZERO]),4;
      ((\x. complex_pow (f x) 0) has_complex_derivative
       complex_mul (Cx (real_of_num 0))
       (complex_mul (complex_pow (f x) (0 - 1)) f'))
      (at x within s) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [complex_pow]),4,5;
      !n.
          ((\x. complex_pow (f x) n) has_complex_derivative
           complex_mul (Cx (real_of_num n))
           (complex_mul (complex_pow (f x) (n - 1)) f'))
          (at x within s)
          ==> ((\x. complex_pow (f x) (SUC n)) has_complex_derivative
               complex_mul (Cx (real_of_num (SUC n)))
               (complex_mul (complex_pow (f x) (SUC n - 1)) f'))
              (at x within s) [7]
      proof
        let n be num;
        assume ((\x. complex_pow (f x) n) has_complex_derivative
                complex_mul (Cx (real_of_num n))
                (complex_mul (complex_pow (f x) (n - 1)) f'))
               (at x within s) [8];
        (\x. complex_mul (complex_pow (f x) n) (f x)) =
        (\x. complex_mul (f x) (complex_pow (f x) n)) [9]
          from REWRITE_TAC [COMPLEX_MUL_AC; GSYM REAL_OF_NUM_SUC];
        vector_add (complex_mul f' (Cx (real_of_num 1)))
        (complex_mul (f x)
        (complex_mul f'
        (complex_mul (Cx (real_of_num 0)) (Cx (real_of_num 1))))) =
        complex_mul f'
        (complex_mul
         (vector_add (Cx (real_of_num 0)) (Cx (real_of_num 1)))
        (Cx (real_of_num 1))) [10] from CONV_TAC COMPLEX_FIELD;
        vector_add (complex_mul f' (complex_pow (f x) 0))
        (complex_mul (f x)
        (complex_mul f'
        (complex_mul (Cx (real_of_num 0)) (complex_pow (f x) 0)))) =
        complex_mul f'
        (complex_mul
         (vector_add (Cx (real_of_num 0)) (Cx (real_of_num 1)))
        (complex_pow (f x) 0)) [11]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUC_SUB1; complex_pow]),10;
        vector_add (complex_mul f' (complex_pow (f x) 0))
        (complex_mul (f x)
        (complex_mul f'
        (complex_mul (Cx (real_of_num 0)) (complex_pow (f x) (0 - 1))))) =
        complex_mul f'
        (complex_mul
         (vector_add (Cx (real_of_num 0)) (Cx (real_of_num 1)))
        (complex_pow (f x) 0)) [12]
          by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC NUM_REDUCE_CONV),11;
        !n.
            vector_add (complex_mul f' (complex_pow (f x) n))
            (complex_mul (f x)
            (complex_mul f'
            (complex_mul (Cx (real_of_num n))
            (complex_pow (f x) (n - 1))))) =
            complex_mul f'
            (complex_mul
             (vector_add (Cx (real_of_num n)) (Cx (real_of_num 1)))
            (complex_pow (f x) n))
            ==> vector_add (complex_mul f' (complex_pow (f x) (SUC n)))
                (complex_mul (f x)
                (complex_mul f'
                (complex_mul (Cx (real_of_num (SUC n)))
                (complex_pow (f x) (SUC n - 1))))) =
                complex_mul f'
                (complex_mul
                 (vector_add (Cx (real_of_num (SUC n)))
                 (Cx (real_of_num 1)))
                (complex_pow (f x) (SUC n))) [13]
        proof
          let n be num;
          assume vector_add (complex_mul f' (complex_pow (f x) n))
                 (complex_mul (f x)
                 (complex_mul f'
                 (complex_mul (Cx (real_of_num n))
                 (complex_pow (f x) (n - 1))))) =
                 complex_mul f'
                 (complex_mul
                  (vector_add (Cx (real_of_num n))
                  (Cx (real_of_num 1)))
                 (complex_pow (f x) n)) [14];
          vector_add
          (complex_mul f' (complex_mul (f x) (complex_pow (f x) n)))
          (complex_mul (f x)
          (complex_mul f'
          (complex_mul (Cx (real_of_num (SUC n)))
          (complex_pow (f x) n)))) =
          complex_mul f'
          (complex_mul
           (vector_add (Cx (real_of_num (SUC n))) (Cx (real_of_num 1)))
          (complex_mul (f x) (complex_pow (f x) n))) [15]
            by MIZ3_HOL_CONTEXT [""] (CONV_TAC COMPLEX_FIELD),14;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SUC_SUB1; complex_pow]),14,15;
        !n.
            vector_add (complex_mul f' (complex_pow (f x) n))
            (complex_mul (f x)
            (complex_mul f'
            (complex_mul (Cx (real_of_num n))
            (complex_pow (f x) (n - 1))))) =
            complex_mul f'
            (complex_mul
             (vector_add (Cx (real_of_num n)) (Cx (real_of_num 1)))
            (complex_pow (f x) n)) [16]
          by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),12,13;
        !n.
            vector_add (complex_mul f' (complex_pow (f x) n))
            (complex_mul (f x)
            (complex_mul f'
            (complex_mul (Cx (real_of_num n))
            (complex_pow (f x) (n - 1))))) =
            complex_mul f'
            (complex_mul
             (Cx (real_add (real_of_num n) (real_of_num 1)))
            (complex_pow (f x) n)) [17]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CX_ADD]),16;
        vector_add (complex_mul f' (complex_pow (f x) n))
        (complex_mul (f x)
        (complex_mul f'
        (complex_mul (Cx (real_of_num n)) (complex_pow (f x) (n - 1))))) =
        complex_mul f'
        (complex_mul (Cx (real_add (real_of_num n) (real_of_num 1)))
        (complex_pow (f x) n)) [18]
          by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),17;
        vector_add (complex_mul (complex_pow (f x) n) f')
        (complex_mul
         (complex_mul (Cx (real_of_num n))
         (complex_mul (complex_pow (f x) (n - 1)) f'))
        (f x)) =
        complex_mul (Cx (real_of_num (SUC n)))
        (complex_mul (complex_pow (f x) n) f') [19]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COMPLEX_MUL_AC; GSYM REAL_OF_NUM_SUC]),18;
        ((\x. complex_mul (complex_pow (f x) n) (f x)) has_complex_derivative
         vector_add (complex_mul (complex_pow (f x) n) f')
         (complex_mul
          (complex_mul (Cx (real_of_num n))
          (complex_mul (complex_pow (f x) (n - 1)) f'))
         (f x))) =
        ((\x. complex_mul (f x) (complex_pow (f x) n)) has_complex_derivative
         complex_mul (Cx (real_of_num (SUC n)))
         (complex_mul (complex_pow (f x) n) f')) [20]
          by MIZ3_HOL_BRANCHES [] 2 (BINOP_TAC),9,19;
        ((\x. complex_mul (complex_pow (f x) n) (f x)) has_complex_derivative
         vector_add (complex_mul (complex_pow (f x) n) f')
         (complex_mul
          (complex_mul (Cx (real_of_num n))
          (complex_mul (complex_pow (f x) (n - 1)) f'))
         (f x)))
        (at x within s) =
        ((\x. complex_mul (f x) (complex_pow (f x) n)) has_complex_derivative
         complex_mul (Cx (real_of_num (SUC n)))
         (complex_mul (complex_pow (f x) n) f'))
        (at x within s) [21] by MIZ3_HOL_BRANCHES [] 1 (AP_THM_TAC),20;
        ((\x. complex_mul (complex_pow (f x) n) (f x)) has_complex_derivative
         vector_add (complex_mul (complex_pow (f x) n) f')
         (complex_mul
          (complex_mul (Cx (real_of_num n))
          (complex_mul (complex_pow (f x) (n - 1)) f'))
         (f x)))
        (at x within s)
        ==> ((\x. complex_mul (f x) (complex_pow (f x) n)) has_complex_derivative
             complex_mul (Cx (real_of_num (SUC n)))
             (complex_mul (complex_pow (f x) n) f'))
            (at x within s) [22]
          by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC EQ_IMP),21;
        ((\x. complex_mul ((\x. complex_pow (f x) n) x) (f x)) has_complex_derivative
         vector_add (complex_mul ((\x. complex_pow (f x) n) x) f')
         (complex_mul
          (complex_mul (Cx (real_of_num n))
          (complex_mul (complex_pow (f x) (n - 1)) f'))
         (f x)))
        (at x within s)
        ==> ((\x. complex_mul (f x) (complex_pow (f x) n)) has_complex_derivative
             complex_mul (Cx (real_of_num (SUC n)))
             (complex_mul (complex_pow (f x) (SUC n - 1)) f'))
            (at x within s) [23]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUC_SUB1])),22;
        ((\x. complex_pow (f x) n) has_complex_derivative
         complex_mul (Cx (real_of_num n))
         (complex_mul (complex_pow (f x) (n - 1)) f'))
        (at x within s) /\
        (f has_complex_derivative f') (at x within s)
        ==> ((\x. complex_mul (f x) (complex_pow (f x) n)) has_complex_derivative
             complex_mul (Cx (real_of_num (SUC n)))
             (complex_mul (complex_pow (f x) (SUC n - 1)) f'))
            (at x within s) [24]
          by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP HAS_COMPLEX_DERIVATIVE_MUL_WITHIN))),23;
        ((\x. complex_mul (f x) (complex_pow (f x) n)) has_complex_derivative
         complex_mul (Cx (real_of_num (SUC n)))
         (complex_mul (complex_pow (f x) (SUC n - 1)) f'))
        (at x within s) [25]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),4,8,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [complex_pow]),4,8,25;
    qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,6,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let HAS_COMPLEX_DERIVATIVE_POW_AT = Miz3_inline.prove
 (`!f f' x n. (f has_complex_derivative f') (at x)
              ==> ((\x. f(x) pow n) has_complex_derivative
                   (Cx(&n) * f(x) pow (n - 1) * f')) (at x)`,
  ("@binding:Multivariate/canal.ml:1307:4:HAS_COMPLEX_DERIVATIVE_POW_AT:0", {miz|forall f f' x n.
    (f has_complex_derivative f') (at x)
    ==> ((\x. f x pow n) has_complex_derivative
         Cx (&n) * f x pow (n - 1) * f')
        (at x) by (ONCE_REWRITE_TAC [GSYM WITHIN_UNIV] THEN REWRITE_TAC [HAS_COMPLEX_DERIVATIVE_POW_WITHIN]);
|miz}));;

let HAS_COMPLEX_DERIVATIVE_INV_BASIC = Miz3_inline.prove
 (`!x. ~(x = Cx(&0))
         ==> ((inv) has_complex_derivative (--inv(x pow 2))) (at x)`,
  ("@binding:Multivariate/canal.ml:1314:4:HAS_COMPLEX_DERIVATIVE_INV_BASIC:0", {miz|!x. (~(x = Cx (&0)) ==> (inv has_complex_derivative --inv (x pow 2)) (at x))
proof
  let x be real^2;
  assume ~(x = Cx (&0)) [hyp];
  (forall x'.
       ~(x' = x) /\ ~(x' = Cx (&0))
       ==> (Cx (inv (norm (x' - x))) * inv (x pow 2 * x')) *
           (x' - x) pow 2 =
           Cx (inv (norm (x' - x))) *
           (inv x' - (inv x + --inv (x pow 2) * (x' - x)))) /\
  ((\y. (Cx (inv (norm (y - x))) * inv (x pow 2 * y)) * (y - x) pow 2) -->
   Cx (&0))
  (at x) [sufficient5]
  proof
    thus forall x'.
        ~(x' = x) /\ ~(x' = Cx (&0))
        ==> (Cx (inv (norm (x' - x))) * inv (x pow 2 * x')) *
            (x' - x) pow 2 =
            Cx (inv (norm (x' - x))) *
            (inv x' - (inv x + --inv (x pow 2) * (x' - x)))
    proof
      ~(x = Cx (&0))
      ==> (forall x'.
               ~(x' = x) /\ ~(x' = Cx (&0))
               ==> (Cx (inv (norm (x' - x))) * inv (x pow 2 * x')) *
                   (x' - x) pow 2 =
                   Cx (inv (norm (x' - x))) *
                   (inv x' - (inv x + --inv (x pow 2) * (x' - x)))) [sufficient18] by CONV_TAC COMPLEX_FIELD;
    qed by MATCH_MP_TAC, sufficient18, hyp;
    thus ((\y. (Cx (inv (norm (y - x))) * inv (x pow 2 * y)) * (y - x) pow 2) -->
     Cx (&0))
    (at x)
    proof
      ((\y. inv (x pow 2 * y) * (y - x)) --> Cx (&0)) (at x) [first]
      proof
        ~(x pow 2 * x = Cx (&0)) [first2]
        proof
          ~(x = Cx (&0)) ==> ~(x pow 2 * x = Cx (&0)) [sufficient6] by CONV_TAC COMPLEX_FIELD;
        qed by MATCH_MP_TAC, sufficient6, hyp;
        inv (x pow 2 * x) * (x - x) = Cx (&0) [second]
        proof
          ~(x = Cx (&0)) ==> inv (x pow 2 * x) * (x - x) = Cx (&0) [sufficient7] by CONV_TAC COMPLEX_FIELD;
        qed by MATCH_MP_TAC, sufficient7, hyp;
      qed by LIM_TAC, hyp, first2, second;
      ((\y. inv (x pow 2 * y) * (y - x)) --> Cx (&0)) (at x)
      ==> ((\y.
                (Cx (inv (norm (y - x))) * inv (x pow 2 * y)) * (y - x) pow 2) -->
           Cx (&0))
          (at x) [second2]
      proof
        now [sufficient13]
          let d e be real;
          thus (forall x'.
               &0 < norm (x' - x) /\ norm (x' - x) < d
               ==> inv (norm x pow 2 * norm x') * norm (x' - x) < e) <=>
          (forall x'.
               &0 < norm (x' - x) /\ norm (x' - x) < d
               ==> (inv (norm (x' - x)) * inv (norm x pow 2 * norm x')) *
                   norm (x' - x) pow 2 <
                   e)
          proof
            now [sufficient15]
              let x' be real^2;
              thus &0 < norm (x' - x) /\ norm (x' - x) < d
              ==> inv (norm x pow 2 * norm x') * norm (x' - x) < e <=>
              &0 < norm (x' - x) /\ norm (x' - x) < d
              ==> (inv (norm (x' - x)) * inv (norm x pow 2 * norm x')) *
                  norm (x' - x) pow 2 <
                  e
              proof
                now [sufficient17]
                  let m n be real;
                  assume norm (x' - x) = n [hyp2];
                  assume inv (norm x pow 2 * norm x') = m [hyp3];
                  thus &0 < n /\ n < d ==> m * n = (inv n * m) * n pow 2 by CONV_TAC REAL_FIELD, hyp, hyp2, hyp3;
                end;
                &0 < norm (x' - x) /\ norm (x' - x) < d
                ==> inv (norm x pow 2 * norm x') * norm (x' - x) =
                    (inv (norm (x' - x)) * inv (norm x pow 2 * norm x')) *
                    norm (x' - x) pow 2 [sufficient16] by MAP_EVERY ABBREV_TAC
                  [`n = norm(x' - x:complex)`;
                  `m = inv (norm(x:complex) pow 2 * norm(x':complex))`], hyp, sufficient17;
              qed by MATCH_MP_TAC
                (MESON []
                   `(p ==> x = y) ==> ((p ==> x < e) <=> (p ==> y < e))`), sufficient16;
            end;
            (\x'.
                 &0 < norm (x' - x) /\ norm (x' - x) < d
                 ==> inv (norm x pow 2 * norm x') * norm (x' - x) < e) =
            (\x'.
                 &0 < norm (x' - x) /\ norm (x' - x) < d
                 ==> (inv (norm (x' - x)) * inv (norm x pow 2 * norm x')) *
                     norm (x' - x) pow 2 <
                     e) [sufficient14] by ABS_TAC, hyp, sufficient15;
          qed by AP_TERM_TAC, sufficient14;
        end;
        (forall e.
             &0 < e
             ==> (exists d.
                      &0 < d /\
                      (forall x'.
                           &0 < norm (x' - x) /\ norm (x' - x) < d
                           ==> inv (norm x pow 2 * norm x') * norm (x' - x) < e))) <=>
        (forall e.
             &0 < e
             ==> (exists d.
                      &0 < d /\
                      (forall x'.
                           &0 < norm (x' - x) /\ norm (x' - x) < d
                           ==> (inv (norm (x' - x)) *
                                inv (norm x pow 2 * norm x')) *
                               norm (x' - x) pow 2 <
                               e))) [sufficient12] by REPLICATE_TAC 2 (then_ (then_ AP_TERM_TAC ABS_TAC) AP_TERM_TAC), hyp, sufficient13;
        (forall e.
             &0 < e
             ==> (exists d.
                      &0 < d /\
                      (forall x'.
                           &0 < norm (x' - x) /\ norm (x' - x) < d
                           ==> inv (norm x pow 2 * norm x') * norm (x' - x) < e))) <=>
        (forall e.
             &0 < e
             ==> (exists d.
                      &0 < d /\
                      (forall x'.
                           &0 < norm (x' - x) /\ norm (x' - x) < d
                           ==> (norm (Cx (inv (norm (x' - x)))) *
                                inv (norm x pow 2 * norm x')) *
                               norm (x' - x) pow 2 <
                               e))) [sufficient11] by REWRITE_TAC [COMPLEX_NORM_CX; REAL_ABS_INV; REAL_ABS_NORM], sufficient12;
        (forall e.
             &0 < e
             ==> (exists d.
                      &0 < d /\
                      (forall x'.
                           &0 < norm (x' - x) /\ norm (x' - x) < d
                           ==> norm (inv (x pow 2 * x') * (x' - x)) < e))) <=>
        (forall e.
             &0 < e
             ==> (exists d.
                      &0 < d /\
                      (forall x'.
                           &0 < norm (x' - x) /\ norm (x' - x) < d
                           ==> norm
                               ((Cx (inv (norm (x' - x))) * inv (x pow 2 * x')) *
                                (x' - x) pow 2) <
                               e))) [sufficient10] by REWRITE_TAC [COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_POW], sufficient11;
        (forall e.
             &0 < e
             ==> (exists d.
                      &0 < d /\
                      (forall x'.
                           &0 < dist (x',x) /\ dist (x',x) < d
                           ==> dist (inv (x pow 2 * x') * (x' - x),Cx (&0)) < e))) <=>
        (forall e.
             &0 < e
             ==> (exists d.
                      &0 < d /\
                      (forall x'.
                           &0 < dist (x',x) /\ dist (x',x) < d
                           ==> dist
                               ((Cx (inv (norm (x' - x))) * inv (x pow 2 * x')) *
                                (x' - x) pow 2,
                                Cx (&0)) <
                               e))) [sufficient9] by REWRITE_TAC [dist; COMPLEX_SUB_RZERO], sufficient10;
        ((\y. inv (x pow 2 * y) * (y - x)) --> Cx (&0)) (at x) <=>
        ((\y. (Cx (inv (norm (y - x))) * inv (x pow 2 * y)) * (y - x) pow 2) -->
         Cx (&0))
        (at x) [sufficient8] by REWRITE_TAC [LIM_AT], sufficient9;
      qed by MATCH_MP_TAC EQ_IMP, sufficient8;
    qed by SUBGOAL_THEN
      `((\y. inv(x pow 2 * y) * (y - x)) --> Cx(&0)) (at x)` MP_TAC, hyp, first, second2;
  end;
  ~(x = Cx (&0)) /\
  (forall x'.
       ~(x' = x) /\ ~(x' = Cx (&0))
       ==> (\y. inv (norm (y - x)) % inv (x pow 2 * y) * (y - x) pow 2)
           x' =
           (\y.
                inv (norm (y - x)) %
                (inv y - (inv x + --inv (x pow 2) * (y - x))))
           x') /\
  ((\y. inv (norm (y - x)) % inv (x pow 2 * y) * (y - x) pow 2) -->
   Cx (&0))
  (at x) [sufficient4] by ASM_REWRITE_TAC [COMPLEX_CMUL], hyp, sufficient5;
  exists f b.
      ~(x = b) /\
      (forall x'.
           ~(x' = x) /\ ~(x' = b)
           ==> f x' =
               (\y.
                    inv (norm (y - x)) %
                    (inv y - (inv x + --inv (x pow 2) * (y - x))))
               x') /\
      (f --> Cx (&0)) (at x) [sufficient3] by MAP_EVERY EXISTS_TAC
    [`\y. inv(norm(y - x)) % inv(x pow 2 * y) * (y - x) pow 2`;
    `Cx(&0)`], hyp, sufficient4;
  ((\y.
        inv (norm (y - x)) %
        (inv y - (inv x + --inv (x pow 2) * (y - x)))) -->
   Cx (&0))
  (at x) [sufficient2] by MATCH_MP_TAC LIM_TRANSFORM_AWAY_AT, sufficient3;
  linear (\x'. --inv (x pow 2) * x') /\
  ((\y.
        inv (norm (y - x)) %
        (inv y - (inv x + --inv (x pow 2) * (y - x)))) -->
   vec 0)
  (at x) [sufficient] by REWRITE_TAC [LINEAR_COMPLEX_MUL; COMPLEX_VEC_0], sufficient2;
qed by REWRITE_TAC [has_complex_derivative; has_derivative_at], sufficient;
|miz}));;

let HAS_COMPLEX_DERIVATIVE_INV_WITHIN = Miz3_inline.prove
 (`!f f' x s. (f has_complex_derivative f') (at x within s) /\
              ~(f x = Cx(&0))
              ==> ((\x. inv(f(x))) has_complex_derivative (--f' / f(x) pow 2))
                  (at x within s)`,
  ("@binding:Multivariate/canal.ml:1341:4:HAS_COMPLEX_DERIVATIVE_INV_WITHIN:0", {miz|forall f f' x s.
    (f has_complex_derivative f') (at x within s) /\ ~(f x = Cx (&0))
    ==> ((\x. inv (f x)) has_complex_derivative --f' / f x pow 2)
        (at x within s)
proof
  let f be real^2->real^2;
  let f' x be real^2;
  let s be real^2->bool;
  assume (f has_complex_derivative f') (at x within s) /\ ~(f x = Cx (&0)) [hyp];
  (inv has_complex_derivative --inv (f x pow 2)) (at (f x)) [sufficient5] by ASM_SIMP_TAC [HAS_COMPLEX_DERIVATIVE_INV_BASIC], hyp;
  (inv has_complex_derivative --inv (f x pow 2))
  (at (f x) within IMAGE f s) [sufficient4] by MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN, sufficient5;
  (f has_complex_derivative f') (at x within s) /\
  (inv has_complex_derivative --inv (f x pow 2))
  (at (f x) within IMAGE f s) [sufficient3] by ASM_REWRITE_TAC [], hyp, sufficient4;
  (inv o f has_complex_derivative --inv (f x pow 2) * f') (at x within s) [sufficient2] by MATCH_MP_TAC COMPLEX_DIFF_CHAIN_WITHIN, sufficient3;
  (inv o f has_complex_derivative --f' / f x pow 2) (at x within s) [sufficient] by ASM_SIMP_TAC
    [COMPLEX_FIELD
       `~(g = Cx(&0)) ==> --f / g pow 2 = --inv(g pow 2) * f`], hyp, sufficient2;
qed by ONCE_REWRITE_TAC [GSYM o_DEF], sufficient;
|miz}));;

let HAS_COMPLEX_DERIVATIVE_INV_AT = Miz3_inline.prove
 (`!f f' x. (f has_complex_derivative f') (at x) /\
            ~(f x = Cx(&0))
            ==> ((\x. inv(f(x))) has_complex_derivative (--f' / f(x) pow 2))
                (at x)`,
  ("@binding:Multivariate/canal.ml:1353:4:HAS_COMPLEX_DERIVATIVE_INV_AT:0", {miz|forall f f' x.
    (f has_complex_derivative f') (at x) /\ ~(f x = Cx (&0))
    ==> ((\x. inv (f x)) has_complex_derivative --f' / f x pow 2)
        (at x) by (ONCE_REWRITE_TAC [GSYM WITHIN_UNIV] THEN REWRITE_TAC [HAS_COMPLEX_DERIVATIVE_INV_WITHIN]);
|miz}));;

let HAS_COMPLEX_DERIVATIVE_DIV_WITHIN = Miz3_inline.prove
 (`!f f' g g' x s.
        (f has_complex_derivative f') (at x within s) /\
        (g has_complex_derivative g') (at x within s) /\
        ~(g(x) = Cx(&0))
        ==> ((\x. f(x) / g(x)) has_complex_derivative
             (f' * g(x) - f(x) * g') / g(x) pow 2) (at x within s)`,
  ("@binding:Multivariate/canal.ml:1361:4:HAS_COMPLEX_DERIVATIVE_DIV_WITHIN:0", {miz|forall f f' g g' x s.
    (f has_complex_derivative f') (at x within s) /\
    (g has_complex_derivative g') (at x within s) /\
    ~(g x = Cx (&0))
    ==> ((\x. f x / g x) has_complex_derivative
         (f' * g x - f x * g') / g x pow 2)
        (at x within s)
proof
  let f be real^2->real^2;
  let f' be real^2;
  let g be real^2->real^2;
  let g' x be real^2;
  let s be real^2->bool;
  now [sufficient]
    assume (f has_complex_derivative f') (at x within s) [hyp];
    thus (g has_complex_derivative g') (at x within s) /\ ~(g x = Cx (&0))
    ==> ((\x. f x / g x) has_complex_derivative
         (f' * g x - f x * g') / g x pow 2)
        (at x within s)
    proof
      now [sufficient2]
        assume ~(g x = Cx (&0)) [hyp2];
        thus (g has_complex_derivative g') (at x within s) /\ ~(g x = Cx (&0))
        ==> ((\x. f x / g x) has_complex_derivative
             (f' * g x - f x * g') / g x pow 2)
            (at x within s)
        proof
          ~(g x = Cx (&0))
          ==> f x * --g' / g x pow 2 + f' / g x =
              (f' * g x - f x * g') / g x pow 2 [sufficient11] by CONV_TAC COMPLEX_FIELD;
          f x * --g' / g x pow 2 + f' / g x = (f' * g x - f x * g') / g x pow 2 [sufficient10] by MATCH_MP_TAC, sufficient11, hyp2;
          ((\x. f x / g x) has_complex_derivative
           f x * --g' / g x pow 2 + f' / g x) =
          ((\x. f x / g x) has_complex_derivative
           (f' * g x - f x * g') / g x pow 2) [sufficient9] by AP_TERM_TAC, sufficient10;
          ((\x. f x / g x) has_complex_derivative
           f x * --g' / g x pow 2 + f' / g x)
          (at x within s) <=>
          ((\x. f x / g x) has_complex_derivative
           (f' * g x - f x * g') / g x pow 2)
          (at x within s) [sufficient8] by AP_THM_TAC, hyp2, sufficient9;
          ((\x. f x / g x) has_complex_derivative
           f x * --g' / g x pow 2 + f' / g x)
          (at x within s)
          ==> ((\x. f x / g x) has_complex_derivative
               (f' * g x - f x * g') / g x pow 2)
              (at x within s) [sufficient7] by MATCH_MP_TAC EQ_IMP, sufficient8;
          ((\x. f x * (\x. inv (g x)) x) has_complex_derivative
           f x * --g' / g x pow 2 + f' * (\x. inv (g x)) x)
          (at x within s)
          ==> ((\x. f x / g x) has_complex_derivative
               (f' * g x - f x * g') / g x pow 2)
              (at x within s) [sufficient6] by REWRITE_TAC [GSYM complex_div], sufficient7;
          (f has_complex_derivative f') (at x within s) /\
          ((\x. inv (g x)) has_complex_derivative --g' / g x pow 2)
          (at x within s)
          ==> ((\x. f x / g x) has_complex_derivative
               (f' * g x - f x * g') / g x pow 2)
              (at x within s) [sufficient5] by DISCH_THEN ((o) MP_TAC (MATCH_MP HAS_COMPLEX_DERIVATIVE_MUL_WITHIN)), hyp2, sufficient6;
          (f has_complex_derivative f') (at x within s)
          ==> ((\x. inv (g x)) has_complex_derivative --g' / g x pow 2)
              (at x within s)
          ==> ((\x. f x / g x) has_complex_derivative
               (f' * g x - f x * g') / g x pow 2)
              (at x within s) [sufficient4] by REWRITE_TAC [IMP_IMP], sufficient5;
          ((\x. inv (g x)) has_complex_derivative --g' / g x pow 2)
          (at x within s)
          ==> ((\x. f x / g x) has_complex_derivative
               (f' * g x - f x * g') / g x pow 2)
              (at x within s) [sufficient3] by MATCH_MP_TAC, sufficient4, hyp;
        qed by DISCH_THEN ((o) MP_TAC (MATCH_MP HAS_COMPLEX_DERIVATIVE_INV_WITHIN)), hyp, hyp2, sufficient3;
      end;
    qed by DISCH_THEN (fun th -> then_ (ASSUME_TAC (CONJUNCT2 th)) (MP_TAC th)), hyp, sufficient2;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient;
|miz}));;

let HAS_COMPLEX_DERIVATIVE_DIV_AT = Miz3_inline.prove
 (`!f f' g g' x.
        (f has_complex_derivative f') (at x) /\
        (g has_complex_derivative g') (at x) /\
        ~(g(x) = Cx(&0))
        ==> ((\x. f(x) / g(x)) has_complex_derivative
             (f' * g(x) - f(x) * g') / g(x) pow 2) (at x)`,
  ("@binding:Multivariate/canal.ml:1378:4:HAS_COMPLEX_DERIVATIVE_DIV_AT:0", {miz|forall f f' g g' x.
    (f has_complex_derivative f') (at x) /\
    (g has_complex_derivative g') (at x) /\
    ~(g x = Cx (&0))
    ==> ((\x. f x / g x) has_complex_derivative
         (f' * g x - f x * g') / g x pow 2)
        (at x) by (ONCE_REWRITE_TAC [GSYM WITHIN_UNIV] THEN REWRITE_TAC [HAS_COMPLEX_DERIVATIVE_DIV_WITHIN]);
|miz}));;

let HAS_COMPLEX_DERIVATIVE_VSUM = Miz3_inline.prove
 (`!f net s.
         FINITE s /\ (!a. a IN s ==> (f a has_complex_derivative f' a) net)
         ==> ((\x. vsum s (\a. f a x)) has_complex_derivative (vsum s f'))
             net`,
  ("@binding:Multivariate/canal.ml:1388:4:HAS_COMPLEX_DERIVATIVE_VSUM:0", {miz|parameter f' be ?1672779->real^2;
forall f net s.
    FINITE s /\
    (forall a. a IN s ==> (f a has_complex_derivative f' a) net)
    ==> ((\x. vsum s (\a. f a x)) has_complex_derivative vsum s f') net
proof
  forall f net s.
      FINITE s /\
      (forall a. a IN s ==> (f a has_derivative (\x. f' a * x)) net)
      ==> ((\x. vsum s (\a. f a x)) has_derivative
           (\x. vsum s (\x'. f' x' * x)))
          net [sufficient]
  proof
    let f be ?1672779->real^2->real^2;
    let net be (real^2)net;
    let s be ?1672779->bool;
  qed by (DISCH_THEN ((o) MP_TAC (MATCH_MP HAS_DERIVATIVE_VSUM)) THEN REWRITE_TAC []);
qed by SIMP_TAC [GSYM VSUM_COMPLEX_RMUL; has_complex_derivative], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Same thing just for complex differentiability.                            *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_DIFFERENTIABLE_LINEAR = Miz3_inline.prove
 (`(\z. c * z) complex_differentiable p`,
  ("@binding:Multivariate/canal.ml:1401:4:COMPLEX_DIFFERENTIABLE_LINEAR:0", {miz|parameter c be real^2;
parameter p be (real^2)net;
(\z. c * z) complex_differentiable p by (REWRITE_TAC [complex_differentiable] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_LINEAR]);
|miz}));;

let COMPLEX_DIFFERENTIABLE_CONST = Miz3_inline.prove
 (`!c net. (\z. c) complex_differentiable net`,
  ("@binding:Multivariate/canal.ml:1406:4:COMPLEX_DIFFERENTIABLE_CONST:0", {miz|forall c net. (\z. c) complex_differentiable net by (REWRITE_TAC [complex_differentiable] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_CONST]);
|miz}));;

let COMPLEX_DIFFERENTIABLE_ID = Miz3_inline.prove
 (`!net. (\z. z) complex_differentiable net`,
  ("@binding:Multivariate/canal.ml:1411:4:COMPLEX_DIFFERENTIABLE_ID:0", {miz|forall net. (\z. z) complex_differentiable net by (REWRITE_TAC [complex_differentiable] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_ID]);
|miz}));;

let COMPLEX_DIFFERENTIABLE_NEG = Miz3_inline.prove
 (`!f net.
        f complex_differentiable net
        ==> (\z. --(f z)) complex_differentiable net`,
  ("@binding:Multivariate/canal.ml:1416:4:COMPLEX_DIFFERENTIABLE_NEG:0", {miz|forall f net.
    f complex_differentiable net
    ==> (\z. --f z) complex_differentiable net by (REWRITE_TAC [complex_differentiable] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_NEG]);
|miz}));;

let COMPLEX_DIFFERENTIABLE_ADD = Miz3_inline.prove
 (`!f g net.
        f complex_differentiable net /\
        g complex_differentiable net
        ==> (\z. f z + g z) complex_differentiable net`,
  ("@binding:Multivariate/canal.ml:1423:4:COMPLEX_DIFFERENTIABLE_ADD:0", {miz|forall f g net.
    f complex_differentiable net /\ g complex_differentiable net
    ==> (\z. f z + g z) complex_differentiable net by (REWRITE_TAC [complex_differentiable] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_ADD]);
|miz}));;

let COMPLEX_DIFFERENTIABLE_SUB = Miz3_inline.prove
 (`!f g net.
        f complex_differentiable net /\
        g complex_differentiable net
        ==> (\z. f z - g z) complex_differentiable net`,
  ("@binding:Multivariate/canal.ml:1431:4:COMPLEX_DIFFERENTIABLE_SUB:0", {miz|forall f g net.
    f complex_differentiable net /\ g complex_differentiable net
    ==> (\z. f z - g z) complex_differentiable net by (REWRITE_TAC [complex_differentiable] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_SUB]);
|miz}));;

let COMPLEX_DIFFERENTIABLE_INV_WITHIN = Miz3_inline.prove
 (`!f z s.
        f complex_differentiable (at z within s) /\ ~(f z = Cx(&0))
        ==> (\z. inv(f z)) complex_differentiable (at z within s)`,
  ("@binding:Multivariate/canal.ml:1439:4:COMPLEX_DIFFERENTIABLE_INV_WITHIN:0", {miz|forall f z s.
    f complex_differentiable at z within s /\ ~(f z = Cx (&0))
    ==> (\z. inv (f z)) complex_differentiable at z within s by (REWRITE_TAC [complex_differentiable] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_INV_WITHIN]);
|miz}));;

let COMPLEX_DIFFERENTIABLE_MUL_WITHIN = Miz3_inline.prove
 (`!f g z s.
        f complex_differentiable (at z within s) /\
        g complex_differentiable (at z within s)
        ==> (\z. f z * g z) complex_differentiable (at z within s)`,
  ("@binding:Multivariate/canal.ml:1446:4:COMPLEX_DIFFERENTIABLE_MUL_WITHIN:0", {miz|forall f g z s.
    f complex_differentiable at z within s /\
    g complex_differentiable at z within s
    ==> (\z. f z * g z) complex_differentiable at z within s by (REWRITE_TAC [complex_differentiable] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_MUL_WITHIN]);
|miz}));;

let COMPLEX_DIFFERENTIABLE_DIV_WITHIN = Miz3_inline.prove
 (`!f g z s.
        f complex_differentiable (at z within s) /\
        g complex_differentiable (at z within s) /\
        ~(g z = Cx(&0))
        ==> (\z. f z / g z) complex_differentiable (at z within s)`,
  ("@binding:Multivariate/canal.ml:1454:4:COMPLEX_DIFFERENTIABLE_DIV_WITHIN:0", {miz|forall f g z s.
    f complex_differentiable at z within s /\
    g complex_differentiable at z within s /\
    ~(g z = Cx (&0))
    ==> (\z. f z / g z) complex_differentiable at z within s by (REWRITE_TAC [complex_differentiable] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_DIV_WITHIN]);
|miz}));;

let COMPLEX_DIFFERENTIABLE_POW_WITHIN = Miz3_inline.prove
 (`!f n z s.
        f complex_differentiable (at z within s)
        ==> (\z. f z pow n) complex_differentiable (at z within s)`,
  ("@binding:Multivariate/canal.ml:1463:4:COMPLEX_DIFFERENTIABLE_POW_WITHIN:0", {miz|forall f n z s.
    f complex_differentiable at z within s
    ==> (\z. f z pow n) complex_differentiable at z within s by (REWRITE_TAC [complex_differentiable] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_POW_WITHIN]);
|miz}));;

let COMPLEX_DIFFERENTIABLE_CPRODUCT_WITHIN = Miz3_inline.prove
 (`!f k:A->bool z s.
        FINITE k /\
        (!i. i IN k ==> f i complex_differentiable (at z within s))
        ==> (\z. cproduct k (\i. f i z)) complex_differentiable
            (at z within s)`,
  ("@binding:Multivariate/canal.ml:1470:4:COMPLEX_DIFFERENTIABLE_CPRODUCT_WITHIN:0", {miz|!(f:A->real^2->real^2) k z s. (FINITE k /\
(forall i. i IN k ==> f i complex_differentiable at z within s)
==> (\z. cproduct k (\i. f i z)) complex_differentiable at z within s)
proof
  let f be A->real^2->real^2;
  (forall z s.
       (forall i. i IN {} ==> f i complex_differentiable at z within s)
       ==> (\z. cproduct {} (\i. f i z)) complex_differentiable
           at z within s) /\
  (forall x k.
       (forall z s.
            (forall i.
                 i IN k ==> f i complex_differentiable at z within s)
            ==> (\z. cproduct k (\i. f i z)) complex_differentiable
                at z within s) /\
       ~(x IN k) /\
       FINITE k
       ==> (forall z s.
                (forall i.
                     i IN x INSERT k
                     ==> f i complex_differentiable at z within s)
                ==> (\z. cproduct (x INSERT k) (\i. f i z)) complex_differentiable
                    at z within s)) [sufficient2] by SIMP_TAC
    [CPRODUCT_CLAUSES;
    COMPLEX_DIFFERENTIABLE_CONST;
    FORALL_IN_INSERT;
    ETA_AX;
    COMPLEX_DIFFERENTIABLE_MUL_WITHIN];
  forall k.
      FINITE k
      ==> (forall z s.
               (forall i.
                    i IN k ==> f i complex_differentiable at z within s)
               ==> (\z. cproduct k (\i. f i z)) complex_differentiable
                   at z within s) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let COMPLEX_DIFFERENTIABLE_TRANSFORM_WITHIN = Miz3_inline.prove
 (`!f g x s d.
        &0 < d /\
        x IN s /\
        (!x'. x' IN s /\ dist (x',x) < d ==> f x' = g x') /\
        f complex_differentiable (at x within s)
        ==> g complex_differentiable (at x within s)`,
  ("@binding:Multivariate/canal.ml:1481:4:COMPLEX_DIFFERENTIABLE_TRANSFORM_WITHIN:0", {miz|forall f g x s d.
    &0 < d /\
    x IN s /\
    (forall x'. x' IN s /\ dist (x',x) < d ==> f x' = g x') /\
    f complex_differentiable at x within s
    ==> g complex_differentiable at x within s by (REWRITE_TAC [complex_differentiable] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN]);
|miz}));;

let HOLOMORPHIC_TRANSFORM = Miz3_inline.prove
 (`!f g s. (!x. x IN s ==> f x = g x) /\ f holomorphic_on s
           ==> g holomorphic_on s`,
  ("@binding:Multivariate/canal.ml:1491:4:HOLOMORPHIC_TRANSFORM:0", {miz|forall f g s.
    (forall x. x IN s ==> f x = g x) /\ f holomorphic_on s
    ==> g holomorphic_on s
proof
  let f g be real^2->real^2;
  let s be real^2->bool;
  now [sufficient]
    assume forall x. x IN s ==> f x = g x [hyp];
    thus f holomorphic_on s ==> g holomorphic_on s
    proof
      forall x.
          (x IN s ==> f complex_differentiable at x within s)
          ==> x IN s
          ==> g complex_differentiable at x within s [sufficient3]
      proof
        let x be real^2;
        now [sufficient4]
          assume x IN s [hyp2];
          thus (x IN s ==> f complex_differentiable at x within s)
          ==> g complex_differentiable at x within s
          proof
            f complex_differentiable at x within s
            ==> g complex_differentiable at x within s [sufficient5]
            proof
              assume f complex_differentiable at x within s [hyp3];
              exists f d.
                  &0 < d /\
                  x IN s /\
                  (forall x'. x' IN s /\ dist (x',x) < d ==> f x' = g x') /\
                  f complex_differentiable at x within s [sufficient6] by (MAP_EVERY EXISTS_TAC [`f:complex->complex`; `&1`] THEN ASM_SIMP_TAC [REAL_LT_01]), hyp, hyp2, hyp3;
            qed by MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_TRANSFORM_WITHIN, sufficient6;
          qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient5;
        end;
      qed by DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th)), hyp, sufficient4;
      (forall x. x IN s ==> f complex_differentiable at x within s)
      ==> (forall x. x IN s ==> g complex_differentiable at x within s) [sufficient2] by MATCH_MP_TAC MONO_FORALL, sufficient3;
    qed by REWRITE_TAC [holomorphic_on; GSYM complex_differentiable], sufficient2;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient;
|miz}));;

let HOLOMORPHIC_EQ = Miz3_inline.prove
 (`!f g s. (!x. x IN s ==> f x = g x)
           ==> (f holomorphic_on s <=> g holomorphic_on s)`,
  ("@binding:Multivariate/canal.ml:1503:4:HOLOMORPHIC_EQ:0", {miz|forall f g s.
    (forall x. x IN s ==> f x = g x)
    ==> (f holomorphic_on s <=> g holomorphic_on s) by MESON_TAC [HOLOMORPHIC_TRANSFORM];
|miz}));;

let COMPLEX_DIFFERENTIABLE_INV_AT = Miz3_inline.prove
 (`!f z.
        f complex_differentiable at z /\ ~(f z = Cx(&0))
        ==> (\z. inv(f z)) complex_differentiable at z`,
  ("@binding:Multivariate/canal.ml:1508:4:COMPLEX_DIFFERENTIABLE_INV_AT:0", {miz|forall f z.
    f complex_differentiable at z /\ ~(f z = Cx (&0))
    ==> (\z. inv (f z)) complex_differentiable at z by (REWRITE_TAC [complex_differentiable] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_INV_AT]);
|miz}));;

let COMPLEX_DIFFERENTIABLE_MUL_AT = Miz3_inline.prove
 (`!f g z.
        f complex_differentiable at z /\
        g complex_differentiable at z
        ==> (\z. f z * g z) complex_differentiable at z`,
  ("@binding:Multivariate/canal.ml:1515:4:COMPLEX_DIFFERENTIABLE_MUL_AT:0", {miz|forall f g z.
    f complex_differentiable at z /\ g complex_differentiable at z
    ==> (\z. f z * g z) complex_differentiable at z by (REWRITE_TAC [complex_differentiable] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_MUL_AT]);
|miz}));;

let COMPLEX_DIFFERENTIABLE_DIV_AT = Miz3_inline.prove
 (`!f g z.
        f complex_differentiable at z /\
        g complex_differentiable at z /\
        ~(g z = Cx(&0))
        ==> (\z. f z / g z) complex_differentiable at z`,
  ("@binding:Multivariate/canal.ml:1523:4:COMPLEX_DIFFERENTIABLE_DIV_AT:0", {miz|forall f g z.
    f complex_differentiable at z /\
    g complex_differentiable at z /\
    ~(g z = Cx (&0))
    ==> (\z. f z / g z) complex_differentiable at z by (REWRITE_TAC [complex_differentiable] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_DIV_AT]);
|miz}));;

let COMPLEX_DIFFERENTIABLE_POW_AT = Miz3_inline.prove
 (`!f n z.
        f complex_differentiable at z
        ==> (\z. f z pow n) complex_differentiable at z`,
  ("@binding:Multivariate/canal.ml:1532:4:COMPLEX_DIFFERENTIABLE_POW_AT:0", {miz|forall f n z.
    f complex_differentiable at z
    ==> (\z. f z pow n) complex_differentiable at z by (REWRITE_TAC [complex_differentiable] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_POW_AT]);
|miz}));;

let COMPLEX_DIFFERENTIABLE_CPRODUCT_AT = Miz3_inline.prove
 (`!f k:A->bool z.
        FINITE k /\
        (!i. i IN k ==> f i complex_differentiable (at z))
        ==> (\z. cproduct k (\i. f i z)) complex_differentiable (at z)`,
  ("@binding:Multivariate/canal.ml:1539:4:COMPLEX_DIFFERENTIABLE_CPRODUCT_AT:0", {miz|!(f:A->real^2->real^2) k z. (FINITE k /\ (forall i. i IN k ==> f i complex_differentiable at z)
==> (\z. cproduct k (\i. f i z)) complex_differentiable at z)
proof
  let f be A->real^2->real^2;
  (forall z.
       (forall i. i IN {} ==> f i complex_differentiable at z)
       ==> (\z. cproduct {} (\i. f i z)) complex_differentiable at z) /\
  (forall x k.
       (forall z.
            (forall i. i IN k ==> f i complex_differentiable at z)
            ==> (\z. cproduct k (\i. f i z)) complex_differentiable at z) /\
       ~(x IN k) /\
       FINITE k
       ==> (forall z.
                (forall i.
                     i IN x INSERT k ==> f i complex_differentiable at z)
                ==> (\z. cproduct (x INSERT k) (\i. f i z)) complex_differentiable
                    at z)) [sufficient2] by SIMP_TAC
    [CPRODUCT_CLAUSES;
    COMPLEX_DIFFERENTIABLE_CONST;
    FORALL_IN_INSERT;
    ETA_AX;
    COMPLEX_DIFFERENTIABLE_MUL_AT];
  forall k.
      FINITE k
      ==> (forall z.
               (forall i. i IN k ==> f i complex_differentiable at z)
               ==> (\z. cproduct k (\i. f i z)) complex_differentiable
                   at z) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let COMPLEX_DIFFERENTIABLE_TRANSFORM_AT = Miz3_inline.prove
 (`!f g x d.
        &0 < d /\
        (!x'. dist (x',x) < d ==> f x' = g x') /\
        f complex_differentiable at x
        ==> g complex_differentiable at x`,
  ("@binding:Multivariate/canal.ml:1549:4:COMPLEX_DIFFERENTIABLE_TRANSFORM_AT:0", {miz|forall f g x d.
    &0 < d /\
    (forall x'. dist (x',x) < d ==> f x' = g x') /\
    f complex_differentiable at x
    ==> g complex_differentiable at x by (REWRITE_TAC [complex_differentiable] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT]);
|miz}));;

let COMPLEX_DIFFERENTIABLE_COMPOSE_WITHIN = Miz3_inline.prove
 (`!f g x s.
         f complex_differentiable (at x within s) /\
         g complex_differentiable (at (f x) within IMAGE f s)
         ==> (g o f) complex_differentiable (at x within s)`,
  ("@binding:Multivariate/canal.ml:1558:4:COMPLEX_DIFFERENTIABLE_COMPOSE_WITHIN:0", {miz|forall f g x s.
    f complex_differentiable at x within s /\
    g complex_differentiable at (f x) within IMAGE f s
    ==> g o f complex_differentiable at x within s by (REWRITE_TAC [complex_differentiable] THEN MESON_TAC [COMPLEX_DIFF_CHAIN_WITHIN]);
|miz}));;

let COMPLEX_DIFFERENTIABLE_COMPOSE_AT = Miz3_inline.prove
 (`!f g x.
         f complex_differentiable (at x) /\
         g complex_differentiable (at (f x))
         ==> (g o f) complex_differentiable (at x)`,
  ("@binding:Multivariate/canal.ml:1566:4:COMPLEX_DIFFERENTIABLE_COMPOSE_AT:0", {miz|forall f g x.
    f complex_differentiable at x /\ g complex_differentiable at (f x)
    ==> g o f complex_differentiable at x by (REWRITE_TAC [complex_differentiable] THEN MESON_TAC [COMPLEX_DIFF_CHAIN_AT]);
|miz}));;

let COMPLEX_DIFFERENTIABLE_WITHIN_OPEN = Miz3_inline.prove
 (`!f a s.
        a IN s /\ open s
        ==> (f complex_differentiable at a within s <=>
             f complex_differentiable at a)`,
  ("@binding:Multivariate/canal.ml:1574:4:COMPLEX_DIFFERENTIABLE_WITHIN_OPEN:0", {miz|forall f a s.
    a IN s /\ open s
    ==> (f complex_differentiable at a within s <=>
         f complex_differentiable at a) by SIMP_TAC [complex_differentiable; HAS_COMPLEX_DERIVATIVE_WITHIN_OPEN];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Same again for being holomorphic on a set.                                *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_ON_LINEAR = Miz3_inline.prove
 (`!s c. (\w. c * w) holomorphic_on s`,
  ("@binding:Multivariate/canal.ml:1585:4:HOLOMORPHIC_ON_LINEAR:0", {miz|forall s c. (\w. c * w) holomorphic_on s by (REWRITE_TAC [holomorphic_on] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_LINEAR]);
|miz}));;

let HOLOMORPHIC_ON_CONST = Miz3_inline.prove
 (`!c s. (\z. c) holomorphic_on s`,
  ("@binding:Multivariate/canal.ml:1590:4:HOLOMORPHIC_ON_CONST:0", {miz|forall c s. (\z. c) holomorphic_on s by REWRITE_TAC [HOLOMORPHIC_ON_DIFFERENTIABLE; COMPLEX_DIFFERENTIABLE_CONST];
|miz}));;

let HOLOMORPHIC_ON_ID = Miz3_inline.prove
 (`!s. (\z. z) holomorphic_on s`,
  ("@binding:Multivariate/canal.ml:1594:4:HOLOMORPHIC_ON_ID:0", {miz|forall s. (\z. z) holomorphic_on s by REWRITE_TAC [HOLOMORPHIC_ON_DIFFERENTIABLE; COMPLEX_DIFFERENTIABLE_ID];
|miz}));;

let HOLOMORPHIC_ON_COMPOSE = Miz3_inline.prove
 (`!f g s. f holomorphic_on s /\ g holomorphic_on (IMAGE f s)
           ==> (g o f) holomorphic_on s`,
  ("@binding:Multivariate/canal.ml:1598:4:HOLOMORPHIC_ON_COMPOSE:0", {miz|forall f g s.
    f holomorphic_on s /\ g holomorphic_on IMAGE f s
    ==> g o f holomorphic_on s by (SIMP_TAC [holomorphic_on; GSYM complex_differentiable; FORALL_IN_IMAGE] THEN MESON_TAC [COMPLEX_DIFFERENTIABLE_COMPOSE_WITHIN]);
|miz}));;

let HOLOMORPHIC_ON_NEG = Miz3_inline.prove
 (`!f s. f holomorphic_on s ==> (\z. --(f z)) holomorphic_on s`,
  ("@binding:Multivariate/canal.ml:1604:4:HOLOMORPHIC_ON_NEG:0", {miz|forall f s. f holomorphic_on s ==> (\z. --f z) holomorphic_on s by SIMP_TAC [HOLOMORPHIC_ON_DIFFERENTIABLE; COMPLEX_DIFFERENTIABLE_NEG];
|miz}));;

let HOLOMORPHIC_ON_ADD = Miz3_inline.prove
 (`!f g s.
        f holomorphic_on s /\ g holomorphic_on s
        ==> (\z. f z + g z) holomorphic_on s`,
  ("@binding:Multivariate/canal.ml:1608:4:HOLOMORPHIC_ON_ADD:0", {miz|forall f g s.
    f holomorphic_on s /\ g holomorphic_on s
    ==> (\z. f z + g z) holomorphic_on s by SIMP_TAC [HOLOMORPHIC_ON_DIFFERENTIABLE; COMPLEX_DIFFERENTIABLE_ADD];
|miz}));;

let HOLOMORPHIC_ON_SUB = Miz3_inline.prove
 (`!f g s.
        f holomorphic_on s /\ g holomorphic_on s
        ==> (\z. f z - g z) holomorphic_on s`,
  ("@binding:Multivariate/canal.ml:1614:4:HOLOMORPHIC_ON_SUB:0", {miz|forall f g s.
    f holomorphic_on s /\ g holomorphic_on s
    ==> (\z. f z - g z) holomorphic_on s by SIMP_TAC [HOLOMORPHIC_ON_DIFFERENTIABLE; COMPLEX_DIFFERENTIABLE_SUB];
|miz}));;

let HOLOMORPHIC_ON_MUL = Miz3_inline.prove
 (`!f g s.
        f holomorphic_on s /\ g holomorphic_on s
        ==> (\z. f z * g z) holomorphic_on s`,
  ("@binding:Multivariate/canal.ml:1620:4:HOLOMORPHIC_ON_MUL:0", {miz|forall f g s.
    f holomorphic_on s /\ g holomorphic_on s
    ==> (\z. f z * g z) holomorphic_on s by SIMP_TAC [HOLOMORPHIC_ON_DIFFERENTIABLE; COMPLEX_DIFFERENTIABLE_MUL_WITHIN];
|miz}));;

let HOLOMORPHIC_ON_LMUL = Miz3_inline.prove
 (`!f c s. f holomorphic_on s ==> (\x. c * f x) holomorphic_on s`,
  ("@binding:Multivariate/canal.ml:1626:4:HOLOMORPHIC_ON_LMUL:0", {miz|forall f c s. f holomorphic_on s ==> (\x. c * f x) holomorphic_on s by SIMP_TAC [HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST];
|miz}));;

let HOLOMORPHIC_ON_RMUL = Miz3_inline.prove
 (`!f c s. f holomorphic_on s ==> (\x. f x * c) holomorphic_on s`,
  ("@binding:Multivariate/canal.ml:1630:4:HOLOMORPHIC_ON_RMUL:0", {miz|forall f c s. f holomorphic_on s ==> (\x. f x * c) holomorphic_on s by SIMP_TAC [HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST];
|miz}));;

let HOLOMORPHIC_ON_INV = Miz3_inline.prove
 (`!f s. f holomorphic_on s /\ (!z. z IN s ==> ~(f z = Cx(&0)))
         ==> (\z. inv(f z)) holomorphic_on s`,
  ("@binding:Multivariate/canal.ml:1634:4:HOLOMORPHIC_ON_INV:0", {miz|forall f s.
    f holomorphic_on s /\ (forall z. z IN s ==> ~(f z = Cx (&0)))
    ==> (\z. inv (f z)) holomorphic_on s by SIMP_TAC [HOLOMORPHIC_ON_DIFFERENTIABLE; COMPLEX_DIFFERENTIABLE_INV_WITHIN];
|miz}));;

let HOLOMORPHIC_ON_DIV = Miz3_inline.prove
 (`!f g s.
        f holomorphic_on s /\ g holomorphic_on s /\
        (!z. z IN s ==> ~(g z = Cx(&0)))
        ==> (\z. f z / g z) holomorphic_on s`,
  ("@binding:Multivariate/canal.ml:1639:4:HOLOMORPHIC_ON_DIV:0", {miz|forall f g s.
    f holomorphic_on s /\
    g holomorphic_on s /\
    (forall z. z IN s ==> ~(g z = Cx (&0)))
    ==> (\z. f z / g z) holomorphic_on s by SIMP_TAC [HOLOMORPHIC_ON_DIFFERENTIABLE; COMPLEX_DIFFERENTIABLE_DIV_WITHIN];
|miz}));;

let HOLOMORPHIC_ON_POW = Miz3_inline.prove
 (`!f s n. f holomorphic_on s ==> (\z. (f z) pow n) holomorphic_on s`,
  ("@binding:Multivariate/canal.ml:1646:4:HOLOMORPHIC_ON_POW:0", {miz|forall f s n. f holomorphic_on s ==> (\z. f z pow n) holomorphic_on s by SIMP_TAC [HOLOMORPHIC_ON_DIFFERENTIABLE; COMPLEX_DIFFERENTIABLE_POW_WITHIN];
|miz}));;

let HOLOMORPHIC_ON_VSUM = Miz3_inline.prove
 (`!f s k. FINITE k /\ (!a. a IN k ==> (f a) holomorphic_on s)
           ==> (\x. vsum k (\a. f a x)) holomorphic_on s`,
  ("@binding:Multivariate/canal.ml:1650:4:HOLOMORPHIC_ON_VSUM:0", {miz|!(f:?1674049->real^2->real^2) s k. (FINITE k /\ (forall a. a IN k ==> f a holomorphic_on s)
==> (\x. vsum k (\a. f a x)) holomorphic_on s)
proof
  let f be ?1674049->real^2->real^2;
  let s be real^2->bool;
  forall x k.
      ((forall a. a IN k ==> f a holomorphic_on s)
       ==> (\x. vsum k (\a. f a x)) holomorphic_on s) /\
      ~(x IN k) /\
      FINITE k
      ==> (forall a. a = x \/ a IN k ==> f a holomorphic_on s)
      ==> (\x'. f x x' + vsum k (\a. f a x')) holomorphic_on s [sufficient4]
  proof
    let x be ?1674049;
    let k be ?1674049->bool;
    assume ((forall a. a IN k ==> f a holomorphic_on s)
     ==> (\x. vsum k (\a. f a x)) holomorphic_on s) /\
    ~(x IN k) /\
    FINITE k [hyp];
    assume forall a. a = x \/ a IN k ==> f a holomorphic_on s [hyp2];
    (\x'. f x x') holomorphic_on s /\
    (\x. vsum k (\a. f a x)) holomorphic_on s [sufficient5] by ASM_SIMP_TAC [ETA_AX], hyp, hyp2;
  qed by MATCH_MP_TAC HOLOMORPHIC_ON_ADD, sufficient5;
  ((forall a. a IN {} ==> f a holomorphic_on s)
   ==> (\x. vec 0) holomorphic_on s) /\
  (forall x k.
       ((forall a. a IN k ==> f a holomorphic_on s)
        ==> (\x. vsum k (\a. f a x)) holomorphic_on s) /\
       ~(x IN k) /\
       FINITE k
       ==> (forall a. a IN x INSERT k ==> f a holomorphic_on s)
       ==> (\x'. f x x' + vsum k (\a. f a x')) holomorphic_on s) [sufficient3] by SIMP_TAC [HOLOMORPHIC_ON_CONST; IN_INSERT; NOT_IN_EMPTY], sufficient4;
  ((forall a. a IN {} ==> f a holomorphic_on s)
   ==> (\x. vsum {} (\a. f a x)) holomorphic_on s) /\
  (forall x k.
       ((forall a. a IN k ==> f a holomorphic_on s)
        ==> (\x. vsum k (\a. f a x)) holomorphic_on s) /\
       ~(x IN k) /\
       FINITE k
       ==> (forall a. a IN x INSERT k ==> f a holomorphic_on s)
       ==> (\x'. vsum (x INSERT k) (\a. f a x')) holomorphic_on s) [sufficient2] by SIMP_TAC [VSUM_CLAUSES], sufficient3;
  forall k.
      FINITE k
      ==> (forall a. a IN k ==> f a holomorphic_on s)
      ==> (\x. vsum k (\a. f a x)) holomorphic_on s [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let HOLOMORPHIC_ON_CPRODUCT = Miz3_inline.prove
 (`!f k:A->bool s.
        FINITE k /\
        (!i. i IN k ==> f i holomorphic_on s)
        ==> (\z. cproduct k (\i. f i z)) holomorphic_on s`,
  ("@binding:Multivariate/canal.ml:1659:4:HOLOMORPHIC_ON_CPRODUCT:0", {miz|!(f:A->real^2->real^2) k s. (FINITE k /\ (forall i. i IN k ==> f i holomorphic_on s)
==> (\z. cproduct k (\i. f i z)) holomorphic_on s) by SIMP_TAC
  [HOLOMORPHIC_ON_DIFFERENTIABLE; COMPLEX_DIFFERENTIABLE_CPRODUCT_WITHIN];
|miz}));;

let HOLOMORPHIC_ON_COMPOSE_GEN = Miz3_inline.prove
 (`!f g s t. f holomorphic_on s /\ g holomorphic_on t /\
             (!z. z IN s ==> f z IN t)
             ==>  g o f holomorphic_on s`,
  ("@binding:Multivariate/canal.ml:1667:4:HOLOMORPHIC_ON_COMPOSE_GEN:0", {miz|forall f g s t.
    f holomorphic_on s /\
    g holomorphic_on t /\
    (forall z. z IN s ==> f z IN t)
    ==> g o f holomorphic_on s
proof
  forall f g s t.
      (forall x.
           x IN s
           ==> (exists f'. (f has_complex_derivative f') (at x within s))) /\
      (forall x.
           x IN t
           ==> (exists f'. (g has_complex_derivative f') (at x within t))) /\
      (forall z. z IN s ==> f z IN t)
      ==> (forall x.
               x IN s
               ==> (exists f'.
                        (g o f has_complex_derivative f') (at x within s))) [sufficient]
  proof
    let f g be real^2->real^2;
    let s t be real^2->bool;
    assume (forall x.
         x IN s
         ==> (exists f'. (f has_complex_derivative f') (at x within s))) /\
    (forall x.
         x IN t
         ==> (exists f'. (g has_complex_derivative f') (at x within t))) /\
    (forall z. z IN s ==> f z IN t) [hyp];
    let x be real^2;
    assume x IN s [hyp2];
    IMAGE f s SUBSET t [first] by ASM SET_TAC [], hyp, hyp2;
    IMAGE f s SUBSET t
    ==> (exists f'. (g o f has_complex_derivative f') (at x within s)) [second] by ASM_MESON_TAC
      [HAS_COMPLEX_DERIVATIVE_WITHIN_SUBSET; COMPLEX_DIFF_CHAIN_WITHIN], hyp, hyp2;
  qed by SUBGOAL_THEN `IMAGE (f:complex->complex) s SUBSET t` MP_TAC, hyp, hyp2, first, second;
qed by REWRITE_TAC [holomorphic_on], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Same again for the actual derivative function.                            *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_DERIVATIVE = Miz3_inline.prove
 (`!f f' x. (f has_complex_derivative f') (at x)
                ==> complex_derivative f x = f'`,
  ("@binding:Multivariate/canal.ml:1680:4:HAS_COMPLEX_DERIVATIVE_DERIVATIVE:0", {miz|forall f f' x.
    (f has_complex_derivative f') (at x)
    ==> complex_derivative f x = f' by (REWRITE_TAC [complex_derivative] THEN MESON_TAC [COMPLEX_DERIVATIVE_UNIQUE_AT]);
|miz}));;

let HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE = Miz3_inline.prove
 (`!f x. (f has_complex_derivative (complex_derivative f x)) (at x) <=>
         f complex_differentiable at x`,
  ("@binding:Multivariate/canal.ml:1686:4:HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE:0", {miz|forall f x.
    (f has_complex_derivative complex_derivative f x) (at x) <=>
    f complex_differentiable at x by (REWRITE_TAC [complex_differentiable; complex_derivative] THEN MESON_TAC []);
|miz}));;

let COMPLEX_DERIVATIVE_CHAIN = Miz3_inline.prove
 (`!f g z. f complex_differentiable at z /\ g complex_differentiable at (f z)
           ==> complex_derivative (g o f) z =
               complex_derivative g (f z) * complex_derivative f z`,
  ("@binding:Multivariate/canal.ml:1691:4:COMPLEX_DERIVATIVE_CHAIN:0", {miz|forall f g z.
    f complex_differentiable at z /\ g complex_differentiable at (f z)
    ==> complex_derivative (g o f) z =
        complex_derivative g (f z) * complex_derivative f z by MESON_TAC
  [HAS_COMPLEX_DERIVATIVE_DERIVATIVE;
  COMPLEX_DIFF_CHAIN_AT;
  HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE];
|miz}));;

let COMPLEX_DERIVATIVE_LINEAR = Miz3_inline.prove
 (`!c. complex_derivative (\w. c * w) = \z. c`,
  ("@binding:Multivariate/canal.ml:1698:4:COMPLEX_DERIVATIVE_LINEAR:0", {miz|forall c. complex_derivative (\w. c * w) = (\z. c)
proof
  forall c x. complex_derivative (\w. c * w) x = c [sufficient]
  proof
    let c x be real^2;
    ((\w. c * w) has_complex_derivative c) (at x) [sufficient2] by REWRITE_TAC [HAS_COMPLEX_DERIVATIVE_LINEAR];
  qed by MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE, sufficient2;
qed by REWRITE_TAC [FUN_EQ_THM], sufficient;
|miz}));;

let COMPLEX_DERIVATIVE_ID = Miz3_inline.prove
 (`complex_derivative (\w.w) = \z. Cx(&1)`,
  ("@binding:Multivariate/canal.ml:1704:4:COMPLEX_DERIVATIVE_ID:0", {miz|complex_derivative (\w. w) = (\z. Cx (&1)) by (REWRITE_TAC [FUN_EQ_THM] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_DERIVATIVE; HAS_COMPLEX_DERIVATIVE_ID]);
|miz}));;

let COMPLEX_DERIVATIVE_CONST = Miz3_inline.prove
 (`!c. complex_derivative (\w.c) = \z. Cx(&0)`,
  ("@binding:Multivariate/canal.ml:1709:4:COMPLEX_DERIVATIVE_CONST:0", {miz|forall c. complex_derivative (\w. c) = (\z. Cx (&0)) by (REWRITE_TAC [FUN_EQ_THM] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_DERIVATIVE; HAS_COMPLEX_DERIVATIVE_CONST]);
|miz}));;

let COMPLEX_DERIVATIVE_ADD = Miz3_inline.prove
 (`!f g z. f complex_differentiable at z /\ g complex_differentiable at z
           ==> complex_derivative (\w. f w + g w) z =
               complex_derivative f z + complex_derivative g z`,
  ("@binding:Multivariate/canal.ml:1715:4:COMPLEX_DERIVATIVE_ADD:0", {miz|forall f g z.
    f complex_differentiable at z /\ g complex_differentiable at z
    ==> complex_derivative (\w. f w + g w) z =
        complex_derivative f z + complex_derivative g z
proof
  let f g be real^2->real^2;
  let z be real^2;
  assume f complex_differentiable at z /\ g complex_differentiable at z [hyp];
  ((\w. f w + g w) has_complex_derivative
   complex_derivative f z + complex_derivative g z)
  (at z) [sufficient] by ASM_SIMP_TAC
    [HAS_COMPLEX_DERIVATIVE_ADD; HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE], hyp;
qed by MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE, sufficient;
|miz}));;

let COMPLEX_DERIVATIVE_SUB = Miz3_inline.prove
 (`!f g z. f complex_differentiable at z /\ g complex_differentiable at z
           ==> complex_derivative (\w. f w - g w) z =
               complex_derivative f z - complex_derivative g z`,
  ("@binding:Multivariate/canal.ml:1723:4:COMPLEX_DERIVATIVE_SUB:0", {miz|forall f g z.
    f complex_differentiable at z /\ g complex_differentiable at z
    ==> complex_derivative (\w. f w - g w) z =
        complex_derivative f z - complex_derivative g z
proof
  let f g be real^2->real^2;
  let z be real^2;
  assume f complex_differentiable at z /\ g complex_differentiable at z [hyp];
  ((\w. f w - g w) has_complex_derivative
   complex_derivative f z - complex_derivative g z)
  (at z) [sufficient] by ASM_SIMP_TAC
    [HAS_COMPLEX_DERIVATIVE_SUB; HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE], hyp;
qed by MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE, sufficient;
|miz}));;

let COMPLEX_DERIVATIVE_MUL = Miz3_inline.prove
 (`!f g z. f complex_differentiable at z /\ g complex_differentiable at z
           ==> complex_derivative (\w. f w * g w) z =
               f z * complex_derivative g z + complex_derivative f z * g z`,
  ("@binding:Multivariate/canal.ml:1731:4:COMPLEX_DERIVATIVE_MUL:0", {miz|forall f g z.
    f complex_differentiable at z /\ g complex_differentiable at z
    ==> complex_derivative (\w. f w * g w) z =
        f z * complex_derivative g z + complex_derivative f z * g z
proof
  let f g be real^2->real^2;
  let z be real^2;
  assume f complex_differentiable at z /\ g complex_differentiable at z [hyp];
  ((\w. f w * g w) has_complex_derivative
   f z * complex_derivative g z + complex_derivative f z * g z)
  (at z) [sufficient] by ASM_SIMP_TAC
    [HAS_COMPLEX_DERIVATIVE_MUL_AT; HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE], hyp;
qed by MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE, sufficient;
|miz}));;

let COMPLEX_DERIVATIVE_LMUL = Miz3_inline.prove
 (`!f c z. f complex_differentiable at z
             ==> complex_derivative (\w. c * f w) z =
                 c * complex_derivative f z`,
  ("@binding:Multivariate/canal.ml:1739:4:COMPLEX_DERIVATIVE_LMUL:0", {miz|forall f c z.
    f complex_differentiable at z
    ==> complex_derivative (\w. c * f w) z = c * complex_derivative f z
proof
  let f be real^2->real^2;
  let c z be real^2;
  assume f complex_differentiable at z [hyp];
  ((\w. c * f w) has_complex_derivative c * complex_derivative f z)
  (at z) [sufficient] by ASM_SIMP_TAC
    [HAS_COMPLEX_DERIVATIVE_LMUL_AT; HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE], hyp;
qed by MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE, sufficient;
|miz}));;

let COMPLEX_DERIVATIVE_RMUL = Miz3_inline.prove
 (`!f c z. f complex_differentiable at z
           ==> complex_derivative (\w. f w * c) z =
               complex_derivative f z * c`,
  ("@binding:Multivariate/canal.ml:1747:4:COMPLEX_DERIVATIVE_RMUL:0", {miz|forall f c z.
    f complex_differentiable at z
    ==> complex_derivative (\w. f w * c) z = complex_derivative f z * c
proof
  let f be real^2->real^2;
  let c z be real^2;
  assume f complex_differentiable at z [hyp];
  ((\w. f w * c) has_complex_derivative complex_derivative f z * c)
  (at z) [sufficient] by ASM_SIMP_TAC
    [HAS_COMPLEX_DERIVATIVE_RMUL_AT; HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE], hyp;
qed by MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE, sufficient;
|miz}));;

let COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN = Miz3_inline.prove
 (`!f g s z. open s /\ f holomorphic_on s /\ g holomorphic_on s /\ z IN s /\
             (!w. w IN s ==> f w = g w)
             ==> complex_derivative f z = complex_derivative g z`,
  ("@binding:Multivariate/canal.ml:1755:4:COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN:0", {miz|forall f g s z.
    open s /\
    f holomorphic_on s /\
    g holomorphic_on s /\
    z IN s /\
    (forall w. w IN s ==> f w = g w)
    ==> complex_derivative f z = complex_derivative g z
proof
  let f g be real^2->real^2;
  let s be real^2->bool;
  let z be real^2;
  assume open s /\
  f holomorphic_on s /\
  g holomorphic_on s /\
  z IN s /\
  (forall w. w IN s ==> f w = g w) [hyp];
  exists f' z'.
      (f' has_complex_derivative complex_derivative f z) (at z') /\
      (f' has_complex_derivative complex_derivative g z) (at z') [sufficient] by ASM_MESON_TAC
    [HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN;
    HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT;
    HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE], hyp;
qed by MATCH_MP_TAC COMPLEX_DERIVATIVE_UNIQUE_AT, sufficient;
|miz}));;

let COMPLEX_DERIVATIVE_COMPOSE_LINEAR = Miz3_inline.prove
 (`!f c z. f complex_differentiable at (c * z)
           ==> complex_derivative (\w. f (c * w)) z =
               c * complex_derivative f (c * z)`,
  ("@binding:Multivariate/canal.ml:1764:4:COMPLEX_DERIVATIVE_COMPOSE_LINEAR:0", {miz|forall f c z.
    f complex_differentiable at (c * z)
    ==> complex_derivative (\w. f (c * w)) z =
        c * complex_derivative f (c * z) by SIMP_TAC
  [COMPLEX_MUL_SYM;
  REWRITE_RULE
    [o_DEF;
    COMPLEX_DIFFERENTIABLE_ID;
    COMPLEX_DIFFERENTIABLE_LINEAR;
    COMPLEX_DERIVATIVE_LINEAR]
    (SPECL [`\w:complex. c * w`] COMPLEX_DERIVATIVE_CHAIN)];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Caratheodory characterization.                                            *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_CARATHEODORY_AT = Miz3_inline.prove
 (`!f f' z.
        (f has_complex_derivative f') (at z) <=>
        ?g. (!w. f(w) - f(z) = g(w) * (w - z)) /\
            g continuous at z /\ g(z) = f'`,
  ("@binding:Multivariate/canal.ml:1778:4:HAS_COMPLEX_DERIVATIVE_CARATHEODORY_AT:0", {miz|forall f f' z.
    (f has_complex_derivative f') (at z) <=>
    (exists g.
         (forall w. f w - f z = g w * (w - z)) /\
         g continuous at z /\
         g z = f')
proof
  let f be real^2->real^2;
  let f' z be real^2;
  now [forward]
    assume ((\x. (f x - f z) / (x - z)) --> f') (at z) [hyp];
    thus exists g.
        f = (\w. f z + g w * (w - z)) /\ (g --> g z) (at z) /\ g z = f'
    proof
      take \w. if w = z then f' else (f w - f z) / (w - z);
    qed by (ASM_SIMP_TAC [FUN_EQ_THM; COND_RAND; COND_RATOR; COMPLEX_SUB_REFL] THEN CONV_TAC COMPLEX_FIELD), hyp;
  end;
  (exists g.
       f = (\w. f z + g w * (w - z)) /\ (g --> g z) (at z) /\ g z = f')
  ==> ((\x. (f x - f z) / (x - z)) --> f') (at z) [backward]
  proof
    now [sufficient3]
      let g be real^2->real^2;
      assume f = (\w. f z + g w * (w - z)) [hyp2];
      assume (g --> g z) (at z) [hyp3];
      assume g z = f' [hyp4];
      thus ((\x. (f x - f z) / (x - z)) --> f') (at z)
      proof
        now [sufficient4]
          assume (g --> f') (at z) [hyp5];
          thus ((\x. (f x - f z) / (x - z)) --> f') (at z)
          proof
            ((\x. g x - (\x. (g x * (x - z)) / (x - z)) x) --> vec 0) (at z) [sufficient7] by SIMP_TAC
              [LIM_CONST;
              COMPLEX_VEC_0;
              COMPLEX_FIELD
                `~(w = z) ==> x - (x * (w - z)) / (w - z) = Cx(&0)`];
            ((\x. (g x * (x - z)) / (x - z)) --> f') (at z) [sufficient6] by FIRST_X_ASSUM
              ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] LIM_TRANSFORM))), hyp5, sufficient7;
            ((\x.
                  ((\w. f z + g w * (w - z)) x - (\w. f z + g w * (w - z)) z) /
                  (x - z)) -->
             f')
            (at z) [sufficient5] by ASM_SIMP_TAC
              [COMPLEX_RING `(z + a) - (z + b * (w - w)):complex = a`], hyp5, sufficient6;
          qed by FIRST_X_ASSUM SUBST1_TAC, hyp2, hyp5, sufficient5;
        end;
      qed by FIRST_X_ASSUM SUBST_ALL_TAC, hyp2, hyp3, hyp4, sufficient4;
    end;
  qed by STRIP_TAC, sufficient3;
  ((\x. (f x - f z) / (x - z)) --> f') (at z) <=>
  (exists g.
       f = (\w. f z + g w * (w - z)) /\ (g --> g z) (at z) /\ g z = f') [sufficient2] by EQ_TAC, forward, backward;
  (f has_complex_derivative f') (at z) <=>
  (exists g.
       (forall w. f w = f z + g w * (w - z)) /\
       g continuous at z /\
       g z = f') [sufficient] by SIMP_TAC [GSYM FUN_EQ_THM; HAS_COMPLEX_DERIVATIVE_AT; CONTINUOUS_AT], sufficient2;
qed by REWRITE_TAC [COMPLEX_RING `w' - z':complex = a <=> w' = z' + a`], sufficient;
|miz}));;

let HAS_COMPLEX_DERIVATIVE_CARATHEODORY_WITHIN = Miz3_inline.prove
 (`!f f' z s.
        (f has_complex_derivative f') (at z within s) <=>
        ?g. (!w. f(w) - f(z) = g(w) * (w - z)) /\
            g continuous (at z within s) /\ g(z) = f'`,
  ("@binding:Multivariate/canal.ml:1797:4:HAS_COMPLEX_DERIVATIVE_CARATHEODORY_WITHIN:0", {miz|forall f f' z s.
    (f has_complex_derivative f') (at z within s) <=>
    (exists g.
         (forall w. f w - f z = g w * (w - z)) /\
         g continuous at z within s /\
         g z = f')
proof
  let f be real^2->real^2;
  let f' z be real^2;
  let s be real^2->bool;
  now [forward]
    assume ((\x. (f x - f z) / (x - z)) --> f') (at z within s) [hyp];
    thus exists g.
        f = (\w. f z + g w * (w - z)) /\
        (g --> g z) (at z within s) /\
        g z = f'
    proof
      take \w. if w = z then f' else (f w - f z) / (w - z);
    qed by (ASM_SIMP_TAC [FUN_EQ_THM; COND_RAND; COND_RATOR; COMPLEX_SUB_REFL] THEN CONV_TAC COMPLEX_FIELD), hyp;
  end;
  (exists g.
       f = (\w. f z + g w * (w - z)) /\
       (g --> g z) (at z within s) /\
       g z = f')
  ==> ((\x. (f x - f z) / (x - z)) --> f') (at z within s) [backward]
  proof
    now [sufficient3]
      let g be real^2->real^2;
      assume f = (\w. f z + g w * (w - z)) [hyp2];
      assume (g --> g z) (at z within s) [hyp3];
      assume g z = f' [hyp4];
      thus ((\x. (f x - f z) / (x - z)) --> f') (at z within s)
      proof
        now [sufficient4]
          assume (g --> f') (at z within s) [hyp5];
          thus ((\x. (f x - f z) / (x - z)) --> f') (at z within s)
          proof
            ((\x. g x - (\x. (g x * (x - z)) / (x - z)) x) --> vec 0)
            (at z within s) [sufficient7] by SIMP_TAC
              [LIM_CONST;
              COMPLEX_VEC_0;
              COMPLEX_FIELD
                `~(w = z) ==> x - (x * (w - z)) / (w - z) = Cx(&0)`];
            ((\x. (g x * (x - z)) / (x - z)) --> f') (at z within s) [sufficient6] by FIRST_X_ASSUM
              ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] LIM_TRANSFORM))), hyp5, sufficient7;
            ((\x.
                  ((\w. f z + g w * (w - z)) x - (\w. f z + g w * (w - z)) z) /
                  (x - z)) -->
             f')
            (at z within s) [sufficient5] by ASM_SIMP_TAC
              [COMPLEX_RING `(z + a) - (z + b * (w - w)):complex = a`], hyp5, sufficient6;
          qed by FIRST_X_ASSUM SUBST1_TAC, hyp2, hyp5, sufficient5;
        end;
      qed by FIRST_X_ASSUM SUBST_ALL_TAC, hyp2, hyp3, hyp4, sufficient4;
    end;
  qed by STRIP_TAC, sufficient3;
  ((\x. (f x - f z) / (x - z)) --> f') (at z within s) <=>
  (exists g.
       f = (\w. f z + g w * (w - z)) /\
       (g --> g z) (at z within s) /\
       g z = f') [sufficient2] by EQ_TAC, forward, backward;
  (f has_complex_derivative f') (at z within s) <=>
  (exists g.
       (forall w. f w = f z + g w * (w - z)) /\
       g continuous at z within s /\
       g z = f') [sufficient] by SIMP_TAC [GSYM FUN_EQ_THM; HAS_COMPLEX_DERIVATIVE_WITHIN; CONTINUOUS_WITHIN], sufficient2;
qed by REWRITE_TAC [COMPLEX_RING `w' - z':complex = a <=> w' = z' + a`], sufficient;
|miz}));;

let COMPLEX_DIFFERENTIABLE_CARATHEODORY_AT = Miz3_inline.prove
 (`!f z. f complex_differentiable at z <=>
         ?g. (!w. f(w) - f(z) = g(w) * (w - z)) /\ g continuous at z`,
  ("@binding:Multivariate/canal.ml:1817:4:COMPLEX_DIFFERENTIABLE_CARATHEODORY_AT:0", {miz|forall f z.
    f complex_differentiable at z <=>
    (exists g.
         (forall w. f w - f z = g w * (w - z)) /\ g continuous at z) by (SIMP_TAC [complex_differentiable; HAS_COMPLEX_DERIVATIVE_CARATHEODORY_AT] THEN MESON_TAC []);
|miz}));;

let COMPLEX_DIFFERENTIABLE_CARATHEODORY_WITHIN = Miz3_inline.prove
 (`!f z s.
      f complex_differentiable (at z within s) <=>
      ?g. (!w. f(w) - f(z) = g(w) * (w - z)) /\ g continuous (at z within s)`,
  ("@binding:Multivariate/canal.ml:1823:4:COMPLEX_DIFFERENTIABLE_CARATHEODORY_WITHIN:0", {miz|forall f z s.
    f complex_differentiable at z within s <=>
    (exists g.
         (forall w. f w - f z = g w * (w - z)) /\
         g continuous at z within s) by (SIMP_TAC [complex_differentiable; HAS_COMPLEX_DERIVATIVE_CARATHEODORY_WITHIN] THEN MESON_TAC []);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A slightly stronger, more traditional notion of analyticity on a set.     *)
(* ------------------------------------------------------------------------- *)

parse_as_infix ("analytic_on",(12,"right"));;

let analytic_on = new_definition
 `f analytic_on s <=>
      !x. x IN s ==> ?e. &0 < e /\ f holomorphic_on ball(x,e)`;;

let ANALYTIC_IMP_HOLOMORPHIC = Miz3_inline.prove
 (`!f s. f analytic_on s ==> f holomorphic_on s`,
  ("@binding:Multivariate/canal.ml:1841:4:ANALYTIC_IMP_HOLOMORPHIC:0", {miz|forall f s. f analytic_on s ==> f holomorphic_on s
proof
  forall f s.
      (forall x.
           x IN s
           ==> (exists e.
                    &0 < e /\
                    (forall x'.
                         x' IN ball (x,e)
                         ==> (exists f'.
                                  (f has_complex_derivative f')
                                  (at x' within ball (x,e))))))
      ==> (forall x.
               x IN s
               ==> (exists f'.
                        (f has_complex_derivative f') (at x within s))) [sufficient] by (SIMP_TAC [HAS_COMPLEX_DERIVATIVE_WITHIN_OPEN; OPEN_BALL] THEN MESON_TAC [HAS_COMPLEX_DERIVATIVE_AT_WITHIN; CENTRE_IN_BALL]);
qed by REWRITE_TAC [analytic_on; holomorphic_on], sufficient;
|miz}));;

let ANALYTIC_ON_OPEN = Miz3_inline.prove
 (`!f s. open s ==> (f analytic_on s <=> f holomorphic_on s)`,
  ("@binding:Multivariate/canal.ml:1847:4:ANALYTIC_ON_OPEN:0", {miz|forall f s. open s ==> (f analytic_on s <=> f holomorphic_on s)
proof
  let f be real^2->real^2;
  let s be real^2->bool;
  assume open s [hyp];
  f analytic_on s ==> f holomorphic_on s [forward] by REWRITE_TAC [ANALYTIC_IMP_HOLOMORPHIC];
  f holomorphic_on s ==> f analytic_on s [backward]
  proof
    (forall x. x IN s ==> (exists e. &0 < e /\ ball (x,e) SUBSET s))
    ==> (forall x.
             x IN s ==> (exists f'. (f has_complex_derivative f') (at x)))
    ==> (forall x.
             x IN s
             ==> (exists e.
                      &0 < e /\
                      (forall x'.
                           x' IN ball (x,e)
                           ==> (exists f'.
                                    (f has_complex_derivative f') (at x'))))) [sufficient3] by (REWRITE_TAC [SUBSET] THEN MESON_TAC [CENTRE_IN_BALL]), hyp;
    (forall x.
         x IN s ==> (exists f'. (f has_complex_derivative f') (at x)))
    ==> (forall x.
             x IN s
             ==> (exists e.
                      &0 < e /\
                      (forall x'.
                           x' IN ball (x,e)
                           ==> (exists f'.
                                    (f has_complex_derivative f') (at x'))))) [sufficient2] by FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL])), hyp, sufficient3;
    (forall x.
         x IN s
         ==> (exists f'. (f has_complex_derivative f') (at x within s)))
    ==> (forall x.
             x IN s
             ==> (exists e.
                      &0 < e /\
                      (forall x'.
                           x' IN ball (x,e)
                           ==> (exists f'.
                                    (f has_complex_derivative f')
                                    (at x' within ball (x,e)))))) [sufficient] by ASM_SIMP_TAC [HAS_COMPLEX_DERIVATIVE_WITHIN_OPEN; OPEN_BALL], hyp, sufficient2;
  qed by REWRITE_TAC [analytic_on; holomorphic_on], sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

let ANALYTIC_ON_IMP_DIFFERENTIABLE_AT = Miz3_inline.prove
 (`!f s x. f analytic_on s /\ x IN s ==> f complex_differentiable (at x)`,
  ("@binding:Multivariate/canal.ml:1855:4:ANALYTIC_ON_IMP_DIFFERENTIABLE_AT:0", {miz|forall f s x.
    f analytic_on s /\ x IN s ==> f complex_differentiable at x by (SIMP_TAC
  [analytic_on; HOLOMORPHIC_ON_OPEN; OPEN_BALL; complex_differentiable] THEN MESON_TAC [CENTRE_IN_BALL]);
|miz}));;

let ANALYTIC_ON_SUBSET = Miz3_inline.prove
 (`!f s t. f analytic_on s /\ t SUBSET s ==> f analytic_on t`,
  ("@binding:Multivariate/canal.ml:1861:4:ANALYTIC_ON_SUBSET:0", {miz|forall f s t. f analytic_on s /\ t SUBSET s ==> f analytic_on t by (REWRITE_TAC [analytic_on; SUBSET] THEN MESON_TAC []);
|miz}));;

let ANALYTIC_ON_UNION = Miz3_inline.prove
 (`!f s t. f analytic_on (s UNION t) <=> f analytic_on s /\ f analytic_on t`,
  ("@binding:Multivariate/canal.ml:1865:4:ANALYTIC_ON_UNION:0", {miz|forall f s t.
    f analytic_on s UNION t <=> f analytic_on s /\ f analytic_on t by (REWRITE_TAC [analytic_on; IN_UNION] THEN MESON_TAC []);
|miz}));;

let ANALYTIC_ON_UNIONS = Miz3_inline.prove
 (`!f s. f analytic_on (UNIONS s) <=> (!t. t IN s ==> f analytic_on t)`,
  ("@binding:Multivariate/canal.ml:1869:4:ANALYTIC_ON_UNIONS:0", {miz|forall f s.
    f analytic_on UNIONS s <=> (forall t. t IN s ==> f analytic_on t) by (REWRITE_TAC [analytic_on; IN_UNIONS] THEN MESON_TAC []);
|miz}));;

let ANALYTIC_ON_HOLOMORPHIC = Miz3_inline.prove
 (`!f s. f analytic_on s <=> ?t. open t /\ s SUBSET t /\ f holomorphic_on t`,
  ("@binding:Multivariate/canal.ml:1873:4:ANALYTIC_ON_HOLOMORPHIC:0", {miz|forall f s.
    f analytic_on s <=>
    (exists t. open t /\ s SUBSET t /\ f holomorphic_on t)
proof
  let f be real^2->real^2;
  let s be real^2->bool;
  exists y.
      (f analytic_on s <=> y) /\
      (y <=> (exists t. open t /\ s SUBSET t /\ f holomorphic_on t)) [sufficient]
  proof
    take exists t. open t /\ s SUBSET t /\ f analytic_on t;
    thus f analytic_on s <=> (exists t. open t /\ s SUBSET t /\ f analytic_on t)
    proof
      now [forward]
        assume f analytic_on s [hyp];
        thus exists t. open t /\ s SUBSET t /\ f analytic_on t
        proof
          take UNIONS {u | open u /\ f analytic_on u};
          s SUBSET UNIONS {u | open u /\ f analytic_on u} [sufficient2] by (REWRITE_TAC [SUBSET; IN_UNIONS; IN_ELIM_THM] THEN ASM_MESON_TAC [analytic_on; ANALYTIC_ON_OPEN; OPEN_BALL; CENTRE_IN_BALL]), hyp;
        qed by SIMP_TAC [IN_ELIM_THM; OPEN_UNIONS; ANALYTIC_ON_UNIONS], hyp, sufficient2;
      end;
      (exists t. open t /\ s SUBSET t /\ f analytic_on t) ==> f analytic_on s [backward] by MESON_TAC [ANALYTIC_ON_SUBSET];
    qed by EQ_TAC, forward, backward;
    thus (exists t. open t /\ s SUBSET t /\ f analytic_on t) <=>
    (exists t. open t /\ s SUBSET t /\ f holomorphic_on t) by MESON_TAC [ANALYTIC_ON_OPEN];
  end;
qed by MATCH_MP_TAC EQ_TRANS, sufficient;
|miz}));;

let ANALYTIC_ON_LINEAR = Miz3_inline.prove
 (`!s c. (\w. c * w) analytic_on s`,
  ("@binding:Multivariate/canal.ml:1885:4:ANALYTIC_ON_LINEAR:0", {miz|forall s c. (\w. c * w) analytic_on s
proof
  let s be real^2->bool;
  let c be real^2;
  exists t. open t /\ s SUBSET t [sufficient]
  proof
    take (:real^2);
  qed by REWRITE_TAC [OPEN_UNIV; SUBSET_UNIV];
qed by REWRITE_TAC [ANALYTIC_ON_HOLOMORPHIC; HOLOMORPHIC_ON_LINEAR], sufficient;
|miz}));;

let ANALYTIC_ON_CONST = Miz3_inline.prove
 (`!c s. (\z. c) analytic_on s`,
  ("@binding:Multivariate/canal.ml:1891:4:ANALYTIC_ON_CONST:0", {miz|forall c s. (\z. c) analytic_on s by (REWRITE_TAC [analytic_on; HOLOMORPHIC_ON_CONST] THEN MESON_TAC [REAL_LT_01]);
|miz}));;

let ANALYTIC_ON_ID = Miz3_inline.prove
 (`!s. (\z. z) analytic_on s`,
  ("@binding:Multivariate/canal.ml:1895:4:ANALYTIC_ON_ID:0", {miz|forall s. (\z. z) analytic_on s by (REWRITE_TAC [analytic_on; HOLOMORPHIC_ON_ID] THEN MESON_TAC [REAL_LT_01]);
|miz}));;

let ANALYTIC_ON_COMPOSE = Miz3_inline.prove
 (`!f g s. f analytic_on s /\ g analytic_on (IMAGE f s)
           ==> (g o f) analytic_on s`,
  ("@binding:Multivariate/canal.ml:1899:4:ANALYTIC_ON_COMPOSE:0", {miz|!f g s.
    f analytic_on s /\ g analytic_on IMAGE f s ==> g o f analytic_on s [1]
proof
  !s g f.
      (!x.
           x IN s
           ==> (?e.
                    real_lt (real_of_num 0) e /\
                    f holomorphic_on ball (x,e))) /\
      (!x.
           x IN s
           ==> (?e.
                    real_lt (real_of_num 0) e /\
                    g holomorphic_on ball (f x,e)))
      ==> (!x.
               x IN s
               ==> (?e.
                        real_lt (real_of_num 0) e /\
                        g o f holomorphic_on ball (x,e))) [2]
  proof
    let s be real^2->bool;
    let g f be real^2->real^2;
    (!x.
    x IN s
    ==> (?e. real_lt (real_of_num 0) e /\ g holomorphic_on ball (f x,e)))
    ==> (!x.
    x IN s
    ==> (?e. real_lt (real_of_num 0) e /\ f holomorphic_on ball (x,e)))
    ==> (!x.
    x IN s
    ==> (?e.
            real_lt (real_of_num 0) e /\
            g o f holomorphic_on ball (x,e))) [3]
    proof
      assume !x.
                 x IN s
                 ==> (?e.
                          real_lt (real_of_num 0) e /\
                          g holomorphic_on ball (f x,e)) [4];
      assume !x.
                 x IN s
                 ==> (?e.
                          real_lt (real_of_num 0) e /\
                          f holomorphic_on ball (x,e)) [5];
      !z.
          z IN s
          ==> (?e.
                   real_lt (real_of_num 0) e /\
                   g o f holomorphic_on ball (z,e)) [6]
      proof
        let z be real^2;
        z IN s
        ==> (?e.
                 real_lt (real_of_num 0) e /\
                 g o f holomorphic_on ball (z,e)) [7]
        proof
          assume z IN s [8];
          !d.
              f holomorphic_on ball (z,d)
              ==> real_lt (real_of_num 0) d
              ==> (?e.
                       real_lt (real_of_num 0) e /\
                       g o f holomorphic_on ball (z,e)) [9]
          proof
            let d be real;
            assume f holomorphic_on ball (z,d) [10];
            assume real_lt (real_of_num 0) d [11];
            !e.
                g holomorphic_on ball (f z,e)
                ==> real_lt (real_of_num 0) e
                ==> (!e.
                         real_lt (real_of_num 0) e
                         ==> (?d.
                                  real_lt (real_of_num 0) d /\
                                  IMAGE f (ball (z,d)) SUBSET
                                  ball (f z,e)))
                ==> (?e.
                         real_lt (real_of_num 0) e /\
                         g o f holomorphic_on ball (z,e)) [12]
            proof
              let e be real;
              assume g holomorphic_on ball (f z,e) [13];
              assume real_lt (real_of_num 0) e [14];
              !k.
                  IMAGE f (ball (z,k)) SUBSET ball (f z,e)
                  ==> real_lt (real_of_num 0) k
                  ==> (?e.
                           real_lt (real_of_num 0) e /\
                           g o f holomorphic_on ball (z,e)) [15]
              proof
                let k be real;
                assume IMAGE f (ball (z,k)) SUBSET ball (f z,e) [16];
                assume real_lt (real_of_num 0) k [17];
                f holomorphic_on ball (z,d) /\
                ball (z,real_min d k) SUBSET ball (z,d) [18]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [BALL_MIN_INTER; INTER_SUBSET]),8,11,10,14,13,17,16;
                ?s.
                    f holomorphic_on s /\
                    ball (z,real_min d k) SUBSET s [19]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ball(z:complex,d)")),8,11,10,14,13,17,16,18;
                f holomorphic_on ball (z,real_min d k) [20]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET),8,11,10,14,13,17,16,19;
                IMAGE f (ball (z,d) INTER ball (z,k)) SUBSET
                ball (f z,e) [21]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),8,11,10,14,13,17,16;
                g holomorphic_on ball (f z,e) /\
                IMAGE f (ball (z,real_min d k)) SUBSET ball (f z,e) [22]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [BALL_MIN_INTER; INTER_SUBSET]),8,11,10,14,13,17,16,21;
                ?s.
                    g holomorphic_on s /\
                    IMAGE f (ball (z,real_min d k)) SUBSET s [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ball((f:complex->complex) z,e)")),8,11,10,14,13,17,16,22;
                g holomorphic_on IMAGE f (ball (z,real_min d k)) [24]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET),8,11,10,14,13,17,16,23;
                f holomorphic_on ball (z,real_min d k) /\
                g holomorphic_on IMAGE f (ball (z,real_min d k)) [25]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,11,10,14,13,17,16,20,24;
                g o f holomorphic_on ball (z,real_min d k) [26]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE),8,11,10,14,13,17,16,25;
                real_lt (real_of_num 0) (real_min d k) /\
                g o f holomorphic_on ball (z,real_min d k) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_LT_MIN]),8,11,10,14,13,17,16,26;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "min (d:real) k")),8,11,10,14,13,17,16,27;
              (?d.
                   real_lt (real_of_num 0) d /\
                   IMAGE f (ball (z,d)) SUBSET ball (f z,e))
              ==> (?e.
                       real_lt (real_of_num 0) e /\
                       g o f holomorphic_on ball (z,e)) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:real") STRIP_ASSUME_TAC)),8,11,10,14,13,15;
              (real_lt (real_of_num 0) e
               ==> (?d.
                        real_lt (real_of_num 0) d /\
                        IMAGE f (ball (z,d)) SUBSET ball (f z,e)))
              ==> (?e.
                       real_lt (real_of_num 0) e /\
                       g o f holomorphic_on ball (z,e)) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,11,10,14,13,28;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "e:real")))),8,11,10,14,13,29;
            (?e.
                 real_lt (real_of_num 0) e /\
                 g holomorphic_on ball (f z,e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?d.
                              real_lt (real_of_num 0) d /\
                              IMAGE f (ball (z,d)) SUBSET ball (f z,e)))
            ==> (?e.
                     real_lt (real_of_num 0) e /\
                     g o f holomorphic_on ball (z,e)) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "e:real") STRIP_ASSUME_TAC)),8,11,10,12;
            (z IN s
             ==> (?e.
                      real_lt (real_of_num 0) e /\
                      g holomorphic_on ball (f z,e)))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?d.
                              real_lt (real_of_num 0) d /\
                              IMAGE f (ball (z,d)) SUBSET ball (f z,e)))
            ==> (?e.
                     real_lt (real_of_num 0) e /\
                     g o f holomorphic_on ball (z,e)) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),8,11,10,30;
            (!e.
                 real_lt (real_of_num 0) e
                 ==> (?d.
                          real_lt (real_of_num 0) d /\
                          IMAGE f (ball (z,d)) SUBSET ball (f z,e)))
            ==> (?e.
                     real_lt (real_of_num 0) e /\
                     g o f holomorphic_on ball (z,e)) [32]
              by MIZ3_HOL_BRANCHES ["g"; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "z:complex")))),4,8,11,10,31;
            (z IN ball (z,d) ==> f continuous at z)
            ==> (?e.
                     real_lt (real_of_num 0) e /\
                     g o f holomorphic_on ball (z,e)) [33]
              by MIZ3_HOL_BRANCHES ["g"; ""; ""; ""] 1 (ASM_REWRITE_TAC [CENTRE_IN_BALL; CONTINUOUS_AT_BALL]),4,8,11,10,32;
            (!x. x IN ball (z,d) ==> f continuous at x)
            ==> (?e.
                     real_lt (real_of_num 0) e /\
                     g o f holomorphic_on ball (z,e)) [34]
              by MIZ3_HOL_BRANCHES ["g"; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "z:complex")))),4,8,11,10,33;
            f continuous_on ball (z,d)
            ==> (?e.
                     real_lt (real_of_num 0) e /\
                     g o f holomorphic_on ball (z,e)) [35]
              by MIZ3_HOL_BRANCHES ["g"; ""; ""; ""] 1 (SIMP_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_BALL]),4,8,11,10,34;
          qed
            by MIZ3_HOL_BRANCHES ["g"; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP HOLOMORPHIC_ON_IMP_CONTINUOUS_ON))),4,8,11,10,35;
          (?e.
               real_lt (real_of_num 0) e /\ f holomorphic_on ball (z,e))
          ==> (?e.
                   real_lt (real_of_num 0) e /\
                   g o f holomorphic_on ball (z,e)) [36]
            by MIZ3_HOL_BRANCHES ["g"; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:real") STRIP_ASSUME_TAC)),4,8,9;
          (z IN s
           ==> (?e.
                    real_lt (real_of_num 0) e /\
                    f holomorphic_on ball (z,e)))
          ==> (?e.
                   real_lt (real_of_num 0) e /\
                   g o f holomorphic_on ball (z,e)) [37]
            by MIZ3_HOL_BRANCHES ["g"; ""] 1 (ASM_REWRITE_TAC []),4,8,36;
        qed
          by MIZ3_HOL_BRANCHES ["f"; "g"; ""] 1 (REMOVE_THEN "f" ((o) MP_TAC (SPEC (parse_term "z:complex")))),5,4,8,37;
      qed by MIZ3_HOL_BRANCHES ["f"; "g"] 1 (DISCH_TAC),5,4,7;
    qed
      by MIZ3_HOL_BRANCHES ["f"; "g"] 1 (X_GEN_TAC (parse_term "z:complex")),5,4,6;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "f") (LABEL_TAC "g"))),3;
  !f g s.
      (!x.
           x IN s
           ==> (?e.
                    real_lt (real_of_num 0) e /\
                    f holomorphic_on ball (x,e))) /\
      (!x.
           x IN s
           ==> (?e.
                    real_lt (real_of_num 0) e /\
                    g holomorphic_on ball (f x,e)))
      ==> (!x.
               x IN s
               ==> (?e.
                        real_lt (real_of_num 0) e /\
                        g o f holomorphic_on ball (x,e))) [38]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [analytic_on; FORALL_IN_IMAGE]),38;
|miz}));;

let ANALYTIC_ON_COMPOSE_GEN = Miz3_inline.prove
 (`!f g s t. f analytic_on s /\ g analytic_on t /\ (!z. z IN s ==> f z IN t)
             ==> g o f analytic_on s`,
  ("@binding:Multivariate/canal.ml:1922:4:ANALYTIC_ON_COMPOSE_GEN:0", {miz|forall f g s t.
    f analytic_on s /\
    g analytic_on t /\
    (forall z. z IN s ==> f z IN t)
    ==> g o f analytic_on s
proof
  let f g be real^2->real^2;
  let s t be real^2->bool;
  assume f analytic_on s /\ g analytic_on t /\ (forall z. z IN s ==> f z IN t) [hyp];
  exists s'. g analytic_on s' /\ IMAGE f s SUBSET s' [sufficient3] by ASM SET_TAC [], hyp;
  g analytic_on IMAGE f s [sufficient2] by MATCH_MP_TAC ANALYTIC_ON_SUBSET, sufficient3;
  f analytic_on s /\ g analytic_on IMAGE f s [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MATCH_MP_TAC ANALYTIC_ON_COMPOSE, sufficient;
|miz}));;

let ANALYTIC_ON_NEG = Miz3_inline.prove
 (`!f s. f analytic_on s ==> (\z. --(f z)) analytic_on s`,
  ("@binding:Multivariate/canal.ml:1928:4:ANALYTIC_ON_NEG:0", {miz|forall f s. f analytic_on s ==> (\z. --f z) analytic_on s by (SIMP_TAC [analytic_on] THEN MESON_TAC [HOLOMORPHIC_ON_NEG]);
|miz}));;

let ANALYTIC_ON_ADD = Miz3_inline.prove
 (`!f g s.
        f analytic_on s /\ g analytic_on s ==> (\z. f z + g z) analytic_on s`,
  ("@binding:Multivariate/canal.ml:1932:4:ANALYTIC_ON_ADD:0", {miz|forall f g s.
    f analytic_on s /\ g analytic_on s
    ==> (\z. f z + g z) analytic_on s
proof
  let f g be real^2->real^2;
  let s be real^2->bool;
  forall x.
      (x IN s ==> (exists e. &0 < e /\ f holomorphic_on ball (x,e))) /\
      (x IN s ==> (exists e. &0 < e /\ g holomorphic_on ball (x,e)))
      ==> x IN s
      ==> (exists e. &0 < e /\ (\z. f z + g z) holomorphic_on ball (x,e)) [sufficient3]
  proof
    let x be real^2;
    now [sufficient4]
      assume x IN s [hyp];
      thus (x IN s ==> (exists e. &0 < e /\ f holomorphic_on ball (x,e))) /\
      (x IN s ==> (exists e. &0 < e /\ g holomorphic_on ball (x,e)))
      ==> (exists e. &0 < e /\ (\z. f z + g z) holomorphic_on ball (x,e))
      proof
        (exists e. &0 < e /\ f holomorphic_on ball (x,e)) /\
        (exists e. &0 < e /\ g holomorphic_on ball (x,e))
        ==> (exists e. &0 < e /\ (\z. f z + g z) holomorphic_on ball (x,e)) [sufficient5]
        proof
          assume (exists e. &0 < e /\ f holomorphic_on ball (x,e)) /\
          (exists e. &0 < e /\ g holomorphic_on ball (x,e)) [given];
          consider d such that &0 < d /\ f holomorphic_on ball (x,d) [given_fact] by MESON_TAC, given;
          consider e such that &0 < e /\ g holomorphic_on ball (x,e) [given_fact2] by MESON_TAC, given;
          take min d e;
          f holomorphic_on ball (x,d) INTER ball (x,e) /\
          g holomorphic_on ball (x,d) INTER ball (x,e) [sufficient7] by ASM_MESON_TAC [HOLOMORPHIC_ON_SUBSET; INTER_SUBSET], hyp, given_fact, given_fact2;
          (\z. f z + g z) holomorphic_on ball (x,d) INTER ball (x,e) [sufficient6] by MATCH_MP_TAC HOLOMORPHIC_ON_ADD, sufficient7;
        qed by ASM_REWRITE_TAC [REAL_LT_MIN; BALL_MIN_INTER; IN_INTER], hyp, given_fact, given_fact2, sufficient6;
      qed by ASM_REWRITE_TAC [], hyp, sufficient5;
    end;
  qed by DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th)), sufficient4;
  (forall x.
       (x IN s ==> (exists e. &0 < e /\ f holomorphic_on ball (x,e))) /\
       (x IN s ==> (exists e. &0 < e /\ g holomorphic_on ball (x,e))))
  ==> (forall x.
           x IN s
           ==> (exists e.
                    &0 < e /\ (\z. f z + g z) holomorphic_on ball (x,e))) [sufficient2] by MATCH_MP_TAC MONO_FORALL, sufficient3;
  (forall x.
       x IN s ==> (exists e. &0 < e /\ f holomorphic_on ball (x,e))) /\
  (forall x.
       x IN s ==> (exists e. &0 < e /\ g holomorphic_on ball (x,e)))
  ==> (forall x.
           x IN s
           ==> (exists e.
                    &0 < e /\ (\z. f z + g z) holomorphic_on ball (x,e))) [sufficient] by REWRITE_TAC [AND_FORALL_THM], sufficient2;
qed by REWRITE_TAC [analytic_on], sufficient;
|miz}));;

let ANALYTIC_ON_SUB = Miz3_inline.prove
 (`!f g s.
        f analytic_on s /\ g analytic_on s ==> (\z. f z - g z) analytic_on s`,
  ("@binding:Multivariate/canal.ml:1945:4:ANALYTIC_ON_SUB:0", {miz|forall f g s.
    f analytic_on s /\ g analytic_on s
    ==> (\z. f z - g z) analytic_on s by SIMP_TAC [complex_sub; ANALYTIC_ON_ADD; ANALYTIC_ON_NEG];
|miz}));;

let ANALYTIC_ON_MUL = Miz3_inline.prove
 (`!f g s.
        f analytic_on s /\ g analytic_on s ==> (\z. f z * g z) analytic_on s`,
  ("@binding:Multivariate/canal.ml:1950:4:ANALYTIC_ON_MUL:0", {miz|forall f g s.
    f analytic_on s /\ g analytic_on s
    ==> (\z. f z * g z) analytic_on s
proof
  let f g be real^2->real^2;
  let s be real^2->bool;
  forall x.
      (x IN s ==> (exists e. &0 < e /\ f holomorphic_on ball (x,e))) /\
      (x IN s ==> (exists e. &0 < e /\ g holomorphic_on ball (x,e)))
      ==> x IN s
      ==> (exists e. &0 < e /\ (\z. f z * g z) holomorphic_on ball (x,e)) [sufficient3]
  proof
    let x be real^2;
    now [sufficient4]
      assume x IN s [hyp];
      thus (x IN s ==> (exists e. &0 < e /\ f holomorphic_on ball (x,e))) /\
      (x IN s ==> (exists e. &0 < e /\ g holomorphic_on ball (x,e)))
      ==> (exists e. &0 < e /\ (\z. f z * g z) holomorphic_on ball (x,e))
      proof
        (exists e. &0 < e /\ f holomorphic_on ball (x,e)) /\
        (exists e. &0 < e /\ g holomorphic_on ball (x,e))
        ==> (exists e. &0 < e /\ (\z. f z * g z) holomorphic_on ball (x,e)) [sufficient5]
        proof
          assume (exists e. &0 < e /\ f holomorphic_on ball (x,e)) /\
          (exists e. &0 < e /\ g holomorphic_on ball (x,e)) [given];
          consider d such that &0 < d /\ f holomorphic_on ball (x,d) [given_fact] by MESON_TAC, given;
          consider e such that &0 < e /\ g holomorphic_on ball (x,e) [given_fact2] by MESON_TAC, given;
          take min d e;
          f holomorphic_on ball (x,d) INTER ball (x,e) /\
          g holomorphic_on ball (x,d) INTER ball (x,e) [sufficient7] by ASM_MESON_TAC [HOLOMORPHIC_ON_SUBSET; INTER_SUBSET], hyp, given_fact, given_fact2;
          (\z. f z * g z) holomorphic_on ball (x,d) INTER ball (x,e) [sufficient6] by MATCH_MP_TAC HOLOMORPHIC_ON_MUL, sufficient7;
        qed by ASM_REWRITE_TAC [REAL_LT_MIN; BALL_MIN_INTER; IN_INTER], hyp, given_fact, given_fact2, sufficient6;
      qed by ASM_REWRITE_TAC [], hyp, sufficient5;
    end;
  qed by DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th)), sufficient4;
  (forall x.
       (x IN s ==> (exists e. &0 < e /\ f holomorphic_on ball (x,e))) /\
       (x IN s ==> (exists e. &0 < e /\ g holomorphic_on ball (x,e))))
  ==> (forall x.
           x IN s
           ==> (exists e.
                    &0 < e /\ (\z. f z * g z) holomorphic_on ball (x,e))) [sufficient2] by MATCH_MP_TAC MONO_FORALL, sufficient3;
  (forall x.
       x IN s ==> (exists e. &0 < e /\ f holomorphic_on ball (x,e))) /\
  (forall x.
       x IN s ==> (exists e. &0 < e /\ g holomorphic_on ball (x,e)))
  ==> (forall x.
           x IN s
           ==> (exists e.
                    &0 < e /\ (\z. f z * g z) holomorphic_on ball (x,e))) [sufficient] by REWRITE_TAC [AND_FORALL_THM], sufficient2;
qed by REWRITE_TAC [analytic_on], sufficient;
|miz}));;

let ANALYTIC_ON_INV = Miz3_inline.prove
 (`!f s. f analytic_on s /\ (!z. z IN s ==> ~(f z = Cx(&0)))
         ==> (\z. inv(f z)) analytic_on s`,
  ("@binding:Multivariate/canal.ml:1963:4:ANALYTIC_ON_INV:0", {miz|forall f s.
    f analytic_on s /\ (forall z. z IN s ==> ~(f z = Cx (&0)))
    ==> (\z. inv (f z)) analytic_on s
proof
  let f be real^2->real^2;
  let s be real^2->bool;
  assume f analytic_on s /\ (forall z. z IN s ==> ~(f z = Cx (&0))) [hyp];
  f analytic_on s [part] by MESON_TAC, hyp;
  forall z. z IN s ==> ~(f z = Cx (&0)) [part2] by MESON_TAC, hyp;
  now [sufficient2]
    let z be real^2;
    thus z IN s
    ==> (exists e. &0 < e /\ (\z. inv (f z)) holomorphic_on ball (z,e))
    proof
      assume z IN s [hyp2];
      now [sufficient6]
        let d be real;
        assume &0 < d [hyp3];
        assume f holomorphic_on ball (z,d) [hyp4];
        thus exists e. &0 < e /\ (\z. inv (f z)) holomorphic_on ball (z,e)
        proof
          exists e. &0 < e /\ (forall y. dist (z,y) < e ==> ~(f y = Cx (&0))) [first]
          proof
            exists s. f continuous_on s /\ open s /\ z IN s /\ ~(f z = Cx (&0)) [sufficient7]
            proof
              take ball (z,d);
            qed by ASM_SIMP_TAC [HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; CENTRE_IN_BALL; OPEN_BALL], part2, hyp2, hyp3, hyp4;
          qed by MATCH_MP_TAC CONTINUOUS_ON_OPEN_AVOID, sufficient7;
          (exists e. &0 < e /\ (forall y. dist (z,y) < e ==> ~(f y = Cx (&0))))
          ==> (exists e. &0 < e /\ (\z. inv (f z)) holomorphic_on ball (z,e)) [second]
          proof
            now [sufficient9]
              let e be real;
              assume &0 < e [hyp5];
              assume forall y. y IN ball (z,e) ==> ~(f y = Cx (&0)) [hyp6];
              thus exists e. &0 < e /\ (\z. inv (f z)) holomorphic_on ball (z,e)
              proof
                take min d e;
                f holomorphic_on ball (z,min d e) /\
                (forall z'. z' IN ball (z,min d e) ==> ~(f z' = Cx (&0))) [sufficient11] by (ASM_SIMP_TAC [BALL_MIN_INTER; IN_INTER] THEN ASM_MESON_TAC [HOLOMORPHIC_ON_SUBSET; INTER_SUBSET]), part, part2, hyp2, hyp3, hyp4, hyp5, hyp6;
                (\z. inv (f z)) holomorphic_on ball (z,min d e) [sufficient10] by MATCH_MP_TAC HOLOMORPHIC_ON_INV, sufficient11;
              qed by ASM_REWRITE_TAC [REAL_LT_MIN], part, part2, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient10;
            end;
            (exists e. &0 < e /\ (forall y. y IN ball (z,e) ==> ~(f y = Cx (&0))))
            ==> (exists e. &0 < e /\ (\z. inv (f z)) holomorphic_on ball (z,e)) [sufficient8] by DISCH_THEN (X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC), part, part2, hyp2, hyp3, hyp4, sufficient9;
          qed by REWRITE_TAC [GSYM IN_BALL], sufficient8;
        qed by SUBGOAL_THEN
          `?e. &0 < e /\ !y:complex. dist(z,y) < e ==> ~(f y = Cx(&0))`
          MP_TAC, part, part2, hyp2, hyp3, hyp4, first, second;
      end;
      (exists e. &0 < e /\ f holomorphic_on ball (z,e))
      ==> (exists e. &0 < e /\ (\z. inv (f z)) holomorphic_on ball (z,e)) [sufficient5] by DISCH_THEN (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC), part, part2, hyp2, sufficient6;
      (z IN s ==> (exists e. &0 < e /\ f holomorphic_on ball (z,e)))
      ==> (exists e. &0 < e /\ (\z. inv (f z)) holomorphic_on ball (z,e)) [sufficient4] by ASM_REWRITE_TAC [], part, part2, hyp2, sufficient5;
      (forall x.
           x IN s ==> (exists e. &0 < e /\ f holomorphic_on ball (x,e)))
      ==> (exists e. &0 < e /\ (\z. inv (f z)) holomorphic_on ball (z,e)) [sufficient3] by DISCH_THEN ((o) MP_TAC (SPEC `z:complex`)), part, part2, hyp2, sufficient4;
    qed by FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [analytic_on])), part, part2, hyp2, sufficient3;
  end;
  forall x.
      x IN s
      ==> (exists e. &0 < e /\ (\z. inv (f z)) holomorphic_on ball (x,e)) [sufficient] by X_GEN_TAC `z:complex`, part, part2, sufficient2;
qed by REWRITE_TAC [analytic_on], sufficient;
|miz}));;

let ANALYTIC_ON_DIV = Miz3_inline.prove
 (`!f g s.
        f analytic_on s /\ g analytic_on s /\
        (!z. z IN s ==> ~(g z = Cx(&0)))
        ==> (\z. f z / g z) analytic_on s`,
  ("@binding:Multivariate/canal.ml:1983:4:ANALYTIC_ON_DIV:0", {miz|forall f g s.
    f analytic_on s /\
    g analytic_on s /\
    (forall z. z IN s ==> ~(g z = Cx (&0)))
    ==> (\z. f z / g z) analytic_on s by SIMP_TAC [complex_div; ANALYTIC_ON_MUL; ANALYTIC_ON_INV];
|miz}));;

let ANALYTIC_ON_POW = Miz3_inline.prove
 (`!f s n. f analytic_on s ==> (\z. (f z) pow n) analytic_on s`,
  ("@binding:Multivariate/canal.ml:1990:4:ANALYTIC_ON_POW:0", {miz|forall f s n. f analytic_on s ==> (\z. f z pow n) analytic_on s
proof
  forall f s.
      f analytic_on s ==> (forall n. (\z. f z pow n) analytic_on s) [sufficient]
  proof
    let f be real^2->real^2;
    let s be real^2->bool;
    assume f analytic_on s [hyp];
    (\z. f z pow 0) analytic_on s [base] by (REWRITE_TAC [complex_pow] THEN ASM_SIMP_TAC [ANALYTIC_ON_CONST; ANALYTIC_ON_MUL]), hyp;
    now [step]
      let n be num;
      assume (\z. f z pow n) analytic_on s [hyp2];
      thus (\z. f z pow SUC n) analytic_on s by (REWRITE_TAC [complex_pow] THEN ASM_SIMP_TAC [ANALYTIC_ON_CONST; ANALYTIC_ON_MUL]), hyp, hyp2;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let ANALYTIC_ON_VSUM = Miz3_inline.prove
 (`!f s k. FINITE k /\ (!a. a IN k ==> (f a) analytic_on s)
           ==> (\x. vsum k (\a. f a x)) analytic_on s`,
  ("@binding:Multivariate/canal.ml:1996:4:ANALYTIC_ON_VSUM:0", {miz|!(f:?1675697->real^2->real^2) s k. (FINITE k /\ (forall a. a IN k ==> f a analytic_on s)
==> (\x. vsum k (\a. f a x)) analytic_on s)
proof
  let f be ?1675697->real^2->real^2;
  let s be real^2->bool;
  forall x k.
      ((forall a. a IN k ==> f a analytic_on s)
       ==> (\x. vsum k (\a. f a x)) analytic_on s) /\
      ~(x IN k) /\
      FINITE k
      ==> (forall a. a = x \/ a IN k ==> f a analytic_on s)
      ==> (\x'. f x x' + vsum k (\a. f a x')) analytic_on s [sufficient4]
  proof
    let x be ?1675697;
    let k be ?1675697->bool;
    assume ((forall a. a IN k ==> f a analytic_on s)
     ==> (\x. vsum k (\a. f a x)) analytic_on s) /\
    ~(x IN k) /\
    FINITE k [hyp];
    assume forall a. a = x \/ a IN k ==> f a analytic_on s [hyp2];
    (\x'. f x x') analytic_on s /\ (\x. vsum k (\a. f a x)) analytic_on s [sufficient5] by ASM_SIMP_TAC [ETA_AX], hyp, hyp2;
  qed by MATCH_MP_TAC ANALYTIC_ON_ADD, sufficient5;
  ((forall a. a IN {} ==> f a analytic_on s)
   ==> (\x. vec 0) analytic_on s) /\
  (forall x k.
       ((forall a. a IN k ==> f a analytic_on s)
        ==> (\x. vsum k (\a. f a x)) analytic_on s) /\
       ~(x IN k) /\
       FINITE k
       ==> (forall a. a IN x INSERT k ==> f a analytic_on s)
       ==> (\x'. f x x' + vsum k (\a. f a x')) analytic_on s) [sufficient3] by SIMP_TAC [ANALYTIC_ON_CONST; IN_INSERT; NOT_IN_EMPTY], sufficient4;
  ((forall a. a IN {} ==> f a analytic_on s)
   ==> (\x. vsum {} (\a. f a x)) analytic_on s) /\
  (forall x k.
       ((forall a. a IN k ==> f a analytic_on s)
        ==> (\x. vsum k (\a. f a x)) analytic_on s) /\
       ~(x IN k) /\
       FINITE k
       ==> (forall a. a IN x INSERT k ==> f a analytic_on s)
       ==> (\x'. vsum (x INSERT k) (\a. f a x')) analytic_on s) [sufficient2] by SIMP_TAC [VSUM_CLAUSES], sufficient3;
  forall k.
      FINITE k
      ==> (forall a. a IN k ==> f a analytic_on s)
      ==> (\x. vsum k (\a. f a x)) analytic_on s [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The case of analyticity at a point.                                       *)
(* ------------------------------------------------------------------------- *)

let ANALYTIC_AT_BALL = Miz3_inline.prove
 (`!f z. f analytic_on {z} <=> ?e. &0<e /\ f holomorphic_on ball (z,e)`,
  ("@binding:Multivariate/canal.ml:2009:4:ANALYTIC_AT_BALL:0", {miz|forall f z.
    f analytic_on {z} <=>
    (exists e. &0 < e /\ f holomorphic_on ball (z,e)) by (REWRITE_TAC [analytic_on; IN_SING] THEN MESON_TAC []);
|miz}));;

let ANALYTIC_AT = Miz3_inline.prove
 (`!f z. f analytic_on {z} <=> ?s. open s /\ z IN s /\ f holomorphic_on s`,
  ("@binding:Multivariate/canal.ml:2013:4:ANALYTIC_AT:0", {miz|forall f z.
    f analytic_on {z} <=>
    (exists s. open s /\ z IN s /\ f holomorphic_on s) by REWRITE_TAC [ANALYTIC_ON_HOLOMORPHIC; SING_SUBSET];
|miz}));;

let ANALYTIC_ON_ANALYTIC_AT = Miz3_inline.prove
 (`!f s. f analytic_on s <=> !z. z IN s ==> f analytic_on {z}`,
  ("@binding:Multivariate/canal.ml:2017:4:ANALYTIC_ON_ANALYTIC_AT:0", {miz|forall f s.
    f analytic_on s <=> (forall z. z IN s ==> f analytic_on {z}) by REWRITE_TAC [ANALYTIC_AT_BALL; analytic_on];
|miz}));;

let ANALYTIC_AT_TWO = Miz3_inline.prove
 (`!f g z. f analytic_on {z} /\ g analytic_on {z} <=>
    ?s. open s /\ z IN s /\ f holomorphic_on s /\ g holomorphic_on s`,
  ("@binding:Multivariate/canal.ml:2021:4:ANALYTIC_AT_TWO:0", {miz|forall f g z.
    f analytic_on {z} /\ g analytic_on {z} <=>
    (exists s.
         open s /\ z IN s /\ f holomorphic_on s /\ g holomorphic_on s) by (REWRITE_TAC [ANALYTIC_AT] THEN MESON_TAC [HOLOMORPHIC_ON_SUBSET; OPEN_INTER; INTER_SUBSET; IN_INTER]);
|miz}));;

let ANALYTIC_AT_ADD = Miz3_inline.prove
 (`!f g z. f analytic_on {z} /\ g analytic_on {z}
     ==> (\w. f w + g w) analytic_on {z}`,
  ("@binding:Multivariate/canal.ml:2027:4:ANALYTIC_AT_ADD:0", {miz|forall f g z.
    f analytic_on {z} /\ g analytic_on {z}
    ==> (\w. f w + g w) analytic_on {z}
proof
  forall f g z.
      (exists s.
           open s /\ z IN s /\ f holomorphic_on s /\ g holomorphic_on s)
      ==> (\w. f w + g w) analytic_on {z} [sufficient] by (REWRITE_TAC [ANALYTIC_AT] THEN MESON_TAC [HOLOMORPHIC_ON_ADD]);
qed by REWRITE_TAC [ANALYTIC_AT_TWO], sufficient;
|miz}));;

let ANALYTIC_AT_SUB = Miz3_inline.prove
 (`!f g z. f analytic_on {z} /\ g analytic_on {z}
     ==> (\w. f w - g w) analytic_on {z}`,
  ("@binding:Multivariate/canal.ml:2033:4:ANALYTIC_AT_SUB:0", {miz|forall f g z.
    f analytic_on {z} /\ g analytic_on {z}
    ==> (\w. f w - g w) analytic_on {z}
proof
  forall f g z.
      (exists s.
           open s /\ z IN s /\ f holomorphic_on s /\ g holomorphic_on s)
      ==> (\w. f w - g w) analytic_on {z} [sufficient] by (REWRITE_TAC [ANALYTIC_AT] THEN MESON_TAC [HOLOMORPHIC_ON_SUB]);
qed by REWRITE_TAC [ANALYTIC_AT_TWO], sufficient;
|miz}));;

let ANALYTIC_AT_MUL = Miz3_inline.prove
 (`!f g z. f analytic_on {z} /\ g analytic_on {z}

     ==> (\w. f w * g w) analytic_on {z}`,
  ("@binding:Multivariate/canal.ml:2039:4:ANALYTIC_AT_MUL:0", {miz|forall f g z.
    f analytic_on {z} /\ g analytic_on {z}
    ==> (\w. f w * g w) analytic_on {z}
proof
  forall f g z.
      (exists s.
           open s /\ z IN s /\ f holomorphic_on s /\ g holomorphic_on s)
      ==> (\w. f w * g w) analytic_on {z} [sufficient] by (REWRITE_TAC [ANALYTIC_AT] THEN MESON_TAC [HOLOMORPHIC_ON_MUL]);
qed by REWRITE_TAC [ANALYTIC_AT_TWO], sufficient;
|miz}));;

let ANALYTIC_AT_POW = Miz3_inline.prove
 (`!f n z. f analytic_on {z}
     ==> (\w. f w pow n) analytic_on {z}`,
  ("@binding:Multivariate/canal.ml:2046:4:ANALYTIC_AT_POW:0", {miz|forall f n z. f analytic_on {z} ==> (\w. f w pow n) analytic_on {z} by (REWRITE_TAC [ANALYTIC_AT] THEN MESON_TAC [HOLOMORPHIC_ON_POW]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Combining theorems for derivative with analytic_at {z} hypotheses.        *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_DERIVATIVE_ADD_AT = Miz3_inline.prove
 (`!f g z. f analytic_on {z} /\ g analytic_on {z}
     ==> complex_derivative (\w. f w + g w) z =
           complex_derivative f z + complex_derivative g z`,
  ("@binding:Multivariate/canal.ml:2055:4:COMPLEX_DERIVATIVE_ADD_AT:0", {miz|forall f g z.
    f analytic_on {z} /\ g analytic_on {z}
    ==> complex_derivative (\w. f w + g w) z =
        complex_derivative f z + complex_derivative g z
proof
  now [sufficient2]
    let s be real^2->bool;
    let f g be real^2->real^2;
    let z be real^2;
    assume open s [hyp];
    assume z IN s [hyp2];
    assume f holomorphic_on s [hyp3];
    assume g holomorphic_on s [hyp4];
    thus complex_derivative (\w. f w + g w) z =
    complex_derivative f z + complex_derivative g z
    proof
      f complex_differentiable at z /\ g complex_differentiable at z [sufficient3] by ASM_MESON_TAC [HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT], hyp, hyp2, hyp3, hyp4;
    qed by MATCH_MP_TAC COMPLEX_DERIVATIVE_ADD, sufficient3;
  end;
  forall f g z.
      (exists s.
           open s /\ z IN s /\ f holomorphic_on s /\ g holomorphic_on s)
      ==> complex_derivative (\w. f w + g w) z =
          complex_derivative f z + complex_derivative g z [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by REWRITE_TAC [ANALYTIC_AT_TWO], sufficient;
|miz}));;

let COMPLEX_DERIVATIVE_SUB_AT = Miz3_inline.prove
 (`!f g z. f analytic_on {z} /\ g analytic_on {z}
     ==> complex_derivative (\w. f w - g w) z =
           complex_derivative f z - complex_derivative g z`,
  ("@binding:Multivariate/canal.ml:2063:4:COMPLEX_DERIVATIVE_SUB_AT:0", {miz|forall f g z.
    f analytic_on {z} /\ g analytic_on {z}
    ==> complex_derivative (\w. f w - g w) z =
        complex_derivative f z - complex_derivative g z
proof
  now [sufficient2]
    let s be real^2->bool;
    let f g be real^2->real^2;
    let z be real^2;
    assume open s [hyp];
    assume z IN s [hyp2];
    assume f holomorphic_on s [hyp3];
    assume g holomorphic_on s [hyp4];
    thus complex_derivative (\w. f w - g w) z =
    complex_derivative f z - complex_derivative g z
    proof
      f complex_differentiable at z /\ g complex_differentiable at z [sufficient3] by ASM_MESON_TAC [HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT], hyp, hyp2, hyp3, hyp4;
    qed by MATCH_MP_TAC COMPLEX_DERIVATIVE_SUB, sufficient3;
  end;
  forall f g z.
      (exists s.
           open s /\ z IN s /\ f holomorphic_on s /\ g holomorphic_on s)
      ==> complex_derivative (\w. f w - g w) z =
          complex_derivative f z - complex_derivative g z [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by REWRITE_TAC [ANALYTIC_AT_TWO], sufficient;
|miz}));;

let COMPLEX_DERIVATIVE_MUL_AT = Miz3_inline.prove
 (`!f g z. f analytic_on {z} /\ g analytic_on {z}
     ==> complex_derivative (\w. f w * g w) z =
           f z * complex_derivative g z + complex_derivative f z * g z`,
  ("@binding:Multivariate/canal.ml:2071:4:COMPLEX_DERIVATIVE_MUL_AT:0", {miz|forall f g z.
    f analytic_on {z} /\ g analytic_on {z}
    ==> complex_derivative (\w. f w * g w) z =
        f z * complex_derivative g z + complex_derivative f z * g z
proof
  now [sufficient2]
    let s be real^2->bool;
    let f g be real^2->real^2;
    let z be real^2;
    assume open s [hyp];
    assume z IN s [hyp2];
    assume f holomorphic_on s [hyp3];
    assume g holomorphic_on s [hyp4];
    thus complex_derivative (\w. f w * g w) z =
    f z * complex_derivative g z + complex_derivative f z * g z
    proof
      f complex_differentiable at z /\ g complex_differentiable at z [sufficient3] by ASM_MESON_TAC [HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT], hyp, hyp2, hyp3, hyp4;
    qed by MATCH_MP_TAC COMPLEX_DERIVATIVE_MUL, sufficient3;
  end;
  forall f g z.
      (exists s.
           open s /\ z IN s /\ f holomorphic_on s /\ g holomorphic_on s)
      ==> complex_derivative (\w. f w * g w) z =
          f z * complex_derivative g z + complex_derivative f z * g z [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by REWRITE_TAC [ANALYTIC_AT_TWO], sufficient;
|miz}));;

let COMPLEX_DERIVATIVE_LMUL_AT = Miz3_inline.prove
 (`!f c z. f analytic_on {z}
    ==> complex_derivative (\w. c * f w) z = c * complex_derivative f z`,
  ("@binding:Multivariate/canal.ml:2079:4:COMPLEX_DERIVATIVE_LMUL_AT:0", {miz|forall f c z.
    f analytic_on {z}
    ==> complex_derivative (\w. c * f w) z = c * complex_derivative f z by (REWRITE_TAC [ANALYTIC_AT] THEN MESON_TAC [HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; COMPLEX_DERIVATIVE_LMUL]);
|miz}));;

let COMPLEX_DERIVATIVE_RMUL_AT = Miz3_inline.prove
 (`!f c z. f analytic_on {z}
    ==> complex_derivative (\w. f w * c) z = complex_derivative f z * c`,
  ("@binding:Multivariate/canal.ml:2085:4:COMPLEX_DERIVATIVE_RMUL_AT:0", {miz|forall f c z.
    f analytic_on {z}
    ==> complex_derivative (\w. f w * c) z = complex_derivative f z * c by (REWRITE_TAC [ANALYTIC_AT] THEN MESON_TAC [HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; COMPLEX_DERIVATIVE_RMUL]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A composition lemma for functions of mixed type.                          *)
(* ------------------------------------------------------------------------- *)

let HAS_VECTOR_DERIVATIVE_REAL_COMPLEX = Miz3_inline.prove
 (`(f has_complex_derivative f') (at(Cx(drop a)))
   ==> ((\x. f(Cx(drop x))) has_vector_derivative f') (at a)`,
  ("@binding:Multivariate/canal.ml:2095:4:HAS_VECTOR_DERIVATIVE_REAL_COMPLEX:0", {miz|parameter f be real^2->real^2;
parameter f' be real^2;
parameter a be real^1;
(f has_complex_derivative f') (at (Cx (drop a)))
==> ((\x. f (Cx (drop x))) has_vector_derivative f') (at a)
proof
  linear (\x. Cx (drop x)) [sufficient6] by REWRITE_TAC [linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL];
  ((\x. Cx (drop x)) has_derivative (\x. Cx (drop x))) (at a) [sufficient5] by MATCH_MP_TAC HAS_DERIVATIVE_LINEAR, sufficient6;
  (((\x. Cx (drop x)) has_derivative (\x. Cx (drop x))) (at a)
   ==> (f has_derivative (\x. f' * x)) (at (Cx (drop a)))
   ==> ((\x. f (Cx (drop x))) has_derivative (\x. f' * Cx (drop x)))
       (at a))
  ==> (f has_derivative (\x. f' * x)) (at (Cx (drop a)))
  ==> ((\x. f (Cx (drop x))) has_derivative (\x. f' * Cx (drop x)))
      (at a) [sufficient4] by DISCH_THEN MATCH_MP_TAC, sufficient5;
  (((\x. Cx (drop x)) has_derivative (\x. Cx (drop x))) (at a) /\
   (f has_derivative (\x. f' * x)) (at ((\x. Cx (drop x)) a))
   ==> (f o (\x. Cx (drop x)) has_derivative
        (\x. f' * x) o (\x. Cx (drop x)))
       (at a))
  ==> (f has_derivative (\x. f' * x)) (at (Cx (drop a)))
  ==> ((\x. f (Cx (drop x))) has_derivative (\x. Cx (drop x) * f'))
      (at a) [sufficient3] by REWRITE_TAC [o_DEF; COMPLEX_MUL_SYM; IMP_CONJ], sufficient4;
  (f has_derivative (\x. f' * x)) (at (Cx (drop a)))
  ==> ((\x. f (Cx (drop x))) has_derivative (\x. Cx (drop x) * f'))
      (at a) [sufficient2] by MP_TAC
    (ISPECL
       [`\x. Cx(drop x)`;
       `f:complex->complex`;
       `\x. Cx(drop x)`;
       `\x:complex. f' * x`;
       `a:real^1`] DIFF_CHAIN_AT), sufficient3;
  (f has_derivative (\x. f' * x)) (at (Cx (drop a)))
  ==> ((\x. f (Cx (drop x))) has_derivative (\x. drop x % f')) (at a) [sufficient] by REWRITE_TAC [COMPLEX_CMUL], sufficient2;
qed by REWRITE_TAC [has_complex_derivative; has_vector_derivative], sufficient;
|miz}));;

let DIFFERENTIABLE_REAL_COMPLEX = Miz3_inline.prove
 (`!f a. f complex_differentiable at (Cx(drop a))
         ==> (\x. f(Cx(drop x))) differentiable at a`,
  ("@binding:Multivariate/canal.ml:2106:4:DIFFERENTIABLE_REAL_COMPLEX:0", {miz|forall f a.
    f complex_differentiable at (Cx (drop a))
    ==> (\x. f (Cx (drop x))) differentiable at a
proof
  now [sufficient2]
    let f' be real^2;
    let f be real^2->real^2;
    let a be real^1;
    assume (f has_complex_derivative f') (at (Cx (drop a))) [hyp];
    thus ((\x. f (Cx (drop x))) has_vector_derivative
     vector_derivative (\x. f (Cx (drop x))) (at a))
    (at a) by (REWRITE_TAC [vector_derivative] THEN ASM_MESON_TAC [HAS_VECTOR_DERIVATIVE_REAL_COMPLEX]), hyp;
  end;
  forall f a.
      (exists f'. (f has_complex_derivative f') (at (Cx (drop a))))
      ==> ((\x. f (Cx (drop x))) has_vector_derivative
           vector_derivative (\x. f (Cx (drop x))) (at a))
          (at a) [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by REWRITE_TAC [complex_differentiable; VECTOR_DERIVATIVE_WORKS], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Complex differentiation of sequences and series.                          *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_SEQUENCE = Miz3_inline.prove
 (`!s f f' g'.
         convex s /\
         (!n x. x IN s
                ==> (f n has_complex_derivative f' n x) (at x within s)) /\
         (!e. &0 < e
              ==> ?N. !n x. n >= N /\ x IN s ==> norm (f' n x - g' x) <= e) /\
         (?x l. x IN s /\ ((\n. f n x) --> l) sequentially)
         ==> ?g. !x. x IN s
                     ==> ((\n. f n x) --> g x) sequentially /\
                         (g has_complex_derivative g' x) (at x within s)`,
  ("@binding:Multivariate/canal.ml:2117:4:HAS_COMPLEX_DERIVATIVE_SEQUENCE:0", {miz|forall s f f' g'.
    convex s /\
    (forall n x.
         x IN s ==> (f n has_complex_derivative f' n x) (at x within s)) /\
    (forall e.
         &0 < e
         ==> (exists N.
                  forall n x.
                      n >= N /\ x IN s ==> norm (f' n x - g' x) <= e)) /\
    (exists x l. x IN s /\ ((\n. f n x) --> l) sequentially)
    ==> (exists g.
             forall x.
                 x IN s
                 ==> ((\n. f n x) --> g x) sequentially /\
                     (g has_complex_derivative g' x) (at x within s))
proof
  now [sufficient2]
    let l x be real^2;
    let f' f be num->real^2->real^2;
    let g' be real^2->real^2;
    let s be real^2->bool;
    assume convex s [hyp];
    assume forall n x.
        x IN s ==> (f n has_derivative (\x'. f' n x * x')) (at x within s) [hyp2];
    assume forall e.
        &0 < e
        ==> (exists N.
                 forall n x. n >= N /\ x IN s ==> norm (f' n x - g' x) <= e) [hyp3];
    assume x IN s [hyp4];
    assume ((\n. f n x) --> l) sequentially [hyp5];
    thus exists g.
        forall x.
            x IN s
            ==> ((\n. f n x) --> g x) sequentially /\
                (g has_derivative (\x'. g' x * x')) (at x within s)
    proof
      exists f'.
          convex s /\
          (forall n x.
               x IN s ==> (f n has_derivative f' n x) (at x within s)) /\
          (forall e.
               &0 < e
               ==> (exists N.
                        forall n x h.
                            n >= N /\ x IN s
                            ==> norm (f' n x h - (\x'. g' x * x') h) <=
                                e * norm h)) /\
          (exists x l. x IN s /\ ((\n. f n x) --> l) sequentially) [sufficient3]
      proof
        take \n x h. f' n x * h;
        (forall e.
             &0 < e
             ==> (exists N.
                      forall n x h.
                          n >= N /\ x IN s
                          ==> norm (f' n x * h - g' x * h) <= e * norm h)) /\
        (exists x l. x IN s /\ ((\n. f n x) --> l) sequentially) [sufficient4]
        proof
          thus forall e.
              &0 < e
              ==> (exists N.
                       forall n x h.
                           n >= N /\ x IN s
                           ==> norm (f' n x * h - g' x * h) <= e * norm h) by (REWRITE_TAC [GSYM COMPLEX_SUB_RDISTRIB; COMPLEX_NORM_MUL] THEN ASM_MESON_TAC [REAL_LE_RMUL; NORM_POS_LE]), hyp, hyp2, hyp3, hyp4, hyp5;
          thus exists x l. x IN s /\ ((\n. f n x) --> l) sequentially by ASM_MESON_TAC [], hyp, hyp2, hyp3, hyp4, hyp5;
        end;
      qed by ASM_SIMP_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, sufficient4;
    qed by MATCH_MP_TAC HAS_DERIVATIVE_SEQUENCE, sufficient3;
  end;
  forall s f f' g'.
      convex s /\
      (forall n x.
           x IN s
           ==> (f n has_derivative (\x'. f' n x * x')) (at x within s)) /\
      (forall e.
           &0 < e
           ==> (exists N.
                    forall n x.
                        n >= N /\ x IN s ==> norm (f' n x - g' x) <= e)) /\
      (exists x l. x IN s /\ ((\n. f n x) --> l) sequentially)
      ==> (exists g.
               forall x.
                   x IN s
                   ==> ((\n. f n x) --> g x) sequentially /\
                       (g has_derivative (\x'. g' x * x'))
                       (at x within s)) [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by REWRITE_TAC [has_complex_derivative], sufficient;
|miz}));;

let HAS_COMPLEX_DERIVATIVE_SERIES = Miz3_inline.prove
 (`!s f f' g' k.
         convex s /\
         (!n x. x IN s
                ==> (f n has_complex_derivative f' n x) (at x within s)) /\
         (!e. &0 < e
              ==> ?N. !n x. n >= N /\ x IN s
                            ==> norm(vsum (k INTER (0..n)) (\i. f' i x) - g' x)
                                    <= e) /\
         (?x l. x IN s /\ ((\n. f n x) sums l) k)
         ==> ?g. !x. x IN s
                     ==> ((\n. f n x) sums g x) k /\
                         (g has_complex_derivative g' x) (at x within s)`,
  ("@binding:Multivariate/canal.ml:2135:4:HAS_COMPLEX_DERIVATIVE_SERIES:0", {miz|!s f f' g' k. (convex s /\
(forall n x.
     x IN s ==> (f n has_complex_derivative f' n x) (at x within s)) /\
(forall e.
     &0 < e
     ==> (exists N.
              forall n x.
                  n >= N /\ x IN s
                  ==> norm (vsum (k INTER (0..n)) (\i. f' i x) - g' x) <=
                      e)) /\
(exists x l. x IN s /\ ((\n. f n x) sums l) k)
==> (exists g.
         forall x.
             x IN s
             ==> ((\n. f n x) sums g x) k /\
                 (g has_complex_derivative g' x) (at x within s)))
proof
  now [sufficient2]
    let l x be real^2;
    let f' f be num->real^2->real^2;
    let k be num->bool;
    let g' be real^2->real^2;
    let s be real^2->bool;
    assume convex s [hyp];
    assume forall n x.
        x IN s ==> (f n has_derivative (\x'. f' n x * x')) (at x within s) [hyp2];
    assume forall e.
        &0 < e
        ==> (exists N.
                 forall n x.
                     n >= N /\ x IN s
                     ==> norm (vsum (k INTER (0..n)) (\i. f' i x) - g' x) <=
                         e) [hyp3];
    assume x IN s [hyp4];
    assume ((\n. f n x) sums l) k [hyp5];
    thus exists g.
        forall x.
            x IN s
            ==> ((\n. f n x) sums g x) k /\
                (g has_derivative (\x'. g' x * x')) (at x within s)
    proof
      exists f'.
          convex s /\
          (forall n x.
               x IN s ==> (f n has_derivative f' n x) (at x within s)) /\
          (forall e.
               &0 < e
               ==> (exists N.
                        forall n x h.
                            n >= N /\ x IN s
                            ==> norm
                                (vsum (k INTER (0..n)) (\i. f' i x h) -
                                 (\x'. g' x * x') h) <=
                                e * norm h)) /\
          (exists x l. x IN s /\ ((\n. f n x) sums l) k) [sufficient3]
      proof
        take \n x h. f' n x * h;
        (forall e.
             &0 < e
             ==> (exists N.
                      forall n x h.
                          n >= N /\ x IN s
                          ==> norm
                              (vsum (k INTER (0..n)) (\x'. f' x' x * h) -
                               g' x * h) <=
                              e * norm h)) /\
        (exists x l. x IN s /\ ((\n. f n x) sums l) k) [sufficient4]
        proof
          thus forall e.
              &0 < e
              ==> (exists N.
                       forall n x h.
                           n >= N /\ x IN s
                           ==> norm
                               (vsum (k INTER (0..n)) (\x'. f' x' x * h) -
                                g' x * h) <=
                               e * norm h)
          proof
            forall e.
                &0 < e
                ==> (exists N.
                         forall n x h.
                             n >= N /\ x IN s
                             ==> (norm :real^2->real)
                                 (vsum (k INTER (0..n)) (\x'. f' x' x) - g' x) *
                                 (norm :real^2->real) h <=
                                 e * (norm :real^2->real) h) [sufficient5] by ASM_MESON_TAC [REAL_LE_RMUL; NORM_POS_LE], hyp, hyp2, hyp3, hyp4, hyp5;
          qed by SIMP_TAC
            [GSYM COMPLEX_SUB_RDISTRIB;
            VSUM_COMPLEX_RMUL;
            FINITE_NUMSEG;
            FINITE_INTER;
            COMPLEX_NORM_MUL], hyp, hyp2, hyp3, hyp4, hyp5, sufficient5;
          thus exists x l. x IN s /\ ((\n. f n x) sums l) k by ASM_MESON_TAC [], hyp, hyp2, hyp3, hyp4, hyp5;
        end;
      qed by ASM_SIMP_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, sufficient4;
    qed by MATCH_MP_TAC HAS_DERIVATIVE_SERIES, sufficient3;
  end;
  forall s f f' g' k.
      convex s /\
      (forall n x.
           x IN s
           ==> (f n has_derivative (\x'. f' n x * x')) (at x within s)) /\
      (forall e.
           &0 < e
           ==> (exists N.
                    forall n x.
                        n >= N /\ x IN s
                        ==> norm
                            (vsum (k INTER (0..n)) (\i. f' i x) - g' x) <=
                            e)) /\
      (exists x l. x IN s /\ ((\n. f n x) sums l) k)
      ==> (exists g.
               forall x.
                   x IN s
                   ==> ((\n. f n x) sums g x) k /\
                       (g has_derivative (\x'. g' x * x'))
                       (at x within s)) [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by REWRITE_TAC [has_complex_derivative], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Bound theorem.                                                            *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_DIFFERENTIABLE_BOUND = Miz3_inline.prove
 (`!f f' s B.
        convex s /\
        (!x. x IN s ==> (f has_complex_derivative f'(x)) (at x within s) /\
                        norm(f' x) <= B)
        ==> !x y. x IN s /\ y IN s ==> norm(f x - f y) <= B * norm(x - y)`,
  ("@binding:Multivariate/canal.ml:2160:4:COMPLEX_DIFFERENTIABLE_BOUND:0", {miz|forall f f' s B.
    convex s /\
    (forall x.
         x IN s
         ==> (f has_complex_derivative f' x) (at x within s) /\
             norm (f' x) <= B)
    ==> (forall x y.
             x IN s /\ y IN s ==> norm (f x - f y) <= B * norm (x - y))
proof
  let f f' be real^2->real^2;
  let s be real^2->bool;
  let B be real;
  convex s /\
  (forall x.
       x IN s
       ==> (f has_derivative (\x'. f' x * x')) (at x within s) /\
           norm (f' x) <= B)
  ==> (forall x y.
           x IN s /\ y IN s ==> norm (f x - f y) <= B * norm (x - y)) [sufficient]
  proof
    assume convex s /\
    (forall x.
         x IN s
         ==> (f has_derivative (\x'. f' x * x')) (at x within s) /\
             norm (f' x) <= B) [hyp];
    exists f'.
        convex s /\
        (forall x. x IN s ==> (f has_derivative f' x) (at x within s)) /\
        (forall x. x IN s ==> onorm (f' x) <= B) [sufficient2]
    proof
      take \x h. f' x * h;
      forall x. x IN s ==> onorm (\h. f' x * h) <= B [sufficient3]
      proof
        let x be real^2;
        assume x IN s [hyp2];
        forall x'. norm (f' x * x') <= B * norm x' [sufficient6]
        proof
          let x' be real^2;
        qed by (REWRITE_TAC [COMPLEX_NORM_MUL] THEN ASM_MESON_TAC [REAL_LE_RMUL; NORM_POS_LE]), hyp, hyp2;
        (forall x'. norm (f' x * x') <= onorm (\h. f' x * h) * norm x') /\
        (forall b.
             (forall x'. norm (f' x * x') <= b * norm x')
             ==> onorm (\h. f' x * h) <= b)
        ==> onorm (\h. f' x * h) <= B [sufficient5] by DISCH_THEN ((o) MATCH_MP_TAC CONJUNCT2), hyp, hyp2, sufficient6;
        (linear (\h. f' x * h)
         ==> (forall x'.
                  norm ((\h. f' x * h) x') <= onorm (\h. f' x * h) * norm x') /\
             (forall b.
                  (forall x'. norm ((\h. f' x * h) x') <= b * norm x')
                  ==> onorm (\h. f' x * h) <= b))
        ==> onorm (\h. f' x * h) <= B [sufficient4] by REWRITE_TAC [LINEAR_COMPLEX_MUL], sufficient5;
      qed by MP_TAC (ISPEC `\h. (f':complex->complex) x * h` ONORM), hyp, hyp2, sufficient4;
    qed by ASM_SIMP_TAC [], hyp, sufficient3;
  qed by MATCH_MP_TAC DIFFERENTIABLE_BOUND, sufficient2;
qed by REWRITE_TAC [has_complex_derivative], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Inverse function theorem for complex derivatives.                         *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_INVERSE_BASIC = Miz3_inline.prove
 (`!f g f' t y.
        (f has_complex_derivative f') (at (g y)) /\
        ~(f' = Cx(&0)) /\
        g continuous at y /\
        open t /\
        y IN t /\
        (!z. z IN t ==> f (g z) = z)
        ==> (g has_complex_derivative inv(f')) (at y)`,
  ("@binding:Multivariate/canal.ml:2180:4:HAS_COMPLEX_DERIVATIVE_INVERSE_BASIC:0", {miz|forall f g f' t y.
    (f has_complex_derivative f') (at (g y)) /\
    ~(f' = Cx (&0)) /\
    g continuous at y /\
    open t /\
    y IN t /\
    (forall z. z IN t ==> f (g z) = z)
    ==> (g has_complex_derivative inv f') (at y)
proof
  forall f g f' t y.
      (f has_derivative (\x. f' * x)) (at (g y)) /\
      ~(f' = Cx (&0)) /\
      g continuous at y /\
      open t /\
      y IN t /\
      (forall z. z IN t ==> f (g z) = z)
      ==> (g has_derivative (\x. inv f' * x)) (at y) [sufficient]
  proof
    let f g be real^2->real^2;
    let f' be real^2;
    let t be real^2->bool;
    let y be real^2;
    assume (f has_derivative (\x. f' * x)) (at (g y)) /\
    ~(f' = Cx (&0)) /\
    g continuous at y /\
    open t /\
    y IN t /\
    (forall z. z IN t ==> f (g z) = z) [hyp];
    ~(f' = Cx (&0)) ==> (forall x. inv f' * f' * x = x) [sufficient5] by CONV_TAC COMPLEX_FIELD, hyp;
    forall x. inv f' * f' * x = x [sufficient4] by MATCH_MP_TAC, sufficient5, hyp;
    (f has_derivative (\x. f' * x)) (at (g y)) /\
    linear (\x. inv f' * x) /\
    (\x. inv f' * x) o (\x. f' * x) = I /\
    g continuous at y /\
    open t /\
    y IN t /\
    (forall z. z IN t ==> f (g z) = z) [sufficient3] by ASM_REWRITE_TAC [LINEAR_COMPLEX_MUL; FUN_EQ_THM; o_THM; I_THM], hyp, sufficient4;
    exists f f'' t.
        (f has_derivative f'') (at (g y)) /\
        linear (\x. inv f' * x) /\
        (\x. inv f' * x) o f'' = I /\
        g continuous at y /\
        open t /\
        y IN t /\
        (forall z. z IN t ==> f (g z) = z) [sufficient2] by MAP_EVERY EXISTS_TAC
      [`f:complex->complex`;
      `\x:complex. f' * x`;
      `t:complex->bool`], hyp, sufficient3;
  qed by MATCH_MP_TAC HAS_DERIVATIVE_INVERSE_BASIC, sufficient2;
qed by REWRITE_TAC [has_complex_derivative], sufficient;
|miz}));;

let HAS_COMPLEX_DERIVATIVE_INVERSE_STRONG = Miz3_inline.prove
 (`!f g f' s x.
         open s /\
         x IN s /\
         f continuous_on s /\
         (!x. x IN s ==> g (f x) = x) /\
         (f has_complex_derivative f') (at x) /\
         ~(f' = Cx(&0))
         ==> (g has_complex_derivative inv(f')) (at (f x))`,
  ("@binding:Multivariate/canal.ml:2196:4:HAS_COMPLEX_DERIVATIVE_INVERSE_STRONG:0", {miz|forall f g f' s x.
    open s /\
    x IN s /\
    f continuous_on s /\
    (forall x. x IN s ==> g (f x) = x) /\
    (f has_complex_derivative f') (at x) /\
    ~(f' = Cx (&0))
    ==> (g has_complex_derivative inv f') (at (f x))
proof
  forall f g f' s x.
      open s /\
      x IN s /\
      f continuous_on s /\
      (forall x. x IN s ==> g (f x) = x) /\
      (f has_derivative (\x. f' * x)) (at x) /\
      ~(f' = Cx (&0))
      ==> (g has_derivative (\x. inv f' * x)) (at (f x)) [sufficient]
  proof
    let f g be real^2->real^2;
    let f' be real^2;
    let s be real^2->bool;
    let x be real^2;
    assume open s /\
    x IN s /\
    f continuous_on s /\
    (forall x. x IN s ==> g (f x) = x) /\
    (f has_derivative (\x. f' * x)) (at x) /\
    ~(f' = Cx (&0)) [hyp];
    ~(f' = Cx (&0)) ==> (forall x. f' * inv f' * x = x) [sufficient6] by CONV_TAC COMPLEX_FIELD, hyp;
    forall x. f' * inv f' * x = x [sufficient5] by MATCH_MP_TAC, sufficient6, hyp;
    (\x. f' * x) o (\x. inv f' * x) = I [sufficient4] by ASM_SIMP_TAC [FUN_EQ_THM; o_THM; I_THM], hyp, sufficient5;
    open s /\
    x IN s /\
    f continuous_on s /\
    (forall x. x IN s ==> g (f x) = x) /\
    (f has_derivative (\x. f' * x)) (at x) /\
    (\x. f' * x) o (\x. inv f' * x) = I [sufficient3] by ASM_REWRITE_TAC [], hyp, sufficient4;
    exists f'' s.
        open s /\
        x IN s /\
        f continuous_on s /\
        (forall x. x IN s ==> g (f x) = x) /\
        (f has_derivative f'') (at x) /\
        f'' o (\x. inv f' * x) = I [sufficient2] by MAP_EVERY EXISTS_TAC
      [`\x:complex. f' * x`; `s:complex->bool`], hyp, sufficient3;
  qed by MATCH_MP_TAC HAS_DERIVATIVE_INVERSE_STRONG, sufficient2;
qed by REWRITE_TAC [has_complex_derivative], sufficient;
|miz}));;

let HAS_COMPLEX_DERIVATIVE_INVERSE_STRONG_X = Miz3_inline.prove
 (`!f g f' s y.
        open s /\ (g y) IN s /\ f continuous_on s /\
        (!x. x IN s ==> (g(f(x)) = x)) /\
        (f has_complex_derivative f') (at (g y)) /\ ~(f' = Cx(&0)) /\
        f(g y) = y
        ==> (g has_complex_derivative inv(f')) (at y)`,
  ("@binding:Multivariate/canal.ml:2211:4:HAS_COMPLEX_DERIVATIVE_INVERSE_STRONG_X:0", {miz|forall f g f' s y.
    open s /\
    g y IN s /\
    f continuous_on s /\
    (forall x. x IN s ==> g (f x) = x) /\
    (f has_complex_derivative f') (at (g y)) /\
    ~(f' = Cx (&0)) /\
    f (g y) = y
    ==> (g has_complex_derivative inv f') (at y)
proof
  forall f g f' s y.
      open s /\
      g y IN s /\
      f continuous_on s /\
      (forall x. x IN s ==> g (f x) = x) /\
      (f has_derivative (\x. f' * x)) (at (g y)) /\
      ~(f' = Cx (&0)) /\
      f (g y) = y
      ==> (g has_derivative (\x. inv f' * x)) (at y) [sufficient]
  proof
    let f g be real^2->real^2;
    let f' be real^2;
    let s be real^2->bool;
    let y be real^2;
    assume open s /\
    g y IN s /\
    f continuous_on s /\
    (forall x. x IN s ==> g (f x) = x) /\
    (f has_derivative (\x. f' * x)) (at (g y)) /\
    ~(f' = Cx (&0)) /\
    f (g y) = y [hyp];
    ~(f' = Cx (&0)) ==> (forall x. f' * inv f' * x = x) [sufficient6] by CONV_TAC COMPLEX_FIELD, hyp;
    forall x. f' * inv f' * x = x [sufficient5] by MATCH_MP_TAC, sufficient6, hyp;
    (\x. f' * x) o (\x. inv f' * x) = I [sufficient4] by ASM_SIMP_TAC [FUN_EQ_THM; o_THM; I_THM], hyp, sufficient5;
    open s /\
    g y IN s /\
    f continuous_on s /\
    (forall x. x IN s ==> g (f x) = x) /\
    (f has_derivative (\x. f' * x)) (at (g y)) /\
    (\x. f' * x) o (\x. inv f' * x) = I /\
    f (g y) = y [sufficient3] by ASM_REWRITE_TAC [], hyp, sufficient4;
    exists f f'' s.
        open s /\
        g y IN s /\
        f continuous_on s /\
        (forall x. x IN s ==> g (f x) = x) /\
        (f has_derivative f'') (at (g y)) /\
        f'' o (\x. inv f' * x) = I /\
        f (g y) = y [sufficient2] by MAP_EVERY EXISTS_TAC
      [`f:complex->complex`;
      `\x:complex. f' * x`;
      `s:complex->bool`], hyp, sufficient3;
  qed by MATCH_MP_TAC HAS_DERIVATIVE_INVERSE_STRONG_X, sufficient2;
qed by REWRITE_TAC [has_complex_derivative], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cauchy-Riemann condition and relation to conformal.                       *)
(* ------------------------------------------------------------------------- *)

let CAUCHY_RIEMANN = Miz3_inline.prove
 (`!f z. f complex_differentiable at z <=>
         f differentiable at z  /\
         (jacobian f (at z))$1$1 = (jacobian f (at z))$2$2 /\
         (jacobian f (at z))$1$2 = --((jacobian f (at z))$2$1)`,
  ("@binding:Multivariate/canal.ml:2228:4:CAUCHY_RIEMANN:0", {miz|forall f z.
    f complex_differentiable at z <=>
    f differentiable at z /\
    jacobian f (at z)$1$1 = jacobian f (at z)$2$2 /\
    jacobian f (at z)$1$2 = --(jacobian f (at z)$2$1)
proof
  let f be real^2->real^2;
  let z be real^2;
  forall f'.
      (f has_derivative f') (at z)
      ==> ((exists f''. f' = (\x. f'' * x)) <=>
           jacobian f (at z)$1$1 = jacobian f (at z)$2$2 /\
           jacobian f (at z)$1$2 = --(jacobian f (at z)$2$1)) [sufficient2]
  proof
    let f' be real^2->real^2;
    assume (f has_derivative f') (at z) [hyp];
    now [sufficient5]
      assume linear f' /\
      ((\y.
            inv (norm (y - netlimit (at z))) %
            (f y - (f (netlimit (at z)) + f' (y - netlimit (at z))))) -->
       vec 0)
      (at z) [hyp2];
      thus (exists f''. f' = (\x. f'' * x)) <=>
      matrix f'$1$1 = matrix f'$2$2 /\ matrix f'$1$2 = --(matrix f'$2$1) by ASM_REWRITE_TAC [COMPLEX_LINEAR], hyp2;
    end;
    (exists f''. f' = (\x. f'' * x)) <=>
    matrix f'$1$1 = matrix f'$2$2 /\ matrix f'$1$2 = --(matrix f'$2$1) [sufficient4] by RULE_ASSUM_TAC (REWRITE_RULE [has_derivative]), hyp, sufficient5;
    (exists f''. f' = (\x. f'' * x)) <=>
    matrix (frechet_derivative f (at z))$1$1 =
    matrix (frechet_derivative f (at z))$2$2 /\
    matrix (frechet_derivative f (at z))$1$2 =
    --(matrix (frechet_derivative f (at z))$2$1) [sufficient3] by FIRST_ASSUM ((o) ((o) SUBST1_TAC SYM) (MATCH_MP FRECHET_DERIVATIVE_AT)), hyp, sufficient4;
  qed by REWRITE_TAC [jacobian], sufficient3;
  (exists f'. (f has_derivative (\x. f' * x)) (at z)) <=>
  (exists f'. (f has_derivative f') (at z)) /\
  jacobian f (at z)$1$1 = jacobian f (at z)$2$2 /\
  jacobian f (at z)$1$2 = --(jacobian f (at z)$2$1) [sufficient] by MATCH_MP_TAC
    (MESON []
       `(!y. (f has_derivative y) (at z)
           ==> ((?x. y = h x) <=> P f))
      ==> ((?x. (f has_derivative (h x)) (at z)) <=>
           (?y. (f has_derivative y) (at z)) /\ P f)`), sufficient2;
qed by SIMP_TAC [complex_differentiable; differentiable; has_complex_derivative], sufficient;
|miz}));;

let COMPLEX_DERIVATIVE_JACOBIAN = Miz3_inline.prove
 (`!f z.
        f complex_differentiable (at z)
        ==> complex_derivative f z =
            complex(jacobian f (at z)$1$1,jacobian f (at z)$2$1)`,
  ("@binding:Multivariate/canal.ml:2245:4:COMPLEX_DERIVATIVE_JACOBIAN:0", {miz|forall f z.
    f complex_differentiable at z
    ==> complex_derivative f z =
        complex (jacobian f (at z)$1$1,jacobian f (at z)$2$1)
proof
  let f be real^2->real^2;
  let z be real^2;
  assume f complex_differentiable at z [hyp];
  now [sufficient5]
    assume f differentiable at z [hyp2];
    assume jacobian f (at z)$1$1 = jacobian f (at z)$2$2 [hyp3];
    assume jacobian f (at z)$1$2 = --(jacobian f (at z)$2$1) [hyp4];
    thus (f has_derivative
     (\x. complex (jacobian f (at z)$1$1,jacobian f (at z)$2$1) * x))
    (at z)
    proof
      forall x.
          jacobian f (at z)$2$2 * x$1 + --(jacobian f (at z)$2$1) * x$2 =
          (complex (jacobian f (at z)$2$2,jacobian f (at z)$2$1) * x)$1 /\
          jacobian f (at z)$2$1 * x$1 + jacobian f (at z)$2$2 * x$2 =
          (complex (jacobian f (at z)$2$2,jacobian f (at z)$2$1) * x)$2 [sufficient10] by (REWRITE_TAC [GSYM RE_DEF; GSYM IM_DEF; IM; RE; complex_mul] THEN REAL_ARITH_TAC), hyp, hyp3, hyp4;
      (\h. jacobian f (at z) ** h) =
      (\x. complex (jacobian f (at z)$1$1,jacobian f (at z)$2$1) * x) [sufficient9] by ASM_SIMP_TAC
        [CART_EQ;
        matrix_vector_mul;
        DIMINDEX_2;
        SUM_2;
        ARITH;
        FORALL_2;
        FUN_EQ_THM;
        LAMBDA_BETA], hyp, hyp3, hyp4, sufficient10;
      (f has_derivative (\h. jacobian f (at z) ** h)) =
      (f has_derivative
       (\x. complex (jacobian f (at z)$1$1,jacobian f (at z)$2$1) * x)) [sufficient8] by AP_TERM_TAC, sufficient9;
      (f has_derivative (\h. jacobian f (at z) ** h)) (at z) <=>
      (f has_derivative
       (\x. complex (jacobian f (at z)$1$1,jacobian f (at z)$2$1) * x))
      (at z) [sufficient7] by AP_THM_TAC, hyp, hyp3, hyp4, sufficient8;
      (f has_derivative (\h. jacobian f (at z) ** h)) (at z)
      ==> (f has_derivative
           (\x. complex (jacobian f (at z)$1$1,jacobian f (at z)$2$1) * x))
          (at z) [sufficient6] by MATCH_MP_TAC EQ_IMP, sufficient7;
    qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [JACOBIAN_WORKS])), hyp, hyp2, hyp3, hyp4, sufficient6;
  end;
  (f has_derivative
   (\x. complex (jacobian f (at z)$1$1,jacobian f (at z)$2$1) * x))
  (at z) [sufficient4] by FIRST_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [CAUCHY_RIEMANN])), hyp, sufficient5;
  (f has_complex_derivative
   complex (jacobian f (at z)$1$1,jacobian f (at z)$2$1))
  (at z) [sufficient3] by REWRITE_TAC [has_complex_derivative], sufficient4;
  (f has_complex_derivative complex_derivative f z) (at z) /\
  (f has_complex_derivative
   complex (jacobian f (at z)$1$1,jacobian f (at z)$2$1))
  (at z) [sufficient2] by ASM_REWRITE_TAC [HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE], hyp, sufficient3;
  exists f' z'.
      (f' has_complex_derivative complex_derivative f z) (at z') /\
      (f' has_complex_derivative
       complex (jacobian f (at z)$1$1,jacobian f (at z)$2$1))
      (at z') [sufficient] by MAP_EVERY EXISTS_TAC
    [`f:complex->complex`; `z:complex`], hyp, sufficient2;
qed by MATCH_MP_TAC COMPLEX_DERIVATIVE_UNIQUE_AT, sufficient;
|miz}));;

let JACOBIAN_COMPLEX_DERIVATIVE = Miz3_inline.prove
 (`!f f' z.
        (f has_complex_derivative f') (at z)
        ==> det(jacobian f (at z)) = norm(f') pow 2`,
  ("@binding:Multivariate/canal.ml:2262:4:JACOBIAN_COMPLEX_DERIVATIVE:0", {miz|forall f f' z.
    (f has_complex_derivative f') (at z)
    ==> det (jacobian f (at z)) = norm f' pow 2
proof
  let f be real^2->real^2;
  let f' z be real^2;
  assume (f has_complex_derivative f') (at z) [hyp];
  f complex_differentiable at z [first] by ASM_MESON_TAC [complex_differentiable], hyp;
  f differentiable at z /\
  jacobian f (at z)$1$1 = jacobian f (at z)$2$2 /\
  jacobian f (at z)$1$2 = --(jacobian f (at z)$2$1)
  ==> det (jacobian f (at z)) = norm f' pow 2 [second]
  proof
    assume f differentiable at z /\
    jacobian f (at z)$1$1 = jacobian f (at z)$2$2 /\
    jacobian f (at z)$1$2 = --(jacobian f (at z)$2$1) [hyp2];
    now [sufficient4]
      assume (f has_derivative (\x. f' * x)) (at z) [hyp3];
      thus norm (matrix (frechet_derivative f (at z))$2) pow 2 = norm f' pow 2
      proof
        (f'$1 * &0 + f'$2 * &1) * (f'$1 * &0 + f'$2 * &1) +
        (f'$1 * &1 + f'$2 * &0) * (f'$1 * &1 + f'$2 * &0) =
        f'$1 * f'$1 + f'$2 * f'$2 [sufficient6] by REAL_ARITH_TAC, hyp3, hyp2;
        norm (matrix (\x. f' * x)$2) pow 2 = norm f' pow 2 [sufficient5] by SIMP_TAC
          [NORM_POW_2;
          DOT_2;
          matrix;
          LAMBDA_BETA;
          DIMINDEX_2;
          ARITH;
          complex;
          complex_mul;
          VECTOR_2;
          IM_DEF;
          RE_DEF;
          BASIS_COMPONENT], hyp3, hyp2, sufficient6;
      qed by FIRST_ASSUM ((o) SUBST1_TAC (MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT)), hyp3, hyp2, sufficient5;
    end;
    norm (matrix (frechet_derivative f (at z))$2) pow 2 = norm f' pow 2 [sufficient3] by RULE_ASSUM_TAC (REWRITE_RULE [has_complex_derivative]), hyp, hyp2, sufficient4;
    norm (jacobian f (at z)$2) pow 2 = norm f' pow 2 [sufficient2] by REWRITE_TAC [jacobian], sufficient3;
  qed by ASM_REWRITE_TAC
    [DET_2;
    GSYM DOT_2;
    GSYM NORM_POW_2;
    REAL_ARITH `y * y - --x * x:real = x * x + y * y`], hyp, hyp2, sufficient2;
  (f complex_differentiable at z
   ==> f differentiable at z /\
       jacobian f (at z)$1$1 = jacobian f (at z)$2$2 /\
       jacobian f (at z)$1$2 = --(jacobian f (at z)$2$1))
  ==> det (jacobian f (at z)) = norm f' pow 2 [sufficient] by ANTS_TAC, hyp, first, second;
qed by MP_TAC
  (fst
     (EQ_IMP_RULE
        (ISPECL [`f:complex->complex`; `z:complex`]
           CAUCHY_RIEMANN))), hyp, sufficient;
|miz}));;

let COMPLEX_DIFFERENTIABLE_EQ_CONFORMAL = Miz3_inline.prove
 (`!f z.
      f complex_differentiable at z /\ ~(complex_derivative f z = Cx(&0)) <=>
      f differentiable at z  /\
      ?a. ~(a = &0) /\ rotation_matrix (a %% jacobian f (at z))`,
  ("@binding:Multivariate/canal.ml:2279:4:COMPLEX_DIFFERENTIABLE_EQ_CONFORMAL:0", {miz|forall f z.
    f complex_differentiable at z /\
    ~(complex_derivative f z = Cx (&0)) <=>
    f differentiable at z /\
    (exists a. ~(a = &0) /\ rotation_matrix (a %% jacobian f (at z)))
proof
  let f be real^2->real^2;
  let z be real^2;
  f complex_differentiable at z /\ ~(complex_derivative f z = Cx (&0))
  ==> f differentiable at z /\
      (exists a. ~(a = &0) /\ rotation_matrix (a %% jacobian f (at z))) [forward]
  proof
    now [sufficient]
      assume f complex_differentiable at z [hyp];
      thus ~(complex_derivative f z = Cx (&0))
      ==> f differentiable at z /\
          (exists a. ~(a = &0) /\ rotation_matrix (a %% jacobian f (at z)))
      proof
        now [sufficient6]
          assume f differentiable at z /\
          jacobian f (at z)$1$1 = jacobian f (at z)$2$2 /\
          jacobian f (at z)$1$2 = --(jacobian f (at z)$2$1) [hyp2];
          thus ~(jacobian f (at z)$1$1 pow 2 + jacobian f (at z)$2$1 pow 2 = &0)
          ==> (exists a.
                   ~(a = &0) /\
                   (a %% jacobian f (at z))$1$1 pow 2 +
                   (a %% jacobian f (at z))$2$1 pow 2 =
                   &1 /\
                   (a %% jacobian f (at z))$1$1 = (a %% jacobian f (at z))$2$2 /\
                   (a %% jacobian f (at z))$1$2 =
                   --((a %% jacobian f (at z))$2$1))
          proof
            ~(jacobian f (at z)$2$2 pow 2 + jacobian f (at z)$2$1 pow 2 = &0)
            ==> (exists a.
                     ~(a = &0) /\
                     (a * jacobian f (at z)$2$2) pow 2 +
                     (a * jacobian f (at z)$2$1) pow 2 =
                     &1 /\
                     a * --(jacobian f (at z)$2$1) = --(a * jacobian f (at z)$2$1)) [sufficient7]
            proof
              assume ~(jacobian f (at z)$2$2 pow 2 + jacobian f (at z)$2$1 pow 2 = &0) [hyp3];
              exists a.
                  ~(a = &0) /\
                  a pow 2 *
                  (jacobian f (at z)$2$2 pow 2 + jacobian f (at z)$2$1 pow 2) =
                  &1 [sufficient8]
              proof
                take inv (sqrt (jacobian f (at z)$2$2 pow 2 + jacobian f (at z)$2$1 pow 2));
                sqrt (jacobian f (at z)$2$2 pow 2 + jacobian f (at z)$2$1 pow 2) pow 2 =
                jacobian f (at z)$2$2 pow 2 + jacobian f (at z)$2$1 pow 2 /\
                ~(jacobian f (at z)$2$2 pow 2 + jacobian f (at z)$2$1 pow 2 = &0) [sufficient9] by ASM_SIMP_TAC [SQRT_POW_2; REAL_LE_ADD; REAL_LE_POW_2], hyp3;
              qed by MATCH_MP_TAC
                (REAL_FIELD
                   `x pow 2 = y /\ ~(y = &0)
                    ==> ~(inv x = &0) /\ inv(x) pow 2 * y = &1`), sufficient9;
            qed by REWRITE_TAC
              [REAL_MUL_RNEG;
              GSYM REAL_ADD_LDISTRIB;
              REAL_ARITH `(a * x:real) pow 2 = a pow 2 * x pow 2`], sufficient8;
          qed by ASM_REWRITE_TAC [MATRIX_CMUL_COMPONENT], hyp2, sufficient7;
        end;
        ~(jacobian f (at z)$1$1 pow 2 + jacobian f (at z)$2$1 pow 2 = &0)
        ==> (exists a.
                 ~(a = &0) /\
                 (a %% jacobian f (at z))$1$1 pow 2 +
                 (a %% jacobian f (at z))$2$1 pow 2 =
                 &1 /\
                 (a %% jacobian f (at z))$1$1 = (a %% jacobian f (at z))$2$2 /\
                 (a %% jacobian f (at z))$1$2 =
                 --((a %% jacobian f (at z))$2$1)) [sufficient5] by RULE_ASSUM_TAC (REWRITE_RULE [CAUCHY_RIEMANN]), hyp, sufficient6;
        ~(Re (jacobian f (at z)$1) pow 2 + Re (jacobian f (at z)$2) pow 2 = &0)
        ==> (exists a. ~(a = &0) /\ rotation_matrix (a %% jacobian f (at z))) [sufficient4] by REWRITE_TAC [RE_DEF; IM_DEF; ROTATION_MATRIX_2], sufficient5;
        ~(complex (jacobian f (at z)$1$1,jacobian f (at z)$2$1) dot
          complex (jacobian f (at z)$1$1,jacobian f (at z)$2$1) =
          &0)
        ==> (exists a. ~(a = &0) /\ rotation_matrix (a %% jacobian f (at z))) [sufficient3] by REWRITE_TAC [DOT_2; GSYM RE_DEF; GSYM IM_DEF; RE; IM; GSYM REAL_POW_2], sufficient4;
        ~(complex (jacobian f (at z)$1$1,jacobian f (at z)$2$1) = Cx (&0))
        ==> (exists a. ~(a = &0) /\ rotation_matrix (a %% jacobian f (at z))) [sufficient2] by REWRITE_TAC [GSYM COMPLEX_VEC_0; GSYM DOT_EQ_0], sufficient3;
      qed by ASM_SIMP_TAC
        [COMPLEX_DIFFERENTIABLE_IMP_DIFFERENTIABLE; COMPLEX_DERIVATIVE_JACOBIAN], hyp, sufficient2;
    end;
  qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient;
  f differentiable at z /\
  (exists a. ~(a = &0) /\ rotation_matrix (a %% jacobian f (at z)))
  ==> f complex_differentiable at z /\
      ~(complex_derivative f z = Cx (&0)) [backward]
  proof
    now [sufficient11]
      assume f differentiable at z [hyp4];
      thus (exists a.
           ~(a = &0) /\
           (a * jacobian f (at z)$1$1) pow 2 +
           (a * jacobian f (at z)$2$1) pow 2 =
           &1 /\
           a * jacobian f (at z)$1$1 = a * jacobian f (at z)$2$2 /\
           a * jacobian f (at z)$1$2 = --(a * jacobian f (at z)$2$1))
      ==> f complex_differentiable at z /\
          ~(complex_derivative f z = Cx (&0))
      proof
        now [sufficient12]
          let a be real;
          assume ~(a = &0) [hyp5];
          thus (a * jacobian f (at z)$1$1) pow 2 + (a * jacobian f (at z)$2$1) pow 2 =
          &1 /\
          a * jacobian f (at z)$1$1 = a * jacobian f (at z)$2$2 /\
          a * jacobian f (at z)$1$2 = --(a * jacobian f (at z)$2$1)
          ==> f complex_differentiable at z /\
              ~(complex_derivative f z = Cx (&0))
          proof
            (a * jacobian f (at z)$1$1) pow 2 + (a * jacobian f (at z)$2$1) pow 2 =
            &1 /\
            jacobian f (at z)$1$1 = jacobian f (at z)$2$2 /\
            jacobian f (at z)$1$2 = --(jacobian f (at z)$2$1)
            ==> f complex_differentiable at z /\
                ~(complex_derivative f z = Cx (&0)) [sufficient13]
            proof
              assume (a * jacobian f (at z)$1$1) pow 2 + (a * jacobian f (at z)$2$1) pow 2 =
              &1 /\
              jacobian f (at z)$1$1 = jacobian f (at z)$2$2 /\
              jacobian f (at z)$1$2 = --(jacobian f (at z)$2$1) [hyp6];
              (a * jacobian f (at z)$1$1) pow 2 + (a * jacobian f (at z)$2$1) pow 2 =
              &1 [part] by MESON_TAC, hyp6;
              jacobian f (at z)$1$1 = jacobian f (at z)$2$2 [part2] by MESON_TAC, hyp6;
              jacobian f (at z)$1$2 = --(jacobian f (at z)$2$1) [part3] by MESON_TAC, hyp6;
              f complex_differentiable at z /\
              (f complex_differentiable at z ==> ~(complex_derivative f z = Cx (&0))) [sufficient14]
              proof
                thus f complex_differentiable at z by ASM_REWRITE_TAC [CAUCHY_RIEMANN], hyp4, part2, part3;
                thus f complex_differentiable at z ==> ~(complex_derivative f z = Cx (&0))
                proof
                  assume f complex_differentiable at z [hyp7];
                  ~(jacobian f (at z)$1$1 pow 2 + jacobian f (at z)$2$1 pow 2 = &0) [fact] by MATCH_MP
                    (REAL_RING
                       `(a * x) pow 2 + (a * y) pow 2 = &1
                                   ==> ~(x pow 2 + y pow 2 = &0)`), part;
                  ~(jacobian f (at z)$1$1 pow 2 + jacobian f (at z)$2$1 pow 2 = &0)
                  ==> ~(Im (jacobian f (at z)$2) pow 2 + Re (jacobian f (at z)$2) pow 2 =
                        &0) [sufficient18] by part2 from ASM_REWRITE_TAC [RE_DEF; IM_DEF];
                  ~(Im (jacobian f (at z)$2) pow 2 + Re (jacobian f (at z)$2) pow 2 = &0) [sufficient17] by MATCH_MP_TAC, sufficient18, fact;
                  ~(complex (jacobian f (at z)$2$2,jacobian f (at z)$2$1) dot
                    complex (jacobian f (at z)$2$2,jacobian f (at z)$2$1) =
                    &0) [sufficient16] by REWRITE_TAC [DOT_2; GSYM RE_DEF; GSYM IM_DEF; RE; IM; GSYM REAL_POW_2], sufficient17;
                  ~(complex (jacobian f (at z)$2$2,jacobian f (at z)$2$1) = Cx (&0)) [sufficient15] by REWRITE_TAC [GSYM COMPLEX_VEC_0; GSYM DOT_EQ_0], sufficient16;
                qed by ASM_SIMP_TAC [COMPLEX_DERIVATIVE_JACOBIAN], hyp4, hyp5, part, part2, part3, hyp7, sufficient15;
              end;
            qed by MATCH_MP_TAC (TAUT `a /\ (a ==> b) ==> a /\ b`), sufficient14;
          qed by ASM_REWRITE_TAC [GSYM REAL_MUL_RNEG; REAL_EQ_MUL_LCANCEL], hyp4, hyp5, sufficient13;
        end;
      qed by DISCH_THEN
        (X_CHOOSE_THEN `a:real` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), hyp4, sufficient12;
    end;
    f differentiable at z /\
    (exists a.
         ~(a = &0) /\
         (a * jacobian f (at z)$1$1) pow 2 +
         (a * jacobian f (at z)$2$1) pow 2 =
         &1 /\
         a * jacobian f (at z)$1$1 = a * jacobian f (at z)$2$2 /\
         a * jacobian f (at z)$1$2 = --(a * jacobian f (at z)$2$1))
    ==> f complex_differentiable at z /\
        ~(complex_derivative f z = Cx (&0)) [sufficient10] by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient11;
  qed by REWRITE_TAC [ROTATION_MATRIX_2; MATRIX_CMUL_COMPONENT], sufficient10;
qed by EQ_TAC, forward, backward;
|miz}));;

let HOLOMORPHIC_CONSTANT_RE = Miz3_inline.prove
 (`!f s. open s /\ connected s /\
         f holomorphic_on s /\
         (?c. !z. z IN s ==> Re(f z) = c)
         ==> (?a. !z. z IN s ==> f z = a)`,
  ("@binding:Multivariate/canal.ml:2316:4:HOLOMORPHIC_CONSTANT_RE:0", {miz|!f s.
    open s /\
    connected s /\
    f holomorphic_on s /\
    (?c. !z. z IN s ==> Re (f z) = c)
    ==> (?a. !z. z IN s ==> f z = a) [1]
proof
  !c s f.
      (!z. z IN s ==> Re (f z) = c)
      ==> f holomorphic_on s
      ==> connected s
      ==> open s
      ==> (?a. !z. z IN s ==> f z = a) [2]
  proof
    let c be real;
    let s be real^2->bool;
    let f be real^2->real^2;
    assume !z. z IN s ==> Re (f z) = c [3];
    assume f holomorphic_on s [4];
    assume connected s [5];
    assume open s [6];
    !z. z IN s ==> f complex_differentiable at z [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT]),6,5,4,3;
    (!z.
    z IN s
    ==> (f has_derivative (\h. matrix_vector_mul (jacobian f (at z)) h))
    (at z) /\
    jacobian f (at z)$1$1 = jacobian f (at z)$2$2 /\
    jacobian f (at z)$1$2 = real_neg (jacobian f (at z)$2$1))
    ==> (!z. z IN s ==> (f has_derivative (\h. vec 0)) (at z)) [8]
    proof
      assume !z.
                 z IN s
                 ==> (f has_derivative
                      (\h. matrix_vector_mul (jacobian f (at z)) h))
                     (at z) /\
                     jacobian f (at z)$1$1 = jacobian f (at z)$2$2 /\
                     jacobian f (at z)$1$2 =
                     real_neg (jacobian f (at z)$2$1) [9];
      !z. z IN s ==> (f has_derivative (\h. vec 0)) (at z) [10]
      proof
        let z be real^2;
        z IN s ==> (f has_derivative (\h. vec 0)) (at z) [11]
        proof
          assume z IN s [12];
          (f has_derivative
           (\h. matrix_vector_mul (jacobian f (at z)) h))
          (at z) /\
          (Cx o Re has_derivative Cx o Re) (at (f z)) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [HAS_DERIVATIVE_LINEAR; LINEAR_CX_RE]),6,5,4,3,9,12;
          ((Cx o Re) o f has_derivative
           (Cx o Re) o (\h. matrix_vector_mul (jacobian f (at z)) h))
          (at z) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIFF_CHAIN_AT),6,5,4,3,9,12,13;
          open s /\
          z IN s /\
          (!y. y IN s ==> (\z. Cx c) y = ((Cx o Re) o f) y) /\
          ((\z. Cx c) has_derivative (\h. vec 0)) (at z) [15]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [HAS_DERIVATIVE_CONST; o_THM])),6,5,4,3,9,12;
          ?f' s.
              open s /\
              z IN s /\
              (!y. y IN s ==> f' y = ((Cx o Re) o f) y) /\
              (f' has_derivative (\h. vec 0)) (at z) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "(\\z. Cx c):complex->complex"; parse_term "s:complex->bool"]),6,5,4,3,9,12,15;
          ((Cx o Re) o f has_derivative (\h. vec 0)) (at z) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN),6,5,4,3,9,12,16;
          ((Cx o Re) o f has_derivative
           (Cx o Re) o (\h. matrix_vector_mul (jacobian f (at z)) h))
          (at z) /\
          ((Cx o Re) o f has_derivative (\h. vec 0)) (at z) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,9,12,14,17;
          ?f' x.
              (f' has_derivative
               (Cx o Re) o
               (\h. matrix_vector_mul (jacobian f (at z)) h))
              (at x) /\
              (f' has_derivative (\h. vec 0)) (at x) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "(Cx o Re) o (f:complex->complex)"; parse_term "z:complex"]),6,5,4,3,9,12,18;
          (Cx o Re) o (\h. matrix_vector_mul (jacobian f (at z)) h) =
          (\h. vec 0) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FRECHET_DERIVATIVE_UNIQUE_AT),6,5,4,3,9,12,19;
          jacobian f (at z)$1$2 = (real_of_num 0)
          ==> jacobian f (at z)$1$1 = (real_of_num 0)
          ==> (!(x :real^2).
                   real_add (real_mul (real_of_num 0) ((x :real^2)$1))
                   (real_mul (real_of_num 0) ((x :real^2)$2)) =
                   (real_of_num 0) /\
                   real_add
                   (real_mul (jacobian f (at z)$2$1) ((x :real^2)$1))
                   (real_mul (jacobian f (at z)$2$2) ((x :real^2)$2)) =
                   (real_of_num 0)) [21]
          proof
            assume jacobian f (at z)$1$2 = (real_of_num 0) [22];
            assume jacobian f (at z)$1$1 = (real_of_num 0) [23];
            Re (f z) = c
            ==> (f has_derivative
                 (\h. matrix_vector_mul (jacobian f (at z)) h))
                (at z) /\
                (real_of_num 0) = jacobian f (at z)$2$2 /\
                (real_of_num 0) = real_neg (jacobian f (at z)$2$1)
            ==> (!(x :real^2).
                     real_add
                     (real_mul (real_of_num 0) ((x :real^2)$1))
                     (real_mul (real_of_num 0) ((x :real^2)$2)) =
                     (real_of_num 0) /\
                     real_add
                     (real_mul (jacobian f (at z)$2$1) ((x :real^2)$1))
                     (real_mul (jacobian f (at z)$2$2) ((x :real^2)$2)) =
                     (real_of_num 0)) [24]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (CONV_TAC REAL_RING),6,5,4,12,23,22;
            (z IN s ==> Re (f z) = c)
            ==> (z IN s
                 ==> (f has_derivative
                      (\h. matrix_vector_mul (jacobian f (at z)) h))
                     (at z) /\
                     jacobian f (at z)$1$1 = jacobian f (at z)$2$2 /\
                     jacobian f (at z)$1$2 =
                     real_neg (jacobian f (at z)$2$1))
            ==> (!(x :real^2).
                     real_add
                     (real_mul (real_of_num 0) ((x :real^2)$1))
                     (real_mul (real_of_num 0) ((x :real^2)$2)) =
                     (real_of_num 0) /\
                     real_add
                     (real_mul (jacobian f (at z)$2$1) ((x :real^2)$1))
                     (real_mul (jacobian f (at z)$2$2) ((x :real^2)$2)) =
                     (real_of_num 0)) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,12,23,22,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "z:complex"))))),6,5,4,3,9,12,23,22,25;
          jacobian f (at z)$1$1 = (real_of_num 0) /\
          jacobian f (at z)$1$2 = (real_of_num 0)
          ==> (!(x :real^2).
                   real_add (real_mul (real_of_num 0) ((x :real^2)$1))
                   (real_mul (real_of_num 0) ((x :real^2)$2)) =
                   (real_of_num 0) /\
                   real_add
                   (real_mul (jacobian f (at z)$2$1) ((x :real^2)$1))
                   (real_mul (jacobian f (at z)$2$2) ((x :real^2)$2)) =
                   (real_of_num 0)) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,9,12,21;
          jacobian f (at z)$1$1 = (real_of_num 0) /\
          jacobian f (at z)$1$2 = (real_of_num 0)
          ==> (!x.
                   jacobian f (at z)$1 dot x = (vec :num->real^2) 0$1 /\
                   jacobian f (at z)$2 dot x = (vec :num->real^2) 0$2) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [DOT_2; VEC_COMPONENT]),6,5,4,3,9,12,26;
          jacobian f (at z)$1$1 = (real_of_num 0) /\
          jacobian f (at z)$1$2 = (real_of_num 0)
          ==> (!x.
                   matrix_vector_mul (jacobian f (at z)) x$1 =
                   (vec :num->real^2) 0$1 /\
                   matrix_vector_mul (jacobian f (at z)) x$2 =
                   (vec :num->real^2) 0$2) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH]),6,5,4,3,9,12,27;
          jacobian f (at z)$1$1 = (real_of_num 0) /\
          jacobian f (at z)$1$2 = (real_of_num 0)
          ==> (!x.
                   matrix_vector_mul (jacobian f (at z)) x$1 =
                   Cx (real_of_num 0)$1 /\
                   matrix_vector_mul (jacobian f (at z)) x$2 =
                   Cx (real_of_num 0)$2) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM COMPLEX_VEC_0]),6,5,4,3,9,12,28;
          jacobian f (at z)$1 = vec 0
          ==> (!x.
                   matrix_vector_mul (jacobian f (at z)) x =
                   Cx (real_of_num 0)) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CART_EQ; FORALL_2; DIMINDEX_2; VEC_COMPONENT]),6,5,4,3,9,12,29;
          (!x. jacobian f (at z)$1 dot x = (real_of_num 0))
          ==> (!x.
                   matrix_vector_mul (jacobian f (at z)) x =
                   Cx (real_of_num 0)) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_DOT_EQ_0]),6,5,4,3,9,12,30;
          (!x.
               matrix_vector_mul (jacobian f (at z)) x$1 =
               (real_of_num 0))
          ==> (!x.
                   matrix_vector_mul (jacobian f (at z)) x =
                   Cx (real_of_num 0)) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH]),6,5,4,3,9,12,31;
          (Cx o Re) o (\h. matrix_vector_mul (jacobian f (at z)) h) =
          (\h. Cx (real_of_num 0))
          ==> (\h. matrix_vector_mul (jacobian f (at z)) h) =
              (\h. Cx (real_of_num 0)) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM; RE_DEF; CX_INJ]),6,5,4,3,9,12,32;
          (Cx o Re) o (\h. matrix_vector_mul (jacobian f (at z)) h) =
          (\h. vec 0)
          ==> (\h. matrix_vector_mul (jacobian f (at z)) h) =
              (\h. vec 0) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_VEC_0]),6,5,4,3,9,12,33;
          (\h. matrix_vector_mul (jacobian f (at z)) h) = (\h. vec 0) [35] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(Cx o Re) o (\\h. jacobian (f:complex->complex) (at z) ** h) = (\\h. vec 0)")
  MP_TAC),6,5,4,3,9,12,20,34;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "(\\h. jacobian (f:complex->complex) (at z) ** h) = (\\h. vec 0)")
  (fun th -> ASM_SIMP_TAC [GSYM th])),6,5,4,3,9,12,35;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,9,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:complex")),6,5,4,3,9,10;
    (!z. z IN s ==> f complex_differentiable at z)
    ==> (!z. z IN s ==> (f has_derivative (\h. vec 0)) (at z)) [36]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [CAUCHY_RIEMANN; JACOBIAN_WORKS]),6,5,4,3,8;
    !z. z IN s ==> (f has_derivative (\h. vec 0)) (at z) [37] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!z. z IN s ==> f complex_differentiable at z")
  MP_TAC),6,5,4,3,7,36;
    open s /\
    connected s /\
    (!z. z IN s ==> (f has_derivative (\h. vec 0)) (at z)) [38]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,37;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_DERIVATIVE_ZERO_CONNECTED_CONSTANT),6,5,4,3,38;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let HOLOMORPHIC_CONSTANT_IM = Miz3_inline.prove
 (`!f s. open s /\ connected s /\
         f holomorphic_on s /\
         (?c. !z. z IN s ==> Im(f z) = c)
         ==> (?a. !z. z IN s ==> f z = a)`,
  ("@binding:Multivariate/canal.ml:2353:4:HOLOMORPHIC_CONSTANT_IM:0", {miz|!f s.
    open s /\
    connected s /\
    f holomorphic_on s /\
    (?c. !z. z IN s ==> Im (f z) = c)
    ==> (?a. !z. z IN s ==> f z = a) [1]
proof
  !c s f.
      (!z. z IN s ==> Im (f z) = c)
      ==> f holomorphic_on s
      ==> connected s
      ==> open s
      ==> (?a. !z. z IN s ==> f z = a) [2]
  proof
    let c be real;
    let s be real^2->bool;
    let f be real^2->real^2;
    assume !z. z IN s ==> Im (f z) = c [3];
    assume f holomorphic_on s [4];
    assume connected s [5];
    assume open s [6];
    !z. z IN s ==> f complex_differentiable at z [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT]),6,5,4,3;
    (!z.
    z IN s
    ==> (f has_derivative (\h. matrix_vector_mul (jacobian f (at z)) h))
    (at z) /\
    jacobian f (at z)$1$1 = jacobian f (at z)$2$2 /\
    jacobian f (at z)$1$2 = real_neg (jacobian f (at z)$2$1))
    ==> (!z. z IN s ==> (f has_derivative (\h. vec 0)) (at z)) [8]
    proof
      assume !z.
                 z IN s
                 ==> (f has_derivative
                      (\h. matrix_vector_mul (jacobian f (at z)) h))
                     (at z) /\
                     jacobian f (at z)$1$1 = jacobian f (at z)$2$2 /\
                     jacobian f (at z)$1$2 =
                     real_neg (jacobian f (at z)$2$1) [9];
      !z. z IN s ==> (f has_derivative (\h. vec 0)) (at z) [10]
      proof
        let z be real^2;
        z IN s ==> (f has_derivative (\h. vec 0)) (at z) [11]
        proof
          assume z IN s [12];
          (f has_derivative
           (\h. matrix_vector_mul (jacobian f (at z)) h))
          (at z) /\
          (Cx o Im has_derivative Cx o Im) (at (f z)) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [HAS_DERIVATIVE_LINEAR; LINEAR_CX_IM]),6,5,4,3,9,12;
          ((Cx o Im) o f has_derivative
           (Cx o Im) o (\h. matrix_vector_mul (jacobian f (at z)) h))
          (at z) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIFF_CHAIN_AT),6,5,4,3,9,12,13;
          open s /\
          z IN s /\
          (!y. y IN s ==> (\z. Cx c) y = ((Cx o Im) o f) y) /\
          ((\z. Cx c) has_derivative (\h. vec 0)) (at z) [15]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [HAS_DERIVATIVE_CONST; o_THM])),6,5,4,3,9,12;
          ?f' s.
              open s /\
              z IN s /\
              (!y. y IN s ==> f' y = ((Cx o Im) o f) y) /\
              (f' has_derivative (\h. vec 0)) (at z) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "(\\z. Cx c):complex->complex"; parse_term "s:complex->bool"]),6,5,4,3,9,12,15;
          ((Cx o Im) o f has_derivative (\h. vec 0)) (at z) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN),6,5,4,3,9,12,16;
          ((Cx o Im) o f has_derivative
           (Cx o Im) o (\h. matrix_vector_mul (jacobian f (at z)) h))
          (at z) /\
          ((Cx o Im) o f has_derivative (\h. vec 0)) (at z) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,9,12,14,17;
          ?f' x.
              (f' has_derivative
               (Cx o Im) o
               (\h. matrix_vector_mul (jacobian f (at z)) h))
              (at x) /\
              (f' has_derivative (\h. vec 0)) (at x) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "(Cx o Im) o (f:complex->complex)"; parse_term "z:complex"]),6,5,4,3,9,12,18;
          (Cx o Im) o (\h. matrix_vector_mul (jacobian f (at z)) h) =
          (\h. vec 0) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FRECHET_DERIVATIVE_UNIQUE_AT),6,5,4,3,9,12,19;
          jacobian f (at z)$2$2 = (real_of_num 0)
          ==> jacobian f (at z)$2$1 = (real_of_num 0)
          ==> (!(x :real^2).
                   real_add
                   (real_mul (jacobian f (at z)$1$1) ((x :real^2)$1))
                   (real_mul (jacobian f (at z)$1$2) ((x :real^2)$2)) =
                   (real_of_num 0) /\
                   real_add (real_mul (real_of_num 0) ((x :real^2)$1))
                   (real_mul (real_of_num 0) ((x :real^2)$2)) =
                   (real_of_num 0)) [21]
          proof
            assume jacobian f (at z)$2$2 = (real_of_num 0) [22];
            assume jacobian f (at z)$2$1 = (real_of_num 0) [23];
            Im (f z) = c
            ==> (f has_derivative
                 (\h. matrix_vector_mul (jacobian f (at z)) h))
                (at z) /\
                jacobian f (at z)$1$1 = (real_of_num 0) /\
                jacobian f (at z)$1$2 = real_neg (real_of_num 0)
            ==> (!(x :real^2).
                     real_add
                     (real_mul (jacobian f (at z)$1$1) ((x :real^2)$1))
                     (real_mul (jacobian f (at z)$1$2) ((x :real^2)$2)) =
                     (real_of_num 0) /\
                     real_add
                     (real_mul (real_of_num 0) ((x :real^2)$1))
                     (real_mul (real_of_num 0) ((x :real^2)$2)) =
                     (real_of_num 0)) [24]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (CONV_TAC REAL_RING),6,5,4,12,23,22;
            (z IN s ==> Im (f z) = c)
            ==> (z IN s
                 ==> (f has_derivative
                      (\h. matrix_vector_mul (jacobian f (at z)) h))
                     (at z) /\
                     jacobian f (at z)$1$1 = jacobian f (at z)$2$2 /\
                     jacobian f (at z)$1$2 =
                     real_neg (jacobian f (at z)$2$1))
            ==> (!(x :real^2).
                     real_add
                     (real_mul (jacobian f (at z)$1$1) ((x :real^2)$1))
                     (real_mul (jacobian f (at z)$1$2) ((x :real^2)$2)) =
                     (real_of_num 0) /\
                     real_add
                     (real_mul (real_of_num 0) ((x :real^2)$1))
                     (real_mul (real_of_num 0) ((x :real^2)$2)) =
                     (real_of_num 0)) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,12,23,22,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "z:complex"))))),6,5,4,3,9,12,23,22,25;
          jacobian f (at z)$2$1 = (real_of_num 0) /\
          jacobian f (at z)$2$2 = (real_of_num 0)
          ==> (!(x :real^2).
                   real_add
                   (real_mul (jacobian f (at z)$1$1) ((x :real^2)$1))
                   (real_mul (jacobian f (at z)$1$2) ((x :real^2)$2)) =
                   (real_of_num 0) /\
                   real_add (real_mul (real_of_num 0) ((x :real^2)$1))
                   (real_mul (real_of_num 0) ((x :real^2)$2)) =
                   (real_of_num 0)) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,9,12,21;
          jacobian f (at z)$2$1 = (real_of_num 0) /\
          jacobian f (at z)$2$2 = (real_of_num 0)
          ==> (!x.
                   jacobian f (at z)$1 dot x = (vec :num->real^2) 0$1 /\
                   jacobian f (at z)$2 dot x = (vec :num->real^2) 0$2) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [DOT_2; VEC_COMPONENT]),6,5,4,3,9,12,26;
          jacobian f (at z)$2$1 = (real_of_num 0) /\
          jacobian f (at z)$2$2 = (real_of_num 0)
          ==> (!x.
                   matrix_vector_mul (jacobian f (at z)) x$1 =
                   (vec :num->real^2) 0$1 /\
                   matrix_vector_mul (jacobian f (at z)) x$2 =
                   (vec :num->real^2) 0$2) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH]),6,5,4,3,9,12,27;
          jacobian f (at z)$2$1 = (real_of_num 0) /\
          jacobian f (at z)$2$2 = (real_of_num 0)
          ==> (!x.
                   matrix_vector_mul (jacobian f (at z)) x$1 =
                   Cx (real_of_num 0)$1 /\
                   matrix_vector_mul (jacobian f (at z)) x$2 =
                   Cx (real_of_num 0)$2) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM COMPLEX_VEC_0]),6,5,4,3,9,12,28;
          jacobian f (at z)$2 = vec 0
          ==> (!x.
                   matrix_vector_mul (jacobian f (at z)) x =
                   Cx (real_of_num 0)) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CART_EQ; FORALL_2; DIMINDEX_2; VEC_COMPONENT]),6,5,4,3,9,12,29;
          (!x. jacobian f (at z)$2 dot x = (real_of_num 0))
          ==> (!x.
                   matrix_vector_mul (jacobian f (at z)) x =
                   Cx (real_of_num 0)) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_DOT_EQ_0]),6,5,4,3,9,12,30;
          (!x.
               matrix_vector_mul (jacobian f (at z)) x$2 =
               (real_of_num 0))
          ==> (!x.
                   matrix_vector_mul (jacobian f (at z)) x =
                   Cx (real_of_num 0)) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH]),6,5,4,3,9,12,31;
          (Cx o Im) o (\h. matrix_vector_mul (jacobian f (at z)) h) =
          (\h. Cx (real_of_num 0))
          ==> (\h. matrix_vector_mul (jacobian f (at z)) h) =
              (\h. Cx (real_of_num 0)) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM; IM_DEF; CX_INJ]),6,5,4,3,9,12,32;
          (Cx o Im) o (\h. matrix_vector_mul (jacobian f (at z)) h) =
          (\h. vec 0)
          ==> (\h. matrix_vector_mul (jacobian f (at z)) h) =
              (\h. vec 0) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_VEC_0]),6,5,4,3,9,12,33;
          (\h. matrix_vector_mul (jacobian f (at z)) h) = (\h. vec 0) [35] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(Cx o Im) o (\\h. jacobian (f:complex->complex) (at z) ** h) = (\\h. vec 0)")
  MP_TAC),6,5,4,3,9,12,20,34;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "(\\h. jacobian (f:complex->complex) (at z) ** h) = (\\h. vec 0)")
  (fun th -> ASM_SIMP_TAC [GSYM th])),6,5,4,3,9,12,35;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,9,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:complex")),6,5,4,3,9,10;
    (!z. z IN s ==> f complex_differentiable at z)
    ==> (!z. z IN s ==> (f has_derivative (\h. vec 0)) (at z)) [36]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [CAUCHY_RIEMANN; JACOBIAN_WORKS]),6,5,4,3,8;
    !z. z IN s ==> (f has_derivative (\h. vec 0)) (at z) [37] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!z. z IN s ==> f complex_differentiable at z")
  MP_TAC),6,5,4,3,7,36;
    open s /\
    connected s /\
    (!z. z IN s ==> (f has_derivative (\h. vec 0)) (at z)) [38]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,37;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_DERIVATIVE_ZERO_CONNECTED_CONSTANT),6,5,4,3,38;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Differentiation conversion.                                               *)
(* ------------------------------------------------------------------------- *)

let complex_differentiation_theorems = ref [];;

let add_complex_differentiation_theorems =
  let ETA_THM = Miz3_inline.prove
   (`(f has_complex_derivative f') net <=>
     ((\x. f x) has_complex_derivative f') net`,
    ("@binding:Multivariate/canal.ml:2397:16:__miz3_local_105688:0", {miz|parameter f be real^2->real^2;
parameter f' be real^2;
parameter net be (real^2)net;
(f has_complex_derivative f') net <=>
((\x. f x) has_complex_derivative f') net by REWRITE_TAC [ETA_AX];
|miz})) in
  let ETA_TWEAK =
    PURE_REWRITE_RULE [IMP_CONJ] o
    GEN_REWRITE_RULE (LAND_CONV o ONCE_DEPTH_CONV) [ETA_THM] o
    SPEC_ALL in
  fun l -> complex_differentiation_theorems :=
              !complex_differentiation_theorems @ map ETA_TWEAK l;;

add_complex_differentiation_theorems
 [HAS_COMPLEX_DERIVATIVE_LMUL_WITHIN; HAS_COMPLEX_DERIVATIVE_LMUL_AT;
  HAS_COMPLEX_DERIVATIVE_RMUL_WITHIN; HAS_COMPLEX_DERIVATIVE_RMUL_AT;
  HAS_COMPLEX_DERIVATIVE_CDIV_WITHIN; HAS_COMPLEX_DERIVATIVE_CDIV_AT;
  HAS_COMPLEX_DERIVATIVE_ID;
  HAS_COMPLEX_DERIVATIVE_CONST;
  HAS_COMPLEX_DERIVATIVE_NEG;
  HAS_COMPLEX_DERIVATIVE_ADD;
  HAS_COMPLEX_DERIVATIVE_SUB;
  HAS_COMPLEX_DERIVATIVE_MUL_WITHIN; HAS_COMPLEX_DERIVATIVE_MUL_AT;
  HAS_COMPLEX_DERIVATIVE_DIV_WITHIN; HAS_COMPLEX_DERIVATIVE_DIV_AT;
  HAS_COMPLEX_DERIVATIVE_POW_WITHIN; HAS_COMPLEX_DERIVATIVE_POW_AT;
  HAS_COMPLEX_DERIVATIVE_INV_WITHIN; HAS_COMPLEX_DERIVATIVE_INV_AT];;

let GEN_COMPLEX_DIFF_CONV ths =
  let partfn tm = let l,r = dest_comb tm in mk_pair(lhand l,r)
  and is_deriv = can (term_match [] `(f has_complex_derivative f') net`)
  and ths' =
   unions(mapfilter (CONJUNCTS o REWRITE_RULE[FORALL_AND_THM] o
                     MATCH_MP HAS_COMPLEX_DERIVATIVE_CHAIN_UNIV) ths) in
  let rec COMPLEX_DIFF_CONV tm =
    try tryfind (fun th -> PART_MATCH partfn th (partfn tm))
                (!complex_differentiation_theorems @ ths')
    with Failure _ ->
        let ith = tryfind (fun th ->
         PART_MATCH (partfn o repeat (snd o dest_imp)) th (partfn tm))
                    (!complex_differentiation_theorems @ ths') in
        COMPLEX_DIFF_ELIM ith
  and COMPLEX_DIFF_ELIM th =
    let tm = concl th in
    if not(is_imp tm) then th else
    let t = lhand tm in
    if not(is_deriv t) then UNDISCH th
    else COMPLEX_DIFF_ELIM (MATCH_MP th (COMPLEX_DIFF_CONV t)) in
  COMPLEX_DIFF_CONV;;

let COMPLEX_DIFF_CONV = GEN_COMPLEX_DIFF_CONV [];;

(* ------------------------------------------------------------------------- *)
(* Hence a tactic.                                                           *)
(* ------------------------------------------------------------------------- *)

let GEN_COMPLEX_DIFF_TAC ths =
  let pth = MESON[]
   `(f has_complex_derivative f') net
    ==> f' = g'
        ==> (f has_complex_derivative g') net` in
  W(fun (asl,w) -> let th = MATCH_MP pth (GEN_COMPLEX_DIFF_CONV ths w) in
       MATCH_MP_TAC(repeat (GEN_REWRITE_RULE I [IMP_IMP]) (DISCH_ALL th)));;

let COMPLEX_DIFF_TAC = GEN_COMPLEX_DIFF_TAC [];;

let COMPLEX_DIFFERENTIABLE_TAC =
  let DISCH_FIRST th = DISCH (hd(hyp th)) th in
  GEN_REWRITE_TAC I [complex_differentiable] THEN
  W(fun (asl,w) ->
        let th = COMPLEX_DIFF_CONV(snd(dest_exists w)) in
        let f' = rand(rator(concl th)) in
        EXISTS_TAC f' THEN
        (if hyp th = [] then MATCH_ACCEPT_TAC th else
         let th' = repeat (GEN_REWRITE_RULE I [IMP_IMP] o DISCH_FIRST)
                          (DISCH_FIRST th) in
         MATCH_MP_TAC th'));;

(* ------------------------------------------------------------------------- *)
(* A kind of complex Taylor theorem.                                         *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_TAYLOR = Miz3_inline.prove
 (`!f n s B.
    convex s /\
    (!i x. x IN s /\ i <= n
           ==> ((f i) has_complex_derivative f (i + 1) x) (at x within s)) /\
    (!x. x IN s ==> norm(f (n + 1) x) <= B)
    ==> !w z. w IN s /\ z IN s
              ==> norm(f 0 z -
                       vsum (0..n) (\i. f i w * (z - w) pow i / Cx(&(FACT i))))
                  <= B * norm(z - w) pow (n + 1) / &(FACT n)`,
  ("@binding:Multivariate/canal.ml:2476:4:COMPLEX_TAYLOR:0", {miz|!f n s B. (convex s /\
(forall i x.
     x IN s /\ i <= n
     ==> (f i has_complex_derivative f (i + 1) x) (at x within s)) /\
(forall x. x IN s ==> norm (f (n + 1) x) <= B)
==> (forall w z.
         w IN s /\ z IN s
         ==> norm
             (f 0 z -
              vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) <=
             B * norm (z - w) pow (n + 1) / &(FACT n)))
proof
  let f be num->real^2->real^2;
  let n be num;
  let s be real^2->bool;
  let B be real;
  assume convex s /\
  (forall i x.
       x IN s /\ i <= n
       ==> (f i has_complex_derivative f (i + 1) x) (at x within s)) /\
  (forall x. x IN s ==> norm (f (n + 1) x) <= B) [hyp];
  let w z be real^2;
  assume w IN s /\ z IN s [hyp2];
  convex (segment [w,z]) /\
  (forall x.
       x IN segment [w,z]
       ==> ((\w.
                 vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) has_complex_derivative
            (\w. f (n + 1) w * (z - w) pow n / Cx (&(FACT n))) x)
           (at x within segment [w,z]) /\
           norm ((\w. f (n + 1) w * (z - w) pow n / Cx (&(FACT n))) x) <=
           B * norm (z - w) pow n / &(FACT n)) [first]
  proof
    now [sufficient3]
      let u be real^2;
      thus u IN segment [w,z]
      ==> ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) has_complex_derivative
           f (n + 1) u * (z - u) pow n / Cx (&(FACT n)))
          (at u within segment [w,z]) /\
          norm (f (n + 1) u * (z - u) pow n / Cx (&(FACT n))) <=
          B * norm (z - w) pow n / &(FACT n)
      proof
        assume (u IN segment [w,z]) [hyp3];
        u IN s [fact] by ASM_MESON_TAC [CONVEX_CONTAINS_SEGMENT; SUBSET], hyp, hyp2, hyp3;
        thus ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) has_complex_derivative
         f (n + 1) u * (z - u) pow n / Cx (&(FACT n)))
        (at u within segment [w,z])
        proof
          ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) has_complex_derivative
           f (n + 1) u * (z - u) pow n / Cx (&(FACT n)))
          (at u within s) /\
          segment [w,z] SUBSET s [sufficient10]
          proof
            thus ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) has_complex_derivative
             f (n + 1) u * (z - u) pow n / Cx (&(FACT n)))
            (at u within s)
            proof
              ((\u. vsum (0..n) (\i. f i u * (z - u) pow i / Cx (&(FACT i)))) has_complex_derivative
               vsum (0..n)
               (\i.
                    f i u * (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)) +
                    f (i + 1) u * (z - u) pow i / Cx (&(FACT i))))
              (at u within s) [first2]
              proof
                forall i.
                    0 <= i /\ i <= n
                    ==> ((\u. f i u * (z - u) pow i / Cx (&(FACT i))) has_complex_derivative
                         f i u * (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)) +
                         f (i + 1) u * (z - u) pow i / Cx (&(FACT i)))
                        (at u within s) [sufficient12]
                proof
                  let i be num;
                  assume 0 <= i /\ i <= n [hyp4];
                  (Cx (&i) * (z - u) pow (i - 1) * (Cx (&0) - Cx (&1))) / Cx (&(FACT i)) =
                  (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)) [sufficient18] by (REWRITE_TAC [complex_div] THEN CONV_TAC COMPLEX_RING), hyp, hyp2, hyp3, fact, hyp4;
                  ((\u. (z - u) pow i / Cx (&(FACT i))) has_complex_derivative
                   (Cx (&i) * (z - u) pow (i - 1) * (Cx (&0) - Cx (&1))) / Cx (&(FACT i))) =
                  ((\u. (z - u) pow i / Cx (&(FACT i))) has_complex_derivative
                   (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i))) [sufficient17] by AP_TERM_TAC, sufficient18;
                  ((\u. (z - u) pow i / Cx (&(FACT i))) has_complex_derivative
                   (Cx (&i) * (z - u) pow (i - 1) * (Cx (&0) - Cx (&1))) / Cx (&(FACT i)))
                  (at u within s) <=>
                  ((\u. (z - u) pow i / Cx (&(FACT i))) has_complex_derivative
                   (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)))
                  (at u within s) [sufficient16] by AP_THM_TAC, hyp, hyp2, hyp3, fact, hyp4, sufficient17;
                  ((\u. (z - u) pow i / Cx (&(FACT i))) has_complex_derivative
                   (Cx (&i) * (z - u) pow (i - 1) * (Cx (&0) - Cx (&1))) / Cx (&(FACT i)))
                  (at u within s)
                  ==> ((\u. (z - u) pow i / Cx (&(FACT i))) has_complex_derivative
                       (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)))
                      (at u within s) [sufficient15] by MATCH_MP_TAC EQ_IMP, sufficient16;
                  ((\u. (z - u) pow i / Cx (&(FACT i))) has_complex_derivative
                   (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)))
                  (at u within s) [sufficient14] by W ((o) ((o) MP_TAC COMPLEX_DIFF_CONV) snd), hyp, hyp2, hyp3, fact, hyp4, sufficient15;
                  ((\u. f i u) has_complex_derivative f (i + 1) u) (at u within s) /\
                  ((\u. (z - u) pow i / Cx (&(FACT i))) has_complex_derivative
                   (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)))
                  (at u within s) [sufficient13] by ASM_SIMP_TAC [ETA_AX], hyp, hyp2, hyp3, fact, hyp4, sufficient14;
                qed by MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_MUL_WITHIN, sufficient13;
                FINITE (0..n) /\
                (forall i.
                     i IN 0..n
                     ==> ((\i u. f i u * (z - u) pow i / Cx (&(FACT i))) i has_complex_derivative
                          (\i.
                               f i u *
                               (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)) +
                               f (i + 1) u * (z - u) pow i / Cx (&(FACT i)))
                          i)
                         (at u within s)) [sufficient11] by REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG], sufficient12;
              qed by MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM, sufficient11;
              ((\u. vsum (0..n) (\i. f i u * (z - u) pow i / Cx (&(FACT i)))) has_complex_derivative
               vsum (0..n)
               (\i.
                    f i u * (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)) +
                    f (i + 1) u * (z - u) pow i / Cx (&(FACT i))))
              (at u within s)
              ==> ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) has_complex_derivative
                   f (n + 1) u * (z - u) pow n / Cx (&(FACT n)))
                  (at u within s) [second]
              proof
                --(f 0 u * Cx (&0) * (z - u) pow (0 - 1) * inv (Cx (&1))) -
                --(f (SUC n) u * (z - u) pow n * inv (Cx (&(FACT n)))) =
                f (SUC n) u * (z - u) pow n * inv (Cx (&(FACT n))) [sufficient33] by (REWRITE_TAC [COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_NEG_0] THEN CONV_TAC COMPLEX_RING), hyp, hyp2, hyp3, fact;
                --(f 0 u * vec 0 * (z - u) pow (0 - 1) * inv (Cx (&1))) -
                --(f (SUC n) u * (z - u) pow n * inv (Cx (&(FACT n)))) +
                vec 0 =
                f (SUC n) u * (z - u) pow n * inv (Cx (&(FACT n))) [sufficient32] by REWRITE_TAC [COMPLEX_VEC_0; COMPLEX_ADD_RID], sufficient33;
                --(f 0 u * Cx (&0) * (z - u) pow (0 - 1) * inv (Cx (&1))) -
                --(f (SUC n) u * (z - u) pow n * inv (Cx (&(FACT n)))) +
                vsum (0..n)
                (\i.
                     --(f (SUC i) u * (z - u) pow i * inv (Cx (&(FACT i)))) +
                     f (SUC i) u * (z - u) pow i * inv (Cx (&(FACT i)))) =
                f (SUC n) u * (z - u) pow n * inv (Cx (&(FACT n))) [sufficient31] by REWRITE_TAC [COMPLEX_ADD_LINV; GSYM COMPLEX_VEC_0; VSUM_0], sufficient32;
                f 0 u * --Cx (&0) * (z - u) pow (0 - 1) * inv (Cx (&1)) -
                f (SUC n) u * --Cx (&1) * (z - u) pow n * inv (Cx (&(FACT n))) +
                vsum (0..n)
                (\i.
                     f (SUC i) u * --Cx (&1) * (z - u) pow i * inv (Cx (&(FACT i))) +
                     f (SUC i) u * (z - u) pow i * inv (Cx (&(FACT i)))) =
                f (SUC n) u * (z - u) pow n * inv (Cx (&(FACT n))) [sufficient30] by REWRITE_TAC [COMPLEX_MUL_LNEG; COMPLEX_MUL_RNEG; COMPLEX_MUL_LID], sufficient31;
                f 0 u * --Cx (&0) * (z - u) pow (0 - 1) * inv (Cx (&1)) -
                f (SUC n) u *
                --(Cx (&n + &1) * inv (Cx (&n + &1))) *
                (z - u) pow n *
                inv (Cx (&(FACT n))) +
                vsum (0..n)
                (\i.
                     f (SUC i) u *
                     --(Cx (&i + &1) * inv (Cx (&i + &1))) *
                     (z - u) pow i *
                     inv (Cx (&(FACT i))) +
                     f (SUC i) u * (z - u) pow i * inv (Cx (&(FACT i)))) =
                f (SUC n) u * (z - u) pow n * inv (Cx (&(FACT n))) [sufficient29] by SIMP_TAC
                  [COMPLEX_MUL_RINV; CX_INJ; REAL_ARITH `~(&n + &1 = &0)`], hyp, hyp2, hyp3, fact, sufficient30;
                f 0 u * --Cx (&0) * (z - u) pow (0 - 1) * inv (Cx (&1)) -
                f (SUC n) u *
                --Cx (&n + &1) *
                (z - u) pow n *
                inv (Cx (&n + &1)) *
                inv (Cx (&(FACT n))) +
                vsum (0..n)
                (\i.
                     f (SUC i) u *
                     --Cx (&i + &1) *
                     (z - u) pow i *
                     inv (Cx (&i + &1)) *
                     inv (Cx (&(FACT i))) +
                     f (SUC i) u * (z - u) pow i * inv (Cx (&(FACT i)))) =
                f (SUC n) u * (z - u) pow n * inv (Cx (&(FACT n))) [sufficient28] by REWRITE_TAC
                  [COMPLEX_RING
                     `--a * b * inv a * c:complex = --(a * inv a) * b * c`], sufficient29;
                f 0 u * (--Cx (&0) * (z - u) pow (0 - 1)) / Cx (&1) -
                f (SUC n) u *
                (--Cx (&n + &1) * (z - u) pow n) / (Cx (&n + &1) * Cx (&(FACT n))) +
                vsum (0..n)
                (\i.
                     f (SUC i) u *
                     (--Cx (&i + &1) * (z - u) pow i) / (Cx (&i + &1) * Cx (&(FACT i))) +
                     f (SUC i) u * (z - u) pow i / Cx (&(FACT i))) =
                f (SUC n) u * (z - u) pow n / Cx (&(FACT n)) [sufficient27] by REWRITE_TAC [complex_div; COMPLEX_INV_MUL; GSYM COMPLEX_MUL_ASSOC], sufficient28;
                f 0 u * (--Cx (&0) * (z - u) pow (0 - 1)) / Cx (&1) -
                f (SUC n) u *
                (--Cx (&(SUC n)) * (z - u) pow n) / Cx (&(SUC n * FACT n)) +
                vsum (0..n)
                (\i.
                     f (SUC i) u *
                     (--Cx (&(SUC i)) * (z - u) pow i) / Cx (&(SUC i * FACT i)) +
                     f (SUC i) u * (z - u) pow i / Cx (&(FACT i))) =
                f (SUC n) u * (z - u) pow n / Cx (&(FACT n)) [sufficient26] by REWRITE_TAC [GSYM REAL_OF_NUM_SUC; GSYM REAL_OF_NUM_MUL; CX_MUL], sufficient27;
                f 0 u * (--Cx (&0) * (z - u) pow (0 - 1)) / Cx (&(FACT 0)) -
                f (n + 1) u * (--Cx (&(n + 1)) * (z - u) pow n) / Cx (&(FACT (n + 1))) +
                vsum (0..n)
                (\i.
                     f (i + 1) u *
                     (--Cx (&(i + 1)) * (z - u) pow i) / Cx (&(FACT (i + 1))) +
                     f (i + 1) u * (z - u) pow i / Cx (&(FACT i))) =
                f (n + 1) u * (z - u) pow n / Cx (&(FACT n)) [sufficient25] by REWRITE_TAC [GSYM ADD1; FACT], sufficient26;
                f 0 u * (--Cx (&0) * (z - u) pow (0 - 1)) / Cx (&(FACT 0)) -
                f (n + 1) u *
                (--Cx (&(n + 1)) * (z - u) pow ((n + 1) - 1)) / Cx (&(FACT (n + 1))) +
                vsum (0..n)
                (\i.
                     f (i + 1) u *
                     (--Cx (&(i + 1)) * (z - u) pow ((i + 1) - 1)) /
                     Cx (&(FACT (i + 1))) +
                     f (i + 1) u * (z - u) pow i / Cx (&(FACT i))) =
                f (n + 1) u * (z - u) pow n / Cx (&(FACT n)) [sufficient24] by REWRITE_TAC [ADD_SUB], sufficient25;
                ((\i. f i u * (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i))) 0 -
                 (\i. f i u * (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)))
                 (n + 1) +
                 vsum (0..n)
                 (\i.
                      (\i. f i u * (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)))
                      (i + 1))) +
                vsum (0..n) (\i. f (i + 1) u * (z - u) pow i / Cx (&(FACT i))) =
                f (n + 1) u * (z - u) pow n / Cx (&(FACT n)) [sufficient23] by REWRITE_TAC [GSYM VSUM_ADD_NUMSEG; GSYM COMPLEX_ADD_ASSOC], sufficient24;
                vsum (0..n)
                (\i. f i u * (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i))) +
                vsum (0..n) (\i. f (i + 1) u * (z - u) pow i / Cx (&(FACT i))) =
                f (n + 1) u * (z - u) pow n / Cx (&(FACT n)) [sufficient22] by exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!f:num->real^N.\\n          vsum (0..n) f = f 0 - f (n + 1) + vsum (0..n) (\\\\i. f (i + 1))\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (REWRITE_TAC\n                           [GSYM\n                              (REWRITE_CONV [o_DEF]\n                                 (parse_term \"(f:num->real^N) o (\\\\i. i + 1)\"))])\n                        (ASM_SIMP_TAC\n                           [GSYM VSUM_IMAGE; EQ_ADD_RCANCEL; FINITE_NUMSEG]))\n                     (REWRITE_TAC [GSYM NUMSEG_OFFSET_IMAGE]))\n                  (SIMP_TAC [VSUM_CLAUSES_LEFT; LE_0]))\n               (REWRITE_TAC [VSUM_CLAUSES_NUMSEG; GSYM ADD1]))\n            (REWRITE_TAC [ARITH; ARITH_RULE (parse_term \"1 <= SUC n\")]))\n         VECTOR_ARITH_TAC)) in\nGEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [lemma]", hyp, hyp2, hyp3, fact, sufficient23;
                vsum (0..n)
                (\i.
                     f i u * (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)) +
                     f (i + 1) u * (z - u) pow i / Cx (&(FACT i))) =
                f (n + 1) u * (z - u) pow n / Cx (&(FACT n)) [sufficient21] by REWRITE_TAC [VSUM_ADD_NUMSEG], sufficient22;
                ((\u. vsum (0..n) (\i. f i u * (z - u) pow i / Cx (&(FACT i)))) has_complex_derivative
                 vsum (0..n)
                 (\i.
                      f i u * (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)) +
                      f (i + 1) u * (z - u) pow i / Cx (&(FACT i)))) =
                ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) has_complex_derivative
                 f (n + 1) u * (z - u) pow n / Cx (&(FACT n))) [sufficient20] by AP_TERM_TAC, sufficient21;
                ((\u. vsum (0..n) (\i. f i u * (z - u) pow i / Cx (&(FACT i)))) has_complex_derivative
                 vsum (0..n)
                 (\i.
                      f i u * (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)) +
                      f (i + 1) u * (z - u) pow i / Cx (&(FACT i))))
                (at u within s) <=>
                ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) has_complex_derivative
                 f (n + 1) u * (z - u) pow n / Cx (&(FACT n)))
                (at u within s) [sufficient19] by AP_THM_TAC, hyp, hyp2, hyp3, fact, sufficient20;
              qed by MATCH_MP_TAC EQ_IMP, sufficient19;
            qed by SUBGOAL_THEN
              `((\u. vsum (0..n) (\i. f i u * (z - u) pow i / Cx (&(FACT i))))
                   has_complex_derivative
                   vsum (0..n) (\i. f i u * (-- Cx(&i) * (z - u) pow (i - 1)) /
                                            Cx(&(FACT i)) +
                                    f (i + 1) u * (z - u) pow i / Cx (&(FACT i))))
                  (at u within s)`
              MP_TAC, hyp, hyp2, hyp3, fact, first2, second;
            thus segment [w,z] SUBSET s by ASM_MESON_TAC [CONVEX_CONTAINS_SEGMENT], hyp, hyp2, hyp3, fact;
          end;
          exists s.
              ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) has_complex_derivative
               f (n + 1) u * (z - u) pow n / Cx (&(FACT n)))
              (at u within s) /\
              segment [w,z] SUBSET s [sufficient9] by EXISTS_TAC `s:complex->bool`, hyp, hyp2, hyp3, fact, sufficient10;
        qed by MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_WITHIN_SUBSET, sufficient9;
        thus norm (f (n + 1) u * (z - u) pow n / Cx (&(FACT n))) <=
        B * norm (z - w) pow n / &(FACT n)
        proof
          &0 <= norm (z - u) /\ norm (z - u) <= norm (z - w) [sufficient8] by (REWRITE_TAC [NORM_POS_LE] THEN ASM_MESON_TAC [SEGMENT_BOUND; NORM_SUB]), hyp, hyp2, hyp3, fact;
          norm (z - u) pow n <= norm (z - w) pow n [sufficient7] by MATCH_MP_TAC REAL_POW_LE2, sufficient8;
          norm (z - u) pow n / &(FACT n) <= norm (z - w) pow n / &(FACT n) [sufficient6] by ASM_SIMP_TAC [REAL_LE_DIV2_EQ; REAL_OF_NUM_LT; FACT_LT], hyp, hyp2, hyp3, fact, sufficient7;
          &0 <= norm (f (n + 1) u) /\
          norm (f (n + 1) u) <= B /\
          &0 <= norm (z - u) pow n / &(FACT n) /\
          norm (z - u) pow n / &(FACT n) <= norm (z - w) pow n / &(FACT n) [sufficient5] by ASM_SIMP_TAC [REAL_LE_DIV; NORM_POS_LE; REAL_POS; REAL_POW_LE], hyp, hyp2, hyp3, fact, sufficient6;
          norm (f (n + 1) u) * norm (z - u) pow n / &(FACT n) <=
          B * norm (z - w) pow n / &(FACT n) [sufficient4] by MATCH_MP_TAC REAL_LE_MUL2, sufficient5;
        qed by REWRITE_TAC
          [COMPLEX_NORM_MUL;
          COMPLEX_NORM_DIV;
          COMPLEX_NORM_CX;
          COMPLEX_NORM_POW;
          REAL_ABS_NUM], sufficient4;
      end;
    end;
    forall x.
        x IN segment [w,z]
        ==> ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) has_complex_derivative
             f (n + 1) x * (z - x) pow n / Cx (&(FACT n)))
            (at x within segment [w,z]) /\
            norm (f (n + 1) x * (z - x) pow n / Cx (&(FACT n))) <=
            B * norm (z - w) pow n / &(FACT n) [sufficient2] by X_GEN_TAC `u:complex`, hyp, hyp2, sufficient3;
  qed by ASM_REWRITE_TAC [CONVEX_SEGMENT], hyp, hyp2, sufficient2;
  (forall x y.
       x IN segment [w,z] /\ y IN segment [w,z]
       ==> norm
           ((\w.
                 vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i))))
            x -
            (\w.
                 vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i))))
            y) <=
           (B * norm (z - w) pow n / &(FACT n)) * norm (x - y))
  ==> norm
      (f 0 z - vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) <=
      B * norm (z - w) pow (n + 1) / &(FACT n) [second2]
  proof
    (z IN segment [w,z] /\ w IN segment [w,z]) [first3] by ASM_REWRITE_TAC [ENDS_IN_SEGMENT];
    norm
    ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) z -
     (\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) w) <=
    (B * norm (z - w) pow n / &(FACT n)) * norm (z - w)
    ==> norm
        (f 0 z - vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) <=
        B * norm (z - w) pow (n + 1) / &(FACT n) [second3]
    proof
      norm
      (vsum (0..n) (\i. f i z * (z - z) pow i / Cx (&(FACT i))) -
       vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) =
      norm (f 0 z - vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) [first4]
      proof
        0 IN 0 + 1..n
        ==> (\i. f i z * (z - z) pow i / Cx (&(FACT i))) 0 = vec 0 [base]
        proof
          0 IN 0 + 1..n ==> f 0 z * Cx (&1) * inv (Cx (&(FACT 0))) = Cx (&0) [sufficient44] by (REWRITE_TAC [IN_NUMSEG] THEN ARITH_TAC), hyp, hyp2;
        qed by ASM_REWRITE_TAC
          [complex_pow;
          complex_div;
          COMPLEX_MUL_LZERO;
          COMPLEX_MUL_RZERO;
          COMPLEX_SUB_REFL;
          COMPLEX_VEC_0], hyp, hyp2, sufficient44;
        now [step]
          let x be num;
          thus SUC x IN 0 + 1..n
          ==> (\i. f i z * (z - z) pow i / Cx (&(FACT i))) (SUC x) = vec 0 by ASM_REWRITE_TAC
            [complex_pow;
            complex_div;
            COMPLEX_MUL_LZERO;
            COMPLEX_MUL_RZERO;
            COMPLEX_SUB_REFL;
            COMPLEX_VEC_0];
        end;
        forall x.
            x IN 0 + 1..n
            ==> (\i. f i z * (z - z) pow i / Cx (&(FACT i))) x = vec 0 [sufficient43] by INDUCT_TAC, base, step;
        vsum (0 + 1..n) (\i. f i z * (z - z) pow i / Cx (&(FACT i))) = vec 0 [sufficient42] by MATCH_MP_TAC VSUM_EQ_0, sufficient43;
        vsum (0 + 1..n) (\i. f i z * (z - z) pow i / Cx (&(FACT i))) = Cx (&0) [sufficient41] by REWRITE_TAC [GSYM COMPLEX_VEC_0], sufficient42;
        f 0 z * Cx (&1) +
        vsum (0 + 1..n) (\i. f i z * (z - z) pow i / Cx (&(FACT i))) =
        f 0 z [sufficient40] by REWRITE_TAC
          [SIMPLE_COMPLEX_ARITH `x * Cx(&1) + y = x <=> y = Cx(&0)`], sufficient41;
        vsum (0..n) (\i. f i z * (z - z) pow i / Cx (&(FACT i))) = f 0 z [sufficient39] by SIMP_TAC [VSUM_CLAUSES_LEFT; LE_0; complex_pow; FACT; COMPLEX_DIV_1], hyp, hyp2, sufficient40;
        (-) (vsum (0..n) (\i. f i z * (z - z) pow i / Cx (&(FACT i)))) =
        (-) (f 0 z) [sufficient38] by AP_TERM_TAC, sufficient39;
        vsum (0..n) (\i. f i z * (z - z) pow i / Cx (&(FACT i))) -
        vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i))) =
        f 0 z - vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i))) [sufficient37] by AP_THM_TAC, hyp, hyp2, sufficient38;
      qed by AP_TERM_TAC, sufficient37;
      (B * norm (z - w) pow n / &(FACT n)) * norm (z - w) =
      B * norm (z - w) pow (n + 1) / &(FACT n) [second4] by (REWRITE_TAC [REAL_POW_ADD; real_div; REAL_POW_1] THEN REAL_ARITH_TAC), hyp, hyp2;
      norm
      (vsum (0..n) (\i. f i z * (z - z) pow i / Cx (&(FACT i))) -
       vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) <=
      (B * norm (z - w) pow n / &(FACT n)) * norm (z - w) <=>
      norm (f 0 z - vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) <=
      B * norm (z - w) pow (n + 1) / &(FACT n) [sufficient36] by BINOP_TAC, hyp, hyp2, first4, second4;
      norm
      (vsum (0..n) (\i. f i z * (z - z) pow i / Cx (&(FACT i))) -
       vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) <=
      (B * norm (z - w) pow n / &(FACT n)) * norm (z - w)
      ==> norm
          (f 0 z - vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) <=
          B * norm (z - w) pow (n + 1) / &(FACT n) [sufficient35] by MATCH_MP_TAC EQ_IMP, sufficient36;
    qed by ASM_REWRITE_TAC [ENDS_IN_SEGMENT], hyp, hyp2, sufficient35;
    (z IN segment [w,z] /\ w IN segment [w,z]
     ==> norm
         ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) z -
          (\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) w) <=
         (B * norm (z - w) pow n / &(FACT n)) * norm (z - w))
    ==> norm
        (f 0 z - vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) <=
        B * norm (z - w) pow (n + 1) / &(FACT n) [sufficient34] by ANTS_TAC, hyp, hyp2, first3, second3;
  qed by DISCH_THEN
    ((o) MP_TAC (SPECL [`z:complex`; `w:complex`])), hyp, hyp2, sufficient34;
  (convex (segment [w,z]) /\
   (forall x.
        x IN segment [w,z]
        ==> ((\w.
                  vsum (0..n)
                  (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) has_complex_derivative
             (\w. f (n + 1) w * (z - w) pow n / Cx (&(FACT n))) x)
            (at x within segment [w,z]) /\
            norm ((\w. f (n + 1) w * (z - w) pow n / Cx (&(FACT n))) x) <=
            B * norm (z - w) pow n / &(FACT n))
   ==> (forall x y.
            x IN segment [w,z] /\ y IN segment [w,z]
            ==> norm
                ((\w.
                      vsum (0..n)
                      (\i. f i w * (z - w) pow i / Cx (&(FACT i))))
                 x -
                 (\w.
                      vsum (0..n)
                      (\i. f i w * (z - w) pow i / Cx (&(FACT i))))
                 y) <=
                (B * norm (z - w) pow n / &(FACT n)) * norm (x - y)))
  ==> norm
      (f 0 z - vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) <=
      B * norm (z - w) pow (n + 1) / &(FACT n) [sufficient] by ANTS_TAC, hyp, hyp2, first, second2;
qed by MP_TAC
  (SPECL
     [`(\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx(&(FACT i))))`;
     `\w. (f:num->complex->complex) (n + 1) w *
         (z - w) pow n / Cx(&(FACT n))`;
     `segment[w:complex,z]`;
     `B * norm(z - w:complex) pow n / &(FACT n)`]
     COMPLEX_DIFFERENTIABLE_BOUND), hyp, hyp2, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The simplest special case.                                                *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_MVT = Miz3_inline.prove
 (`!f f' s B.
        convex s /\
        (!z. z IN s ==> (f has_complex_derivative f' z) (at z within s)) /\
        (!z. z IN s ==> norm (f' z) <= B)
        ==> !w z. w IN s /\ z IN s ==> norm (f z - f w) <= B * norm (z - w)`,
  ("@binding:Multivariate/canal.ml:2566:4:COMPLEX_MVT:0", {miz|forall f f' s B.
    convex s /\
    (forall z.
         z IN s ==> (f has_complex_derivative f' z) (at z within s)) /\
    (forall z. z IN s ==> norm (f' z) <= B)
    ==> (forall w z.
             w IN s /\ z IN s ==> norm (f z - f w) <= B * norm (z - w))
proof
  let f f' be real^2->real^2;
  let s be real^2->bool;
  let B be real;
  assume convex s /\
  (forall z. z IN s ==> (f has_complex_derivative f' z) (at z within s)) /\
  (forall z. z IN s ==> norm (f' z) <= B) [hyp];
  let w z be real^2;
  assume w IN s /\ z IN s [hyp2];
  (convex s /\
   (forall i x.
        x IN s /\ i = 0
        ==> (f has_complex_derivative f' x) (at x within s)) /\
   (forall x. x IN s ==> norm (f' x) <= B)
   ==> (forall w z.
            w IN s /\ z IN s
            ==> norm (f z - f w * (z - w) pow 0 / Cx (&(FACT 0))) <=
                B * norm (z - w) pow 1 / &(FACT 0)))
  ==> norm (f z - f w) <= B * norm (z - w) [sufficient2] by (REWRITE_TAC [complex_pow; REAL_POW_1; FACT; REAL_DIV_1] THEN ASM_SIMP_TAC [COMPLEX_DIV_1; COMPLEX_MUL_RID]), hyp, hyp2;
  (convex s /\
   (forall i x.
        x IN s /\ i <= 0
        ==> ((\n. if n = 0 then f else f') i has_complex_derivative
             (\n. if n = 0 then f else f') (i + 1) x)
            (at x within s)) /\
   (forall x.
        x IN s ==> norm ((\n. if n = 0 then f else f') (0 + 1) x) <= B)
   ==> (forall w z.
            w IN s /\ z IN s
            ==> norm
                ((\n. if n = 0 then f else f') 0 z -
                 vsum (0..0)
                 (\i.
                      (\n. if n = 0 then f else f') i w *
                      (z - w) pow i / Cx (&(FACT i)))) <=
                B * norm (z - w) pow (0 + 1) / &(FACT 0)))
  ==> norm (f z - f w) <= B * norm (z - w) [sufficient] by SIMP_TAC [NUMSEG_SING; VSUM_SING; LE; ARITH], hyp, hyp2, sufficient2;
qed by MP_TAC
  (SPECL
     [`(\n. if n = 0 then f else f'):num->complex->complex`;
     `0`;
     `s:complex->bool`;
     `B:real`] COMPLEX_TAYLOR), hyp, hyp2, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Something more like the traditional MVT for real components.              *)
(* Could, perhaps should, sharpen this to derivatives inside the segment.    *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_MVT_LINE = Miz3_inline.prove
 (`!f f' w z.
        (!u. u IN segment[w,z]
             ==> (f has_complex_derivative f'(u)) (at u))
        ==> ?u. u IN segment[w,z] /\ Re(f z) - Re(f w) = Re(f'(u) * (z - w))`,
  ("@binding:Multivariate/canal.ml:2584:4:COMPLEX_MVT_LINE:0", {miz|forall f f' w z.
    (forall u.
         u IN segment [w,z] ==> (f has_complex_derivative f' u) (at u))
    ==> (exists u.
             u IN segment [w,z] /\
             Re (f z) - Re (f w) = Re (f' u * (z - w)))
proof
  let f f' be real^2->real^2;
  let w z be real^2;
  assume forall u. u IN segment [w,z] ==> (f has_complex_derivative f' u) (at u) [hyp];
  drop (vec 0) <= drop (vec 1) /\
  (forall x.
       x IN interval [vec 0,vec 1]
       ==> ((lift o Re) o f o (\t. (&1 - drop t) % w + drop t % z) has_derivative
            (\u.
                 (lift o Re) o
                 (\h. f' ((&1 - drop u) % w + drop u % z) * h) o
                 (\t. drop t % (z - w)))
            x)
           (at x within interval [vec 0,vec 1])) [first]
  proof
    now [sufficient3]
      let t be real^1;
      thus t IN interval [vec 0,vec 1]
      ==> ((lift o Re) o f o (\t. (&1 - drop t) % w + drop t % z) has_derivative
           (lift o Re) o
           (\h. f' ((&1 - drop t) % w + drop t % z) * h) o
           (\t. drop t % (z - w)))
          (at t within interval [vec 0,vec 1])
      proof
        assume (t IN interval [vec 0,vec 1]) [hyp2];
        (f o (\t. (&1 - drop t) % w + drop t % z) has_derivative
         (\h. f' ((&1 - drop t) % w + drop t % z) * h) o (\t. drop t % (z - w)))
        (at t) /\
        (lift o Re has_derivative lift o Re)
        (at ((f o (\t. (&1 - drop t) % w + drop t % z)) t)) [sufficient5]
        proof
          thus (f o (\t. (&1 - drop t) % w + drop t % z) has_derivative
           (\h. f' ((&1 - drop t) % w + drop t % z) * h) o (\t. drop t % (z - w)))
          (at t)
          proof
            ((\t. (&1 - drop t) % w + drop t % z) has_derivative
             (\t. drop t % (z - w)))
            (at t) /\
            (f has_derivative (\h. f' ((&1 - drop t) % w + drop t % z) * h))
            (at ((\t. (&1 - drop t) % w + drop t % z) t)) [sufficient7]
            proof
              thus ((\t. (&1 - drop t) % w + drop t % z) has_derivative
               (\t. drop t % (z - w)))
              (at t)
              proof
                (forall x y.
                     (drop x + drop y) % (z - w) = drop x % (z - w) + drop y % (z - w)) /\
                (forall c x. (c * drop x) % (z - w) = c % drop x % (z - w)) [sufficient18]
                proof
                  thus forall x y.
                      (drop x + drop y) % (z - w) = drop x % (z - w) + drop y % (z - w) by VECTOR_ARITH_TAC, hyp, hyp2;
                  thus forall c x. (c * drop x) % (z - w) = c % drop x % (z - w) by VECTOR_ARITH_TAC, hyp, hyp2;
                end;
                linear (\t. drop t % (z - w)) [sufficient17] by REWRITE_TAC [linear; DROP_ADD; DROP_CMUL], sufficient18;
                ((\t. drop t % (z - w)) has_derivative (\t. drop t % (z - w))) (at t) [sufficient16] by MATCH_MP_TAC HAS_DERIVATIVE_LINEAR, sufficient17;
                ((\t. w) has_derivative (\t. vec 0)) (at t) /\
                ((\t. drop t % (z - w)) has_derivative (\t. drop t % (z - w))) (at t) [sufficient15] by REWRITE_TAC [HAS_DERIVATIVE_CONST], sufficient16;
                ((\t. w + drop t % (z - w)) has_derivative
                 (\t. vec 0 + drop t % (z - w)))
                (at t) [sufficient14] by MATCH_MP_TAC HAS_DERIVATIVE_ADD, sufficient15;
                ((\t. w + drop t % (z - w)) has_derivative (\t. drop t % (z - w)))
                (at t) [sufficient13] by GEN_REWRITE_TAC ((o) ((o) RATOR_CONV RAND_CONV) ABS_CONV)
                  [GSYM VECTOR_ADD_LID], hyp, hyp2, sufficient14;
              qed by REWRITE_TAC
                [VECTOR_ARITH `(&1 - t) % w + t % z = w + t % (z - w)`], sufficient13;
              thus (f has_derivative (\h. f' ((&1 - drop t) % w + drop t % z) * h))
              (at ((\t. (&1 - drop t) % w + drop t % z) t))
              proof
                exists u.
                    (&0 <= u /\ u <= &1) /\
                    (&1 - drop t) % w + drop t % z = (&1 - u) % w + u % z [sufficient10]
                proof
                  take drop t;
                  drop (vec 0) <= drop t /\ drop t <= drop (vec 1)
                  ==> &0 <= drop t /\ drop t <= &1 [sufficient12] by REWRITE_TAC [DROP_VEC];
                  &0 <= drop t /\ drop t <= &1 [sufficient11] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN_INTERVAL_1])), hyp2, sufficient12;
                qed by ASM_REWRITE_TAC [], hyp2, sufficient11;
                ((&1 - drop t) % w + drop t % z IN segment [w,z]) [sufficient9] by ASM_REWRITE_TAC [segment; IN_ELIM_THM], hyp2, sufficient10;
                (f has_complex_derivative f' ((&1 - drop t) % w + drop t % z))
                (at ((&1 - drop t) % w + drop t % z)) [sufficient8] by FIRST_X_ASSUM MATCH_MP_TAC, hyp, hyp2, sufficient9;
              qed by REWRITE_TAC [GSYM has_complex_derivative], sufficient8;
            end;
          qed by MATCH_MP_TAC DIFF_CHAIN_AT, sufficient7;
          thus (lift o Re has_derivative lift o Re)
          (at ((f o (\t. (&1 - drop t) % w + drop t % z)) t))
          proof
            linear (lift o Re) [sufficient6] by REWRITE_TAC [linear; LIFT_ADD; RE_ADD; LIFT_CMUL; RE_CMUL; o_DEF];
          qed by MATCH_MP_TAC HAS_DERIVATIVE_LINEAR, sufficient6;
        end;
        ((lift o Re) o f o (\t. (&1 - drop t) % w + drop t % z) has_derivative
         (lift o Re) o
         (\h. f' ((&1 - drop t) % w + drop t % z) * h) o
         (\t. drop t % (z - w)))
        (at t) [sufficient4] by MATCH_MP_TAC DIFF_CHAIN_AT, sufficient5;
      qed by MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN, sufficient4;
    end;
    forall x.
        x IN interval [vec 0,vec 1]
        ==> ((lift o Re) o f o (\t. (&1 - drop t) % w + drop t % z) has_derivative
             (lift o Re) o
             (\h. f' ((&1 - drop x) % w + drop x % z) * h) o
             (\t. drop t % (z - w)))
            (at x within interval [vec 0,vec 1]) [sufficient2] by X_GEN_TAC `t:real^1`, hyp, sufficient3;
  qed by REWRITE_TAC [DROP_VEC; REAL_POS], sufficient2;
  (exists x.
       x IN interval [vec 0,vec 1] /\
       ((lift o Re) o f o (\t. (&1 - drop t) % w + drop t % z)) (vec 1) -
       ((lift o Re) o f o (\t. (&1 - drop t) % w + drop t % z)) (vec 0) =
       (\u.
            (lift o Re) o
            (\h. f' ((&1 - drop u) % w + drop u % z) * h) o
            (\t. drop t % (z - w)))
       x
       (vec 1 - vec 0))
  ==> (exists u.
           u IN segment [w,z] /\
           Re (f z) - Re (f w) = Re (f' u * (z - w))) [second]
  proof
    now [sufficient23]
      let t be real^1;
      assume (t IN interval [vec 0,vec 1]) [hyp3];
      assume Re (f z) - Re (f w) =
      Re (f' ((&1 - drop t) % w + drop t % z) * (z - w)) [hyp4];
      thus exists u.
          u IN segment [w,z] /\ Re (f z) - Re (f w) = Re (f' u * (z - w))
      proof
        take (&1 - drop t) % w + drop t % z;
        exists u.
            (&0 <= u /\ u <= &1) /\
            (&1 - drop t) % w + drop t % z = (&1 - u) % w + u % z [sufficient24]
        proof
          take drop t;
          drop (vec 0) <= drop t /\ drop t <= drop (vec 1)
          ==> &0 <= drop t /\ drop t <= &1 [sufficient26] by REWRITE_TAC [DROP_VEC];
          &0 <= drop t /\ drop t <= &1 [sufficient25] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN_INTERVAL_1])), hyp, hyp3, hyp4, sufficient26;
        qed by ASM_REWRITE_TAC [], hyp, hyp3, hyp4, sufficient25;
      qed by ASM_REWRITE_TAC [segment; IN_ELIM_THM], hyp, hyp3, hyp4, sufficient24;
    end;
    (exists x.
         x IN interval [vec 0,vec 1] /\
         Re (f z) - Re (f w) =
         Re (f' ((&1 - drop x) % w + drop x % z) * (z - w)))
    ==> (exists u.
             u IN segment [w,z] /\
             Re (f z) - Re (f w) = Re (f' u * (z - w))) [sufficient22] by DISCH_THEN (X_CHOOSE_THEN `t:real^1` STRIP_ASSUME_TAC), hyp, sufficient23;
    (exists x.
         x IN interval [vec 0,vec 1] /\
         Re (f (vec 0 + z)) - Re (f (w + vec 0)) =
         Re (f' ((&1 - drop x) % w + drop x % z) * (z - w)))
    ==> (exists u.
             u IN segment [w,z] /\
             Re (f z) - Re (f w) = Re (f' u * (z - w))) [sufficient21] by REWRITE_TAC [VECTOR_ADD_LID; VECTOR_ADD_RID], sufficient22;
    (exists x.
         x IN interval [vec 0,vec 1] /\
         Re (f (&0 % w + &1 % z)) - Re (f (&1 % w + &0 % z)) =
         Re (f' ((&1 - drop x) % w + drop x % z) * &1 % (z - w)))
    ==> (exists u.
             u IN segment [w,z] /\
             Re (f z) - Re (f w) = Re (f' u * (z - w))) [sufficient20] by REWRITE_TAC [VECTOR_MUL_LID; VECTOR_MUL_LZERO], sufficient21;
    (exists x.
         x IN interval [vec 0,vec 1] /\
         Re (f ((&1 - &1) % w + &1 % z)) - Re (f ((&1 - &0) % w + &0 % z)) =
         Re (f' ((&1 - drop x) % w + drop x % z) * &1 % (z - w)))
    ==> (exists u.
             u IN segment [w,z] /\
             Re (f z) - Re (f w) = Re (f' u * (z - w))) [sufficient19] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, sufficient20;
  qed by REWRITE_TAC [o_THM; GSYM LIFT_SUB; LIFT_EQ; DROP_VEC; VECTOR_SUB_RZERO], sufficient19;
  (drop (vec 0) <= drop (vec 1) /\
   (forall x.
        x IN interval [vec 0,vec 1]
        ==> ((lift o Re) o f o (\t. (&1 - drop t) % w + drop t % z) has_derivative
             (\u.
                  (lift o Re) o
                  (\h. f' ((&1 - drop u) % w + drop u % z) * h) o
                  (\t. drop t % (z - w)))
             x)
            (at x within interval [vec 0,vec 1]))
   ==> (exists x.
            x IN interval [vec 0,vec 1] /\
            ((lift o Re) o f o (\t. (&1 - drop t) % w + drop t % z))
            (vec 1) -
            ((lift o Re) o f o (\t. (&1 - drop t) % w + drop t % z))
            (vec 0) =
            (\u.
                 (lift o Re) o
                 (\h. f' ((&1 - drop u) % w + drop u % z) * h) o
                 (\t. drop t % (z - w)))
            x
            (vec 1 - vec 0)))
  ==> (exists u.
           u IN segment [w,z] /\
           Re (f z) - Re (f w) = Re (f' u * (z - w))) [sufficient] by ANTS_TAC, hyp, first, second;
qed by MP_TAC
  (ISPECL
     [`(lift o Re) o (f:complex->complex) o
     (\t. (&1 - drop t) % w + drop t % z)`;
     `\u. (lift o Re) o
         (\h. (f':complex->complex)((&1 - drop u) % w + drop u % z) * h) o
         (\t. drop t % (z - w))`;
     `vec 0:real^1`;
     `vec 1:real^1`] MVT_VERY_SIMPLE), hyp, sufficient;
|miz}));;

let COMPLEX_TAYLOR_MVT = Miz3_inline.prove
 (`!f w z n.
    (!i x. x IN segment[w,z] /\ i <= n
           ==> ((f i) has_complex_derivative f (i + 1) x) (at x))
    ==> ?u. u IN segment[w,z] /\
            Re(f 0 z) =
            Re(vsum (0..n) (\i. f i w * (z - w) pow i / Cx(&(FACT i))) +
               (f (n + 1) u * (z - u) pow n / Cx (&(FACT n))) * (z - w))`,
  ("@binding:Multivariate/canal.ml:2629:4:COMPLEX_TAYLOR_MVT:0", {miz|forall f w z n.
    (forall i x.
         x IN segment [w,z] /\ i <= n
         ==> (f i has_complex_derivative f (i + 1) x) (at x))
    ==> (exists u.
             u IN segment [w,z] /\
             Re (f 0 z) =
             Re
             (vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i))) +
              (f (n + 1) u * (z - u) pow n / Cx (&(FACT n))) * (z - w)))
proof
  let f be num->real^2->real^2;
  let w z be real^2;
  let n be num;
  assume forall i x.
      x IN segment [w,z] /\ i <= n
      ==> (f i has_complex_derivative f (i + 1) x) (at x) [hyp];
  forall u.
      u IN segment [w,z]
      ==> ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) has_complex_derivative
           (\w. f (n + 1) w * (z - w) pow n / Cx (&(FACT n))) u)
          (at u) [first]
  proof
    forall u.
        u IN segment [w,z]
        ==> ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) has_complex_derivative
             f (n + 1) u * (z - u) pow n / Cx (&(FACT n)))
            (at u) [sufficient2]
    proof
      let u be real^2;
      assume (u IN segment [w,z]) [hyp2];
      ((\u. vsum (0..n) (\i. f i u * (z - u) pow i / Cx (&(FACT i)))) has_complex_derivative
       vsum (0..n)
       (\i.
            f i u * (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)) +
            f (i + 1) u * (z - u) pow i / Cx (&(FACT i))))
      (at u) [first2]
      proof
        forall i.
            0 <= i /\ i <= n
            ==> ((\u. f i u * (z - u) pow i / Cx (&(FACT i))) has_complex_derivative
                 f i u * (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)) +
                 f (i + 1) u * (z - u) pow i / Cx (&(FACT i)))
                (at u) [sufficient4]
        proof
          let i be num;
          assume 0 <= i /\ i <= n [hyp3];
          (Cx (&i) * (z - u) pow (i - 1) * (Cx (&0) - Cx (&1))) / Cx (&(FACT i)) =
          (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)) [sufficient10] by (REWRITE_TAC [complex_div] THEN CONV_TAC COMPLEX_RING), hyp, hyp2, hyp3;
          ((\u. (z - u) pow i / Cx (&(FACT i))) has_complex_derivative
           (Cx (&i) * (z - u) pow (i - 1) * (Cx (&0) - Cx (&1))) / Cx (&(FACT i))) =
          ((\u. (z - u) pow i / Cx (&(FACT i))) has_complex_derivative
           (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i))) [sufficient9] by AP_TERM_TAC, sufficient10;
          ((\u. (z - u) pow i / Cx (&(FACT i))) has_complex_derivative
           (Cx (&i) * (z - u) pow (i - 1) * (Cx (&0) - Cx (&1))) / Cx (&(FACT i)))
          (at u) <=>
          ((\u. (z - u) pow i / Cx (&(FACT i))) has_complex_derivative
           (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)))
          (at u) [sufficient8] by AP_THM_TAC, hyp, hyp2, hyp3, sufficient9;
          ((\u. (z - u) pow i / Cx (&(FACT i))) has_complex_derivative
           (Cx (&i) * (z - u) pow (i - 1) * (Cx (&0) - Cx (&1))) / Cx (&(FACT i)))
          (at u)
          ==> ((\u. (z - u) pow i / Cx (&(FACT i))) has_complex_derivative
               (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)))
              (at u) [sufficient7] by MATCH_MP_TAC EQ_IMP, sufficient8;
          ((\u. (z - u) pow i / Cx (&(FACT i))) has_complex_derivative
           (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)))
          (at u) [sufficient6] by W ((o) ((o) MP_TAC COMPLEX_DIFF_CONV) snd), hyp, hyp2, hyp3, sufficient7;
          ((\u. f i u) has_complex_derivative f (i + 1) u) (at u) /\
          ((\u. (z - u) pow i / Cx (&(FACT i))) has_complex_derivative
           (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)))
          (at u) [sufficient5] by ASM_SIMP_TAC [ETA_AX], hyp, hyp2, hyp3, sufficient6;
        qed by MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_MUL_AT, sufficient5;
        FINITE (0..n) /\
        (forall i.
             i IN 0..n
             ==> ((\i u. f i u * (z - u) pow i / Cx (&(FACT i))) i has_complex_derivative
                  (\i.
                       f i u *
                       (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)) +
                       f (i + 1) u * (z - u) pow i / Cx (&(FACT i)))
                  i)
                 (at u)) [sufficient3] by REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG], sufficient4;
      qed by MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM, sufficient3;
      ((\u. vsum (0..n) (\i. f i u * (z - u) pow i / Cx (&(FACT i)))) has_complex_derivative
       vsum (0..n)
       (\i.
            f i u * (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)) +
            f (i + 1) u * (z - u) pow i / Cx (&(FACT i))))
      (at u)
      ==> ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) has_complex_derivative
           f (n + 1) u * (z - u) pow n / Cx (&(FACT n)))
          (at u) [second]
      proof
        --(f 0 u * Cx (&0) * (z - u) pow (0 - 1) * inv (Cx (&1))) -
        --(f (SUC n) u * (z - u) pow n * inv (Cx (&(FACT n)))) =
        f (SUC n) u * (z - u) pow n * inv (Cx (&(FACT n))) [sufficient25] by (REWRITE_TAC [COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_NEG_0] THEN CONV_TAC COMPLEX_RING), hyp, hyp2;
        --(f 0 u * vec 0 * (z - u) pow (0 - 1) * inv (Cx (&1))) -
        --(f (SUC n) u * (z - u) pow n * inv (Cx (&(FACT n)))) +
        vec 0 =
        f (SUC n) u * (z - u) pow n * inv (Cx (&(FACT n))) [sufficient24] by REWRITE_TAC [COMPLEX_VEC_0; COMPLEX_ADD_RID], sufficient25;
        --(f 0 u * Cx (&0) * (z - u) pow (0 - 1) * inv (Cx (&1))) -
        --(f (SUC n) u * (z - u) pow n * inv (Cx (&(FACT n)))) +
        vsum (0..n)
        (\i.
             --(f (SUC i) u * (z - u) pow i * inv (Cx (&(FACT i)))) +
             f (SUC i) u * (z - u) pow i * inv (Cx (&(FACT i)))) =
        f (SUC n) u * (z - u) pow n * inv (Cx (&(FACT n))) [sufficient23] by REWRITE_TAC [COMPLEX_ADD_LINV; GSYM COMPLEX_VEC_0; VSUM_0], sufficient24;
        f 0 u * --Cx (&0) * (z - u) pow (0 - 1) * inv (Cx (&1)) -
        f (SUC n) u * --Cx (&1) * (z - u) pow n * inv (Cx (&(FACT n))) +
        vsum (0..n)
        (\i.
             f (SUC i) u * --Cx (&1) * (z - u) pow i * inv (Cx (&(FACT i))) +
             f (SUC i) u * (z - u) pow i * inv (Cx (&(FACT i)))) =
        f (SUC n) u * (z - u) pow n * inv (Cx (&(FACT n))) [sufficient22] by REWRITE_TAC [COMPLEX_MUL_LNEG; COMPLEX_MUL_RNEG; COMPLEX_MUL_LID], sufficient23;
        f 0 u * --Cx (&0) * (z - u) pow (0 - 1) * inv (Cx (&1)) -
        f (SUC n) u *
        --(Cx (&n + &1) * inv (Cx (&n + &1))) *
        (z - u) pow n *
        inv (Cx (&(FACT n))) +
        vsum (0..n)
        (\i.
             f (SUC i) u *
             --(Cx (&i + &1) * inv (Cx (&i + &1))) *
             (z - u) pow i *
             inv (Cx (&(FACT i))) +
             f (SUC i) u * (z - u) pow i * inv (Cx (&(FACT i)))) =
        f (SUC n) u * (z - u) pow n * inv (Cx (&(FACT n))) [sufficient21] by SIMP_TAC
          [COMPLEX_MUL_RINV; CX_INJ; REAL_ARITH `~(&n + &1 = &0)`], hyp, hyp2, sufficient22;
        f 0 u * --Cx (&0) * (z - u) pow (0 - 1) * inv (Cx (&1)) -
        f (SUC n) u *
        --Cx (&n + &1) *
        (z - u) pow n *
        inv (Cx (&n + &1)) *
        inv (Cx (&(FACT n))) +
        vsum (0..n)
        (\i.
             f (SUC i) u *
             --Cx (&i + &1) *
             (z - u) pow i *
             inv (Cx (&i + &1)) *
             inv (Cx (&(FACT i))) +
             f (SUC i) u * (z - u) pow i * inv (Cx (&(FACT i)))) =
        f (SUC n) u * (z - u) pow n * inv (Cx (&(FACT n))) [sufficient20] by REWRITE_TAC
          [COMPLEX_RING
             `--a * b * inv a * c:complex = --(a * inv a) * b * c`], sufficient21;
        f 0 u * (--Cx (&0) * (z - u) pow (0 - 1)) / Cx (&1) -
        f (SUC n) u *
        (--Cx (&n + &1) * (z - u) pow n) / (Cx (&n + &1) * Cx (&(FACT n))) +
        vsum (0..n)
        (\i.
             f (SUC i) u *
             (--Cx (&i + &1) * (z - u) pow i) / (Cx (&i + &1) * Cx (&(FACT i))) +
             f (SUC i) u * (z - u) pow i / Cx (&(FACT i))) =
        f (SUC n) u * (z - u) pow n / Cx (&(FACT n)) [sufficient19] by REWRITE_TAC [complex_div; COMPLEX_INV_MUL; GSYM COMPLEX_MUL_ASSOC], sufficient20;
        f 0 u * (--Cx (&0) * (z - u) pow (0 - 1)) / Cx (&1) -
        f (SUC n) u *
        (--Cx (&(SUC n)) * (z - u) pow n) / Cx (&(SUC n * FACT n)) +
        vsum (0..n)
        (\i.
             f (SUC i) u *
             (--Cx (&(SUC i)) * (z - u) pow i) / Cx (&(SUC i * FACT i)) +
             f (SUC i) u * (z - u) pow i / Cx (&(FACT i))) =
        f (SUC n) u * (z - u) pow n / Cx (&(FACT n)) [sufficient18] by REWRITE_TAC [GSYM REAL_OF_NUM_SUC; GSYM REAL_OF_NUM_MUL; CX_MUL], sufficient19;
        f 0 u * (--Cx (&0) * (z - u) pow (0 - 1)) / Cx (&(FACT 0)) -
        f (n + 1) u * (--Cx (&(n + 1)) * (z - u) pow n) / Cx (&(FACT (n + 1))) +
        vsum (0..n)
        (\i.
             f (i + 1) u *
             (--Cx (&(i + 1)) * (z - u) pow i) / Cx (&(FACT (i + 1))) +
             f (i + 1) u * (z - u) pow i / Cx (&(FACT i))) =
        f (n + 1) u * (z - u) pow n / Cx (&(FACT n)) [sufficient17] by REWRITE_TAC [GSYM ADD1; FACT], sufficient18;
        f 0 u * (--Cx (&0) * (z - u) pow (0 - 1)) / Cx (&(FACT 0)) -
        f (n + 1) u *
        (--Cx (&(n + 1)) * (z - u) pow ((n + 1) - 1)) / Cx (&(FACT (n + 1))) +
        vsum (0..n)
        (\i.
             f (i + 1) u *
             (--Cx (&(i + 1)) * (z - u) pow ((i + 1) - 1)) /
             Cx (&(FACT (i + 1))) +
             f (i + 1) u * (z - u) pow i / Cx (&(FACT i))) =
        f (n + 1) u * (z - u) pow n / Cx (&(FACT n)) [sufficient16] by REWRITE_TAC [ADD_SUB], sufficient17;
        ((\i. f i u * (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i))) 0 -
         (\i. f i u * (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)))
         (n + 1) +
         vsum (0..n)
         (\i.
              (\i. f i u * (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)))
              (i + 1))) +
        vsum (0..n) (\i. f (i + 1) u * (z - u) pow i / Cx (&(FACT i))) =
        f (n + 1) u * (z - u) pow n / Cx (&(FACT n)) [sufficient15] by REWRITE_TAC [GSYM VSUM_ADD_NUMSEG; GSYM COMPLEX_ADD_ASSOC], sufficient16;
        vsum (0..n)
        (\i. f i u * (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i))) +
        vsum (0..n) (\i. f (i + 1) u * (z - u) pow i / Cx (&(FACT i))) =
        f (n + 1) u * (z - u) pow n / Cx (&(FACT n)) [sufficient14] by exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!f:num->real^N.\\n          vsum (0..n) f = f 0 - f (n + 1) + vsum (0..n) (\\\\i. f (i + 1))\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (REWRITE_TAC\n                           [GSYM\n                              (REWRITE_CONV [o_DEF]\n                                 (parse_term \"(f:num->real^N) o (\\\\i. i + 1)\"))])\n                        (ASM_SIMP_TAC\n                           [GSYM VSUM_IMAGE; EQ_ADD_RCANCEL; FINITE_NUMSEG]))\n                     (REWRITE_TAC [GSYM NUMSEG_OFFSET_IMAGE]))\n                  (SIMP_TAC [VSUM_CLAUSES_LEFT; LE_0]))\n               (REWRITE_TAC [VSUM_CLAUSES_NUMSEG; GSYM ADD1]))\n            (REWRITE_TAC [ARITH; ARITH_RULE (parse_term \"1 <= SUC n\")]))\n         VECTOR_ARITH_TAC)) in\nGEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [lemma]", hyp, hyp2, sufficient15;
        vsum (0..n)
        (\i.
             f i u * (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)) +
             f (i + 1) u * (z - u) pow i / Cx (&(FACT i))) =
        f (n + 1) u * (z - u) pow n / Cx (&(FACT n)) [sufficient13] by REWRITE_TAC [VSUM_ADD_NUMSEG], sufficient14;
        ((\u. vsum (0..n) (\i. f i u * (z - u) pow i / Cx (&(FACT i)))) has_complex_derivative
         vsum (0..n)
         (\i.
              f i u * (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)) +
              f (i + 1) u * (z - u) pow i / Cx (&(FACT i)))) =
        ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) has_complex_derivative
         f (n + 1) u * (z - u) pow n / Cx (&(FACT n))) [sufficient12] by AP_TERM_TAC, sufficient13;
        ((\u. vsum (0..n) (\i. f i u * (z - u) pow i / Cx (&(FACT i)))) has_complex_derivative
         vsum (0..n)
         (\i.
              f i u * (--Cx (&i) * (z - u) pow (i - 1)) / Cx (&(FACT i)) +
              f (i + 1) u * (z - u) pow i / Cx (&(FACT i))))
        (at u) <=>
        ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) has_complex_derivative
         f (n + 1) u * (z - u) pow n / Cx (&(FACT n)))
        (at u) [sufficient11] by AP_THM_TAC, hyp, hyp2, sufficient12;
      qed by MATCH_MP_TAC EQ_IMP, sufficient11;
    qed by SUBGOAL_THEN
      `((\u. vsum (0..n) (\i. f i u * (z - u) pow i / Cx (&(FACT i))))
           has_complex_derivative
           vsum (0..n) (\i. f i u * (-- Cx(&i) * (z - u) pow (i - 1)) /
                                    Cx(&(FACT i)) +
                            f (i + 1) u * (z - u) pow i / Cx (&(FACT i))))
          (at u)`
      MP_TAC, hyp, hyp2, first2, second;
  qed by ASM_REWRITE_TAC [CONVEX_SEGMENT], hyp, sufficient2;
  (exists u.
       u IN segment [w,z] /\
       Re
       ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) z) -
       Re
       ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) w) =
       Re
       ((\w. f (n + 1) w * (z - w) pow n / Cx (&(FACT n))) u * (z - w)))
  ==> (exists u.
           u IN segment [w,z] /\
           Re (f 0 z) =
           Re
           (vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i))) +
            (f (n + 1) u * (z - u) pow n / Cx (&(FACT n))) * (z - w))) [second2]
  proof
    forall u.
        u IN segment [w,z] /\
        Re
        ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) z) -
        Re
        ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) w) =
        Re ((\w. f (n + 1) w * (z - w) pow n / Cx (&(FACT n))) u * (z - w))
        ==> u IN segment [w,z] /\
            Re (f 0 z) =
            Re
            (vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i))) +
             (f (n + 1) u * (z - u) pow n / Cx (&(FACT n))) * (z - w)) [sufficient26]
    proof
      let u be real^2;
      0 + 1 <= 0 /\ 0 <= n
      ==> (\x. Re (f x z * (z - z) pow x / Cx (&(FACT x)))) 0 = &0 [base] by REWRITE_TAC [ARITH];
      now [step]
        let i be num;
        thus 0 + 1 <= SUC i /\ SUC i <= n
        ==> (\x. Re (f x z * (z - z) pow x / Cx (&(FACT x)))) (SUC i) = &0
        proof
          1 <= SUC i /\ SUC i <= n
          ==> Re (f (SUC i) z * (z - z) pow SUC i / Cx (&(FACT (SUC i)))) = &0 [sufficient36] by REWRITE_TAC [COMPLEX_SUB_REFL; complex_pow; complex_div; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; RE_CX];
        qed by REWRITE_TAC [ARITH], sufficient36;
      end;
      forall i.
          0 + 1 <= i /\ i <= n
          ==> (\x. Re (f x z * (z - z) pow x / Cx (&(FACT x)))) i = &0 [sufficient35] by INDUCT_TAC, base, step;
      sum (0 + 1..n) (\x. Re (f x z * (z - z) pow x / Cx (&(FACT x)))) = &0 [sufficient34] by MATCH_MP_TAC SUM_EQ_0_NUMSEG, sufficient35;
      Re (vsum (0 + 1..n) (\i. f i z * (z - z) pow i / Cx (&(FACT i)))) = &0 [sufficient33] by SIMP_TAC [RE_VSUM; FINITE_NUMSEG], hyp, sufficient34;
      Re (f 0 z) =
      Re (f 0 z) +
      Re (vsum (0 + 1..n) (\i. f i z * (z - z) pow i / Cx (&(FACT i)))) [sufficient32] by MATCH_MP_TAC (REAL_ARITH `Re x = &0 ==> y = y + Re x`), sufficient33;
      Re (f 0 z) =
      Re
      (f 0 z * Cx (&1) +
       vsum (0 + 1..n) (\i. f i z * (z - z) pow i / Cx (&(FACT i)))) [sufficient31] by REWRITE_TAC [COMPLEX_MUL_RID; RE_ADD], sufficient32;
      Re (f 0 z) =
      Re (vsum (0..n) (\i. f i z * (z - z) pow i / Cx (&(FACT i)))) [sufficient30] by SIMP_TAC [VSUM_CLAUSES_LEFT; LE_0; complex_pow; FACT; COMPLEX_DIV_1], hyp, sufficient31;
      Re (vsum (0..n) (\i. f i z * (z - z) pow i / Cx (&(FACT i)))) =
      Re (vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) +
      Re ((f (n + 1) u * (z - u) pow n / Cx (&(FACT n))) * (z - w))
      ==> Re (f 0 z) =
          Re (vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) +
          Re ((f (n + 1) u * (z - u) pow n / Cx (&(FACT n))) * (z - w)) [sufficient29] by DISCH_THEN ((o) SUBST1_TAC SYM), hyp, sufficient30;
      Re (vsum (0..n) (\i. f i z * (z - z) pow i / Cx (&(FACT i)))) -
      Re (vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) =
      Re ((f (n + 1) u * (z - u) pow n / Cx (&(FACT n))) * (z - w))
      ==> Re (f 0 z) =
          Re (vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) +
          Re ((f (n + 1) u * (z - u) pow n / Cx (&(FACT n))) * (z - w)) [sufficient28] by REWRITE_TAC [ONCE_REWRITE_RULE [REAL_ADD_SYM] REAL_EQ_SUB_RADD], sufficient29;
      (u IN segment [w,z] ==> u IN segment [w,z]) /\
      (Re ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) z) -
       Re ((\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) w) =
       Re ((\w. f (n + 1) w * (z - w) pow n / Cx (&(FACT n))) u * (z - w))
       ==> Re (f 0 z) =
           Re
           (vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i))) +
            (f (n + 1) u * (z - u) pow n / Cx (&(FACT n))) * (z - w))) [sufficient27] by REWRITE_TAC [RE_ADD], sufficient28;
    qed by MATCH_MP_TAC MONO_AND, sufficient27;
  qed by MATCH_MP_TAC MONO_EXISTS, sufficient26;
  ((forall u.
        u IN segment [w,z]
        ==> ((\w.
                  vsum (0..n)
                  (\i. f i w * (z - w) pow i / Cx (&(FACT i)))) has_complex_derivative
             (\w. f (n + 1) w * (z - w) pow n / Cx (&(FACT n))) u)
            (at u))
   ==> (exists u.
            u IN segment [w,z] /\
            Re
            ((\w.
                  vsum (0..n)
                  (\i. f i w * (z - w) pow i / Cx (&(FACT i))))
            z) -
            Re
            ((\w.
                  vsum (0..n)
                  (\i. f i w * (z - w) pow i / Cx (&(FACT i))))
            w) =
            Re
            ((\w. f (n + 1) w * (z - w) pow n / Cx (&(FACT n))) u *
             (z - w))))
  ==> (exists u.
           u IN segment [w,z] /\
           Re (f 0 z) =
           Re
           (vsum (0..n) (\i. f i w * (z - w) pow i / Cx (&(FACT i))) +
            (f (n + 1) u * (z - u) pow n / Cx (&(FACT n))) * (z - w))) [sufficient] by ANTS_TAC, hyp, first, second2;
qed by MP_TAC
  (SPECL
     [`(\w. vsum (0..n) (\i. f i w * (z - w) pow i / Cx(&(FACT i))))`;
     `\w. (f:num->complex->complex) (n + 1) w *
         (z - w) pow n / Cx(&(FACT n))`;
     `w:complex`;
     `z:complex`] COMPLEX_MVT_LINE), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Further useful properties of complex conjugation.                         *)
(* ------------------------------------------------------------------------- *)

let LIM_CNJ = Miz3_inline.prove
 (`!net f l. ((\x. cnj(f x)) --> cnj l) net <=> (f --> l) net`,
  ("@binding:Multivariate/canal.ml:2703:4:LIM_CNJ:0", {miz|!(net:(?1679189)net) f l. (((\x. cnj (f x)) --> cnj l) net <=> (f --> l) net) by REWRITE_TAC [tendsto; dist; GSYM CNJ_SUB; COMPLEX_NORM_CNJ];
|miz}));;

let SUMS_CNJ = Miz3_inline.prove
 (`!net f l. ((\x. cnj(f x)) sums cnj l) net <=> (f sums l) net`,
  ("@binding:Multivariate/canal.ml:2707:4:SUMS_CNJ:0", {miz|forall net f l. ((\x. cnj (f x)) sums cnj l) net <=> (f sums l) net by SIMP_TAC [sums; LIM_CNJ; GSYM CNJ_VSUM; FINITE_INTER_NUMSEG];
|miz}));;

let CONTINUOUS_WITHIN_CNJ = Miz3_inline.prove
 (`!s z. cnj continuous (at z within s)`,
  ("@binding:Multivariate/canal.ml:2711:4:CONTINUOUS_WITHIN_CNJ:0", {miz|forall s z. cnj continuous at z within s by SIMP_TAC [LINEAR_CONTINUOUS_WITHIN; LINEAR_CNJ];
|miz}));;

let CONTINUOUS_AT_CNJ = Miz3_inline.prove
 (`!z. cnj continuous (at z)`,
  ("@binding:Multivariate/canal.ml:2715:4:CONTINUOUS_AT_CNJ:0", {miz|forall z. cnj continuous at z by SIMP_TAC [LINEAR_CONTINUOUS_AT; LINEAR_CNJ];
|miz}));;

let CONTINUOUS_ON_CNJ = Miz3_inline.prove
 (`!s. cnj continuous_on s`,
  ("@binding:Multivariate/canal.ml:2719:4:CONTINUOUS_ON_CNJ:0", {miz|forall s. cnj continuous_on s by SIMP_TAC [LINEAR_CONTINUOUS_ON; LINEAR_CNJ];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some limit theorems about real part of real series etc.                   *)
(* ------------------------------------------------------------------------- *)

let REAL_LIM = Miz3_inline.prove
 (`!net:(A)net f l.
        (f --> l) net /\ ~(trivial_limit net) /\
        eventually (\a. real(f a)) net
        ==> real l`,
  ("@binding:Multivariate/canal.ml:2727:4:REAL_LIM:0", {miz|!(net:(A)net) f l. ((f --> l) net /\ ~trivial_limit net /\ eventually (\a. real (f a)) net
==> real l)
proof
  forall net (f :A->real^2) l.
      ((f :A->real^2) --> l) net /\
      ~trivial_limit net /\
      eventually (\a. (f :A->real^2) a$2 = &0) net
      ==> l$2 = &0 [sufficient]
  proof
    let net be (A)net;
    let f be A->real^2;
    let l be real^2;
    assume (f --> l) net /\ ~trivial_limit net /\ eventually (\a. f a$2 = &0) net [hyp];
    exists net (f :A->real^2).
        ((f :A->real^2) --> l) net /\
        1 <= 2 /\
        2 <= dimindex (:2) /\
        ~trivial_limit net /\
        eventually (\x. (f :A->real^2) x$2 = &0) net [sufficient2] by (REWRITE_TAC [DIMINDEX_2; ARITH] THEN ASM_MESON_TAC []), hyp;
  qed by MATCH_MP_TAC LIM_COMPONENT_EQ, sufficient2;
qed by REWRITE_TAC [IM_DEF; real], sufficient;
|miz}));;

let REAL_LIM_SEQUENTIALLY = Miz3_inline.prove
 (`!f l. (f --> l) sequentially /\ (?N. !n. n >= N ==> real(f n))
         ==> real l`,
  ("@binding:Multivariate/canal.ml:2736:4:REAL_LIM_SEQUENTIALLY:0", {miz|forall f l.
    (f --> l) sequentially /\
    (exists N. forall n. n >= N ==> real (f n))
    ==> real l
proof
  now [sufficient]
    let N be num;
    let f be num->real^2;
    let l be real^2;
    assume (f --> l) sequentially [hyp];
    assume forall n. n >= N ==> real (f n) [hyp2];
    thus real l
    proof
      exists f.
          (f --> l) sequentially /\
          ~trivial_limit sequentially /\
          eventually (\a. real (f a)) sequentially [sufficient2] by (REWRITE_TAC
        [SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY; TRIVIAL_LIMIT_SEQUENTIALLY] THEN ASM_MESON_TAC [GE]), hyp, hyp2;
    qed by MATCH_MP_TAC (ISPEC `sequentially` REAL_LIM), sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

let REAL_SERIES = Miz3_inline.prove
 (`!f l s. (f sums l) s /\ (!n. real(f n)) ==> real l`,
  ("@binding:Multivariate/canal.ml:2744:4:REAL_SERIES:0", {miz|forall f l s. (f sums l) s /\ (forall n. real (f n)) ==> real l
proof
  forall f l s.
      ((\n. vsum (s INTER (0..n)) f) --> l) sequentially /\
      (forall n. real (f n))
      ==> real l [sufficient]
  proof
    let f be num->real^2;
    let l be real^2;
    let s be num->bool;
    assume ((\n. vsum (s INTER (0..n)) f) --> l) sequentially /\
    (forall n. real (f n)) [hyp];
    exists f.
        (f --> l) sequentially /\
        (exists N. forall n. n >= N ==> real (f n)) [sufficient2]
    proof
      take \n. vsum (s INTER (0..n)) f;
    qed by ASM_SIMP_TAC [REAL_VSUM; FINITE_INTER; FINITE_NUMSEG], hyp;
  qed by MATCH_MP_TAC REAL_LIM_SEQUENTIALLY, sufficient2;
qed by REWRITE_TAC [sums], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Often convenient to use comparison with real limit of complex type.       *)
(* ------------------------------------------------------------------------- *)

let LIM_NULL_COMPARISON_COMPLEX = Miz3_inline.prove
 (`!net:(A)net f g.
        eventually (\x. norm(f x) <= norm(g x)) net /\
        (g --> Cx(&0)) net
        ==> (f --> Cx(&0)) net`,
  ("@binding:Multivariate/canal.ml:2755:4:LIM_NULL_COMPARISON_COMPLEX:0", {miz|!(net:(A)net) f g. (eventually (\x. norm (f x) <= norm (g x)) net /\ (g --> Cx (&0)) net
==> (f --> Cx (&0)) net)
proof
  forall net (f :A->real^2) (g :A->real^2).
      eventually (\x. norm ((f :A->real^2) x) <= norm ((g :A->real^2) x))
      net /\
      ((g :A->real^2) --> vec 0) net
      ==> ((f :A->real^2) --> vec 0) net [sufficient]
  proof
    let net be (A)net;
    let f g be A->real^2;
    assume eventually (\x. norm (f x) <= norm (g x)) net /\ (g --> vec 0) net [hyp];
    exists g.
        eventually (\x. norm (f x) <= g x) net /\
        ((\x. lift (g x)) --> vec 0) net [sufficient2] by (EXISTS_TAC `norm o (g:A->complex)` THEN ASM_REWRITE_TAC [o_THM; GSYM LIM_NULL_NORM]), hyp;
  qed by MATCH_MP_TAC (ISPEC `net:(A)net` LIM_NULL_COMPARISON), sufficient2;
qed by REWRITE_TAC [GSYM COMPLEX_VEC_0], sufficient;
|miz}));;

let LIM_NULL_COMPARISON_COMPLEX_RE = Miz3_inline.prove
 (`!net:(A)net f g.
        eventually (\x. norm(f x) <= Re(g x)) net /\
        (g --> Cx(&0)) net
        ==> (f --> Cx(&0)) net`,
  ("@binding:Multivariate/canal.ml:2765:4:LIM_NULL_COMPARISON_COMPLEX_RE:0", {miz|!(net:(A)net) f g. (eventually (\x. norm (f x) <= Re (g x)) net /\ (g --> Cx (&0)) net
==> (f --> Cx (&0)) net)
proof
  let net be (A)net;
  let f g be A->real^2;
  assume eventually (\x. norm (f x) <= Re (g x)) net /\ (g --> Cx (&0)) net [hyp];
  eventually (\x. norm (f x) <= Re (g x)) net [part] by MESON_TAC, hyp;
  (g --> Cx (&0)) net [part2] by MESON_TAC, hyp;
  forall x.
      (\x. norm (f x) <= Re (g x)) x ==> (\x. norm (f x) <= norm (g x)) x [sufficient4] by (REWRITE_TAC [] THEN MESON_TAC [COMPLEX_NORM_GE_RE_IM; REAL_ABS_LE; REAL_LE_TRANS]), part, part2;
  eventually (\x. norm (f x) <= norm (g x)) net [sufficient3] by FIRST_ASSUM
    ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] EVENTUALLY_MONO))), part, part2, sufficient4;
  eventually (\x. norm (f x) <= norm (g x)) net /\ (g --> Cx (&0)) net [sufficient2] by ASM_REWRITE_TAC [], part, part2, sufficient3;
  exists g.
      eventually (\x. norm (f x) <= norm (g x)) net /\
      (g --> Cx (&0)) net [sufficient] by EXISTS_TAC `g:A->complex`, part, part2, sufficient2;
qed by MATCH_MP_TAC (ISPEC `net:(A)net` LIM_NULL_COMPARISON_COMPLEX), sufficient;
|miz}));;

let SERIES_COMPARISON_COMPLEX = Miz3_inline.prove
 (`!f:num->real^N g s.
        summable s g /\
        (!n. n IN s ==> real(g n) /\ &0 <= Re(g n)) /\
        (?N. !n. n >= N /\ n IN s ==> norm(f n) <= norm(g n))
        ==> summable s f`,
  ("@binding:Multivariate/canal.ml:2778:4:SERIES_COMPARISON_COMPLEX:0", {miz|!(f:num->real^N) g s. (summable s g /\
(forall n. n IN s ==> real (g n) /\ &0 <= Re (g n)) /\
(exists N. forall n. n >= N /\ n IN s ==> norm (f n) <= norm (g n))
==> summable s f)
proof
  let f be num->real^N;
  let g be num->real^2;
  let s be num->bool;
  (exists l. (g sums l) s) /\
  (forall n. n IN s ==> real (g n) /\ &0 <= Re (g n)) /\
  (exists N. forall n. n >= N /\ n IN s ==> norm (f n) <= norm (g n))
  ==> (exists l. (f sums l) s) [sufficient]
  proof
    assume (exists l. (g sums l) s) /\
    (forall n. n IN s ==> real (g n) /\ &0 <= Re (g n)) /\
    (exists N. forall n. n >= N /\ n IN s ==> norm (f n) <= norm (g n)) [hyp];
    exists l. (g sums l) s [part] by MESON_TAC, hyp;
    forall n. n IN s ==> real (g n) /\ &0 <= Re (g n) [part2] by MESON_TAC, hyp;
    exists N. forall n. n >= N /\ n IN s ==> norm (f n) <= norm (g n) [part3] by MESON_TAC, hyp;
    exists g.
        (exists l. (lift o g sums l) s) /\
        (exists N. forall n. n >= N /\ n IN s ==> norm (f n) <= g n) [sufficient2]
    proof
      take \n. norm (g n);
      now [sufficient4]
        let l be real^2;
        assume (g sums l) s [hyp2];
        thus exists l. (lift o (\n. norm (g n)) sums l) s
        proof
          take lift (Re l);
          exists f.
              (forall x. x IN s ==> f x = (lift o (\n. norm (g n))) x) /\
              (f sums lift (Re l)) s [sufficient5]
          proof
            take \i. lift (Re (g i));
            (g sums l) s /\ 1 <= 1 /\ 1 <= dimindex (:2) [sufficient8] by ASM_REWRITE_TAC [DIMINDEX_2; ARITH], hyp2;
            ((\i. lift (g i$1)) sums lift (l$1)) s [sufficient7] by MATCH_MP_TAC SERIES_COMPONENT, sufficient8;
            ((\i. lift (Re (g i))) sums lift (Re l)) s [sufficient6] by REWRITE_TAC [RE_DEF], sufficient7;
          qed by ASM_SIMP_TAC [REAL_NORM_POS; o_DEF], part2, part3, hyp2, sufficient6;
        qed by MATCH_MP_TAC SUMS_EQ, sufficient5;
      end;
      exists l. (lift o (\n. norm (g n)) sums l) s [sufficient3] by FIRST_X_ASSUM (X_CHOOSE_THEN `l:complex` STRIP_ASSUME_TAC), part, part2, part3, sufficient4;
    qed by ASM_REWRITE_TAC [], part, part2, part3, sufficient3;
  qed by MATCH_MP_TAC SERIES_COMPARISON, sufficient2;
qed by REWRITE_TAC [summable], sufficient;
|miz}));;

let SERIES_COMPARISON_UNIFORM_COMPLEX = Miz3_inline.prove
 (`!f:A->num->real^N g P s.
        summable s g /\
        (!n. n IN s ==> real(g n) /\ &0 <= Re(g n)) /\
        (?N. !n x. N <= n /\ n IN s /\ P x ==> norm(f x n) <= norm(g n))
        ==> ?l. !e. &0 < e
                    ==> ?N. !n x. N <= n /\ P x
                                  ==> dist(vsum(s INTER (0..n)) (f x),l x) <
                                       e`,
  ("@binding:Multivariate/canal.ml:2795:4:SERIES_COMPARISON_UNIFORM_COMPLEX:0", {miz|!(f:A->num->real^N) g P s. (summable s g /\
(forall n. n IN s ==> real (g n) /\ &0 <= Re (g n)) /\
(exists N.
     forall n x. N <= n /\ n IN s /\ P x ==> norm (f x n) <= norm (g n))
==> (exists l.
         forall e.
             &0 < e
             ==> (exists N.
                      forall n x.
                          N <= n /\ P x
                          ==> dist (vsum (s INTER (0..n)) (f x),l x) <
                              e)))
proof
  let f be A->num->real^N;
  let g be num->real^2;
  let P be A->bool;
  let s be num->bool;
  (exists l. (g sums l) s) /\
  (forall n. n IN s ==> real (g n) /\ &0 <= Re (g n)) /\
  (exists N.
       forall n x. N <= n /\ n IN s /\ P x ==> norm (f x n) <= norm (g n))
  ==> (exists l.
           forall e.
               &0 < e
               ==> (exists N.
                        forall n x.
                            N <= n /\ P x
                            ==> dist (vsum (s INTER (0..n)) (f x),l x) <
                                e)) [sufficient]
  proof
    assume (exists l. (g sums l) s) /\
    (forall n. n IN s ==> real (g n) /\ &0 <= Re (g n)) /\
    (exists N.
         forall n x. N <= n /\ n IN s /\ P x ==> norm (f x n) <= norm (g n)) [hyp];
    exists l. (g sums l) s [part] by MESON_TAC, hyp;
    forall n. n IN s ==> real (g n) /\ &0 <= Re (g n) [part2] by MESON_TAC, hyp;
    exists N.
        forall n x. N <= n /\ n IN s /\ P x ==> norm (f x n) <= norm (g n) [part3] by MESON_TAC, hyp;
    exists g.
        (exists l. (lift o g sums l) s) /\
        (exists N.
             forall n x. N <= n /\ n IN s /\ P x ==> norm (f x n) <= g n) [sufficient2]
    proof
      take \n. norm (g n);
      now [sufficient4]
        let l be real^2;
        assume (g sums l) s [hyp2];
        thus exists l. (lift o (\n. norm (g n)) sums l) s
        proof
          take lift (Re l);
          exists f.
              (forall x. x IN s ==> f x = (lift o (\n. norm (g n))) x) /\
              (f sums lift (Re l)) s [sufficient5]
          proof
            take \i. lift (Re (g i));
            (g sums l) s /\ 1 <= 1 /\ 1 <= dimindex (:2) [sufficient8] by ASM_REWRITE_TAC [DIMINDEX_2; ARITH], hyp2;
            ((\i. lift (g i$1)) sums lift (l$1)) s [sufficient7] by MATCH_MP_TAC SERIES_COMPONENT, sufficient8;
            ((\i. lift (Re (g i))) sums lift (Re l)) s [sufficient6] by REWRITE_TAC [RE_DEF], sufficient7;
          qed by ASM_SIMP_TAC [REAL_NORM_POS; o_DEF], part2, part3, hyp2, sufficient6;
        qed by MATCH_MP_TAC SUMS_EQ, sufficient5;
      end;
      exists l. (lift o (\n. norm (g n)) sums l) s [sufficient3] by FIRST_X_ASSUM (X_CHOOSE_THEN `l:complex` STRIP_ASSUME_TAC), part, part2, part3, sufficient4;
    qed by ASM_REWRITE_TAC [], part, part2, part3, sufficient3;
  qed by MATCH_MP_TAC SERIES_COMPARISON_UNIFORM, sufficient2;
qed by REWRITE_TAC [summable], sufficient;
|miz}));;

let SUMMABLE_SUBSET_COMPLEX = Miz3_inline.prove
 (`!x s t. (!n. n IN s ==> real(x n) /\ &0 <= Re(x n)) /\
           summable s x /\ t SUBSET s
           ==> summable t x`,
  ("@binding:Multivariate/canal.ml:2815:4:SUMMABLE_SUBSET_COMPLEX:0", {miz|forall x s t.
    (forall n. n IN s ==> real (x n) /\ &0 <= Re (x n)) /\
    summable s x /\
    t SUBSET s
    ==> summable t x
proof
  let x be num->real^2;
  let s t be num->bool;
  assume (forall n. n IN s ==> real (x n) /\ &0 <= Re (x n)) /\
  summable s x /\
  t SUBSET s [hyp];
  exists t'.
      t SUBSET t' /\ summable t' (\i. if i IN t then x i else vec 0) [sufficient]
  proof
    take s;
    exists g.
        summable s g /\
        (forall n. n IN s ==> real (g n) /\ &0 <= Re (g n)) /\
        (exists N.
             forall n.
                 n >= N /\ n IN s
                 ==> norm ((\i. if i IN t then x i else vec 0) n) <=
                     norm (g n)) [sufficient3]
    proof
      take x;
    qed by (ASM_REWRITE_TAC [] THEN MESON_TAC [REAL_LE_REFL; NORM_0; NORM_POS_LE]), hyp;
    summable s (\i. if i IN t then x i else vec 0) [sufficient2] by MATCH_MP_TAC SERIES_COMPARISON_COMPLEX, sufficient3;
  qed by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MATCH_MP_TAC SUMMABLE_SUBSET, sufficient;
|miz}));;

let SERIES_ABSCONV_IMP_CONV = Miz3_inline.prove
 (`!x:num->real^N k. summable k (\n. Cx(norm(x n))) ==> summable k x`,
  ("@binding:Multivariate/canal.ml:2825:4:SERIES_ABSCONV_IMP_CONV:0", {miz|!(x:num->real^N) k. (summable k (\n. Cx (norm (x n))) ==> summable k x)
proof
  let x be num->real^N;
  let k be num->bool;
  assume summable k (\n. Cx (norm (x n))) [hyp];
  exists g.
      summable k g /\
      (forall n. n IN k ==> real (g n) /\ &0 <= Re (g n)) /\
      (exists N. forall n. n >= N /\ n IN k ==> norm (x n) <= norm (g n)) [sufficient]
  proof
    take \n. Cx (norm (x n));
  qed by (ASM_REWRITE_TAC [REAL_CX; RE_CX; NORM_POS_LE; COMPLEX_NORM_CX] THEN REWRITE_TAC [REAL_ABS_NORM; REAL_LE_REFL]), hyp;
qed by MATCH_MP_TAC SERIES_COMPARISON_COMPLEX, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Complex-valued geometric series.                                          *)
(* ------------------------------------------------------------------------- *)

let SUMS_GP = Miz3_inline.prove
 (`!n z. norm(z) < &1
         ==> ((\k. z pow k) sums (z pow n / (Cx(&1) - z))) (from n)`,
  ("@binding:Multivariate/canal.ml:2836:4:SUMS_GP:0", {miz|!n z. (((((==>) :bool->bool->bool)
  (((real_lt :real->real->bool)
    ((vector_norm :real^2->real) (z :real^2)))
   ((real_of_num :num->real)
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
 (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
    (\(k :num).
     (((complex_pow :real^2->num->real^2) (z :real^2)) (k :num))))
   (((complex_div :real^2->real^2->real^2)
     (((complex_pow :real^2->num->real^2) (z :real^2)) (n :num)))
    (((vector_sub :real^2->real^2->real^2)
      ((Cx :real->real^2)
       ((real_of_num :num->real)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
     (z :real^2)))) ((from :num->num->bool) (n :num)))))
proof
  let n be num;
  let z be real^2;
  assume norm z < &1 [hyp];
  ((\n'.
        if n' < n
        then Cx (&0)
        else if z = Cx (&1)
             then Cx (&((n' + 1) - n))
             else (z pow n - z pow SUC n') / (Cx (&1) - z)) -->
   z pow n / (Cx (&1) - z))
  sequentially [sufficient]
  proof
    cases;
    suppose z = Cx (&1) [case_hyp];
    qed by ASM_MESON_TAC [COMPLEX_NORM_NUM; REAL_LT_REFL], hyp, case_hyp;
    suppose ~(z = Cx (&1)) [case_hyp2];
      exists f.
          eventually
          (\x.
               f x =
               (\n'.
                    if n' < n
                    then Cx (&0)
                    else if z = Cx (&1)
                         then Cx (&((n' + 1) - n))
                         else (z pow n - z pow SUC n') / (Cx (&1) - z))
               x)
          sequentially /\
          (f --> z pow n / (Cx (&1) - z)) sequentially [sufficient2]
      proof
        take \m. (z pow n - z pow SUC m) / (Cx (&1) - z);
        thus eventually
        (\x.
             (\m. (z pow n - z pow SUC m) / (Cx (&1) - z)) x =
             (\n'.
                  if n' < n
                  then Cx (&0)
                  else if z = Cx (&1)
                       then Cx (&((n' + 1) - n))
                       else (z pow n - z pow SUC n') / (Cx (&1) - z))
             x)
        sequentially
        proof
          exists N.
              forall n'.
                  N <= n'
                  ==> (z pow n - z pow SUC n') / (Cx (&1) - z) =
                      (if n' < n
                       then Cx (&0)
                       else (z pow n - z pow SUC n') / (Cx (&1) - z)) [sufficient19]
          proof
            take n;
          qed by SIMP_TAC [GSYM NOT_LE];
        qed by ASM_REWRITE_TAC [EVENTUALLY_SEQUENTIALLY], hyp, case_hyp2, sufficient19;
        thus ((\m. (z pow n - z pow SUC m) / (Cx (&1) - z)) -->
         z pow n / (Cx (&1) - z))
        sequentially
        proof
          forall e.
              &0 < e ==> (exists N. forall n. N <= n ==> norm (z pow SUC n) < e) [sufficient9]
          proof
            let e be real;
            assume &0 < e [hyp2];
            forall n.
                norm z pow n < e
                ==> (forall n'. n <= n' ==> norm (z pow SUC n') < e) [sufficient12]
            proof
              let n be num;
              assume norm z pow n < e [hyp3];
              now [sufficient13]
                let m be num;
                thus n <= m ==> norm (z pow SUC m) < e
                proof
                  assume n <= m [hyp4];
                  n <= m ==> n <= SUC m [sufficient18] by ARITH_TAC, hyp, case_hyp2, hyp2;
                  n <= SUC m [sufficient17] by MATCH_MP_TAC, sufficient18, hyp4;
                  &0 <= norm z /\ norm z <= &1 /\ n <= SUC m [sufficient16] by ASM_SIMP_TAC [NORM_POS_LE; REAL_LT_IMP_LE], hyp, case_hyp2, hyp2, hyp4, sufficient17;
                  norm z pow SUC m <= norm z pow n [sufficient15] by MATCH_MP_TAC REAL_POW_MONO_INV, sufficient16;
                  norm (z pow SUC m) <= norm z pow n [sufficient14] by REWRITE_TAC [COMPLEX_NORM_POW], sufficient15;
                qed by FIRST_X_ASSUM
                  ((o) MATCH_MP_TAC
                     (MATCH_MP (REAL_ARITH `x < e ==> y <= x ==> y < e`))), hyp, case_hyp2, hyp2, hyp3, hyp4, sufficient14;
              end;
            qed by X_GEN_TAC `m:num`, hyp, case_hyp2, hyp2, hyp3, sufficient13;
            (exists n. norm z pow n < e)
            ==> (exists N. forall n. N <= n ==> norm (z pow SUC n) < e) [sufficient11] by MATCH_MP_TAC MONO_EXISTS, sufficient12;
            (&0 < e /\ norm z < &1 ==> (exists n. norm z pow n < e))
            ==> (exists N. forall n. N <= n ==> norm (z pow SUC n) < e) [sufficient10] by ASM_REWRITE_TAC [], hyp, case_hyp2, hyp2, sufficient11;
          qed by MP_TAC
            (SPECL [`norm(z:complex)`; `e:real`]
               REAL_ARCH_POW_INV), hyp, case_hyp2, hyp2, sufficient10;
          forall e.
              &0 < e
              ==> (exists N. forall n. N <= n ==> dist (z pow SUC n,vec 0) < e) [sufficient8] by REWRITE_TAC [NORM_ARITH `dist(x,vec 0) = norm x`], sufficient9;
          ((\m. z pow SUC m) --> Cx (&0)) sequentially [sufficient7] by REWRITE_TAC [LIM_SEQUENTIALLY; GSYM COMPLEX_VEC_0], sufficient8;
          ((\m. z pow n) --> z pow n) sequentially /\
          ((\m. z pow SUC m) --> Cx (&0)) sequentially [sufficient6] by REWRITE_TAC [LIM_CONST], sufficient7;
          ((\m. z pow n - z pow SUC m) --> z pow n - Cx (&0)) sequentially [sufficient5] by MATCH_MP_TAC LIM_SUB, sufficient6;
          ((\m. z pow n - z pow SUC m) --> z pow n) sequentially [sufficient4] by GEN_REWRITE_TAC ((o) RATOR_CONV RAND_CONV) [GSYM COMPLEX_SUB_RZERO], hyp, case_hyp2, sufficient5;
          ((\m. z pow n - z pow SUC m) --> z pow n) sequentially /\
          ((\m. Cx (&1) - z) --> Cx (&1) - z) sequentially /\
          ~(Cx (&1) - z = Cx (&0)) [sufficient3] by ASM_REWRITE_TAC [COMPLEX_SUB_0; LIM_CONST], hyp, case_hyp2, sufficient4;
        qed by MATCH_MP_TAC LIM_COMPLEX_DIV, sufficient3;
      end;
    qed by MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY, sufficient2;
  end;
qed by REWRITE_TAC [SERIES_FROM; VSUM_GP], sufficient;
|miz}));;

let SUMMABLE_GP = Miz3_inline.prove
 (`!z k. norm(z) < &1 ==> summable k (\n. z pow n)`,
  ("@binding:Multivariate/canal.ml:2862:4:SUMMABLE_GP:0", {miz|forall z k. norm z < &1 ==> summable k (\n. z pow n)
proof
  let z be real^2;
  let k be num->bool;
  assume norm z < &1 [hyp];
  exists c N.
      c < &1 /\
      (forall n.
           n >= N
           ==> norm ((\n. z pow n) (SUC n)) <= c * norm ((\n. z pow n) n)) [sufficient] by (MAP_EVERY EXISTS_TAC [`norm(z:complex)`; `0`] THEN ASM_REWRITE_TAC [complex_pow; COMPLEX_NORM_MUL; REAL_LE_REFL]), hyp;
qed by MATCH_MP_TAC SUMMABLE_RATIO, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Complex version (the usual one) of Dirichlet convergence test.            *)
(* ------------------------------------------------------------------------- *)

let SERIES_DIRICHLET_COMPLEX_GEN = Miz3_inline.prove
 (`!f g k m p l.
        bounded {vsum (m..n) f | n IN (:num)} /\
        summable (from p) (\n. Cx(norm(g(n + 1) - g(n)))) /\
        ((\n. vsum(1..n) f * g(n + 1)) --> l) sequentially
        ==> summable (from k) (\n. f(n) * g(n))`,
  ("@binding:Multivariate/canal.ml:2872:4:SERIES_DIRICHLET_COMPLEX_GEN:0", {miz|!f g k m p l. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    ((bounded :(real^2->bool)->bool)
     ((GSPEC :(real^2->bool)->real^2->bool)
      (\(v :real^2).
       (((?) :(num->bool)->bool)
        (\(n :num).
         ((((SETSPEC :real^2->bool->real^2->bool) (v :real^2))
           ((((IN) :num->(num->bool)->bool) (n :num))
            (UNIV :num->bool)))
          (((vsum :(num->bool)->(num->real^2)->real^2)
            ((((..) :num->num->num->bool) (m :num)) (n :num)))
           (f :num->real^2)))))))))
   ((((/\) :bool->bool->bool)
     (((summable :(num->bool)->(num->real^2)->bool)
       ((from :num->num->bool) (p :num)))
      (\(n :num).
       ((Cx :real->real^2)
        ((vector_norm :real^2->real)
         (((vector_sub :real^2->real^2->real^2)
           ((g :num->real^2)
            ((((+) :num->num->num) (n :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((g :num->real^2) (n :num))))))))
    (((((-->) :(num->real^2)->real^2->(num)net->bool)
       (\(n :num).
        (((complex_mul :real^2->real^2->real^2)
          (((vsum :(num->bool)->(num->real^2)->real^2)
            ((((..) :num->num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (n :num))) (f :num->real^2)))
         ((g :num->real^2)
          ((((+) :num->num->num) (n :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
      (l :real^2)) (sequentially :(num)net)))))
 (((summable :(num->bool)->(num->real^2)->bool)
   ((from :num->num->bool) (k :num)))
  (\(n :num).
   (((complex_mul :real^2->real^2->real^2) ((f :num->real^2) (n :num)))
    ((g :num->real^2) (n :num)))))))
proof
  let f g be num->real^2;
  let k m p be num;
  let l be real^2;
  assume ((((/\) :bool->bool->bool)
    ((bounded :(real^2->bool)->bool)
     ((GSPEC :(real^2->bool)->real^2->bool)
      (\(v :real^2).
       (((?) :(num->bool)->bool)
        (\(n :num).
         ((((SETSPEC :real^2->bool->real^2->bool) (v :real^2))
           ((((IN) :num->(num->bool)->bool) (n :num)) (UNIV :num->bool)))
          (((vsum :(num->bool)->(num->real^2)->real^2)
            ((((..) :num->num->num->bool) (m :num)) (n :num)))
           (f :num->real^2)))))))))
   ((((/\) :bool->bool->bool)
     (((summable :(num->bool)->(num->real^2)->bool)
       ((from :num->num->bool) (p :num)))
      (\(n :num).
       ((Cx :real->real^2)
        ((vector_norm :real^2->real)
         (((vector_sub :real^2->real^2->real^2)
           ((g :num->real^2)
            ((((+) :num->num->num) (n :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((g :num->real^2) (n :num))))))))
    (((((-->) :(num->real^2)->real^2->(num)net->bool)
       (\(n :num).
        (((complex_mul :real^2->real^2->real^2)
          (((vsum :(num->bool)->(num->real^2)->real^2)
            ((((..) :num->num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (n :num))) (f :num->real^2)))
         ((g :num->real^2)
          ((((+) :num->num->num) (n :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
      (l :real^2)) (sequentially :(num)net)))) [hyp];
  bounded {vsum (m..n) f | n IN (:num)} [part] by MESON_TAC, hyp;
  (((summable :(num->bool)->(num->real^2)->bool)
    ((from :num->num->bool) (p :num)))
   (\(n :num).
    ((Cx :real->real^2)
     ((vector_norm :real^2->real)
      (((vector_sub :real^2->real^2->real^2)
        ((g :num->real^2)
         ((((+) :num->num->num) (n :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((g :num->real^2) (n :num))))))) [part2] by MESON_TAC, hyp;
  ((\n. vsum (1..n) f * g (n + 1)) --> l) sequentially [part3] by MESON_TAC, hyp;
  ((((==>) :bool->bool->bool)
    (((!) :(real->bool)->bool)
     (\(e :real).
      ((((==>) :bool->bool->bool)
        (((real_lt :real->real->bool)
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
         (e :real)))
       (((?) :(num->bool)->bool)
        (\(N :num).
         (((!) :(num->bool)->bool)
          (\(m :num).
           (((!) :(num->bool)->bool)
            (\(n :num).
             ((((==>) :bool->bool->bool)
               ((((>=) :num->num->bool) (m :num)) (N :num)))
              (((real_lt :real->real->bool)
                ((vector_norm :real^2->real)
                 (((vsum :(num->bool)->(num->real^2)->real^2)
                   ((((INTER) :(num->bool)->(num->bool)->num->bool)
                     ((from :num->num->bool) (p :num)))
                    ((((..) :num->num->num->bool) (m :num)) (n :num))))
                  (\(n :num).
                   ((Cx :real->real^2)
                    ((vector_norm :real^2->real)
                     (((vector_sub :real^2->real^2->real^2)
                       ((g :num->real^2)
                        ((((+) :num->num->num) (n :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))))
                      ((g :num->real^2) (n :num))))))))) (e :real)))))))))))))
   (((!) :(real->bool)->bool)
    (\(e :real).
     ((((==>) :bool->bool->bool)
       (((real_lt :real->real->bool)
         ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
        (e :real)))
      (((?) :(num->bool)->bool)
       (\(N :num).
        (((!) :(num->bool)->bool)
         (\(m :num).
          (((!) :(num->bool)->bool)
           (\(n :num).
            ((((==>) :bool->bool->bool)
              ((((>=) :num->num->bool) (m :num)) (N :num)))
             (((real_lt :real->real->bool)
               ((vector_norm :real^1->real)
                (((vsum :(num->bool)->(num->real^1)->real^1)
                  ((((INTER) :(num->bool)->(num->bool)->num->bool)
                    ((from :num->num->bool) (p :num)))
                   ((((..) :num->num->num->bool) (m :num)) (n :num))))
                 (\(n :num).
                  ((lift :real->real^1)
                   ((vector_norm :real^2->real)
                    (((vector_sub :real^2->real^2->real^2)
                      ((g :num->real^2)
                       ((((+) :num->num->num) (n :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     ((g :num->real^2) (n :num))))))))) (e :real))))))))))))) [sufficient8] by SIMP_TAC
    [GSYM (REWRITE_RULE [o_DEF] LIFT_SUM);
    FINITE_NUMSEG;
    FINITE_INTER;
    VSUM_CX;
    NORM_LIFT;
    COMPLEX_NORM_CX];
  ((((==>) :bool->bool->bool)
    (((?) :(real^2->bool)->bool)
     (\(l :real^2).
      (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
         (\(n :num).
          ((Cx :real->real^2)
           ((vector_norm :real^2->real)
            (((vector_sub :real^2->real^2->real^2)
              ((g :num->real^2)
               ((((+) :num->num->num) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((g :num->real^2) (n :num))))))) (l :real^2))
       ((from :num->num->bool) (p :num))))))
   (((summable :(num->bool)->(num->real^1)->bool)
     ((from :num->num->bool) (p :num)))
    (\(n :num).
     ((lift :real->real^1)
      ((vector_norm :real^2->real)
       (((vector_sub :real^2->real^2->real^2)
         ((g :num->real^2)
          ((((+) :num->num->num) (n :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((g :num->real^2) (n :num)))))))) [sufficient7] by REWRITE_TAC [summable; SERIES_CAUCHY], sufficient8;
  (((summable :(num->bool)->(num->real^1)->bool)
    ((from :num->num->bool) (p :num)))
   (\(n :num).
    ((lift :real->real^1)
     ((vector_norm :real^2->real)
      (((vector_sub :real^2->real^2->real^2)
        ((g :num->real^2)
         ((((+) :num->num->num) (n :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((g :num->real^2) (n :num))))))) [sufficient6] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [summable])), part, part2, part3, sufficient7;
  ((((/\) :bool->bool->bool)
    (((summable :(num->bool)->(num->real^1)->bool)
      ((from :num->num->bool) (p :num)))
     (\(n :num).
      ((lift :real->real^1)
       ((vector_norm :real^2->real)
        (((vector_sub :real^2->real^2->real^2)
          ((g :num->real^2)
           ((((+) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((g :num->real^2) (n :num))))))))
   (((((-->) :(num->real^2)->real^2->(num)net->bool)
      (\(n :num).
       (((complex_mul :real^2->real^2->real^2)
         (((vsum :(num->bool)->(num->real^2)->real^2)
           ((((..) :num->num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (n :num))) (f :num->real^2)))
        ((g :num->real^2)
         ((((+) :num->num->num) (n :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
     (l :real^2)) (sequentially :(num)net))) [sufficient5] by ASM_REWRITE_TAC [], part, part2, part3, sufficient6;
  ((((/\) :bool->bool->bool)
    (((summable :(num->bool)->(num->real^1)->bool)
      ((from :num->num->bool) (p :num)))
     (\(n :num).
      ((lift :real->real^1)
       ((vector_norm :real^2->real)
        (((vector_sub :real^2->real^2->real^2)
          ((g :num->real^2)
           ((((+) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((g :num->real^2) (n :num))))))))
   (((((-->) :(num->real^2)->real^2->(num)net->bool)
      (\(n :num).
       (((complex_mul :real^2->real^2->real^2)
         ((g :num->real^2)
          ((((+) :num->num->num) (n :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        (((vsum :(num->bool)->(num->real^2)->real^2)
          ((((..) :num->num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num)))
         (f :num->real^2))))) (l :real^2)) (sequentially :(num)net))) [sufficient4] by ONCE_REWRITE_TAC [COMPLEX_MUL_SYM], sufficient5;
  ((((/\) :bool->bool->bool)
    ((bilinear :(real^2->real^2->real^2)->bool)
     (complex_mul :real^2->real^2->real^2)))
   ((((/\) :bool->bool->bool)
     ((bounded :(real^2->bool)->bool)
      ((GSPEC :(real^2->bool)->real^2->bool)
       (\(v :real^2).
        (((?) :(num->bool)->bool)
         (\(n :num).
          ((((SETSPEC :real^2->bool->real^2->bool) (v :real^2))
            ((((IN) :num->(num->bool)->bool) (n :num)) (UNIV :num->bool)))
           (((vsum :(num->bool)->(num->real^2)->real^2)
             ((((..) :num->num->num->bool) (m :num)) (n :num)))
            (f :num->real^2)))))))))
    ((((/\) :bool->bool->bool)
      (((summable :(num->bool)->(num->real^1)->bool)
        ((from :num->num->bool) (p :num)))
       (\(n :num).
        ((lift :real->real^1)
         ((vector_norm :real^2->real)
          (((vector_sub :real^2->real^2->real^2)
            ((g :num->real^2)
             ((((+) :num->num->num) (n :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((g :num->real^2) (n :num))))))))
     (((((-->) :(num->real^2)->real^2->(num)net->bool)
        (\(n :num).
         (((complex_mul :real^2->real^2->real^2)
           ((g :num->real^2)
            ((((+) :num->num->num) (n :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          (((vsum :(num->bool)->(num->real^2)->real^2)
            ((((..) :num->num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (n :num))) (f :num->real^2))))) (l :real^2))
      (sequentially :(num)net))))) [sufficient3] by ASM_REWRITE_TAC [BILINEAR_COMPLEX_MUL], part, part2, part3, sufficient4;
  (((?) :(num->bool)->bool)
   (\(m :num).
    (((?) :(num->bool)->bool)
     (\(p :num).
      (((?) :(real^2->bool)->bool)
       (\(l :real^2).
        ((((/\) :bool->bool->bool)
          ((bilinear :(real^2->real^2->real^2)->bool)
           (complex_mul :real^2->real^2->real^2)))
         ((((/\) :bool->bool->bool)
           ((bounded :(real^2->bool)->bool)
            ((GSPEC :(real^2->bool)->real^2->bool)
             (\(v :real^2).
              (((?) :(num->bool)->bool)
               (\(n :num).
                ((((SETSPEC :real^2->bool->real^2->bool) (v :real^2))
                  ((((IN) :num->(num->bool)->bool) (n :num))
                   (UNIV :num->bool)))
                 (((vsum :(num->bool)->(num->real^2)->real^2)
                   ((((..) :num->num->num->bool) (m :num)) (n :num)))
                  (f :num->real^2)))))))))
          ((((/\) :bool->bool->bool)
            (((summable :(num->bool)->(num->real^1)->bool)
              ((from :num->num->bool) (p :num)))
             (\(n :num).
              ((lift :real->real^1)
               ((vector_norm :real^2->real)
                (((vector_sub :real^2->real^2->real^2)
                  ((g :num->real^2)
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((g :num->real^2) (n :num))))))))
           (((((-->) :(num->real^2)->real^2->(num)net->bool)
              (\(n :num).
               (((complex_mul :real^2->real^2->real^2)
                 ((g :num->real^2)
                  ((((+) :num->num->num) (n :num))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((vsum :(num->bool)->(num->real^2)->real^2)
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (n :num))) (f :num->real^2))))) (l :real^2))
            (sequentially :(num)net))))))))))) [sufficient2] by MAP_EVERY EXISTS_TAC
    [`m:num`; `p:num`; `l:complex`], part, part2, part3, sufficient3;
  (((summable :(num->bool)->(num->real^2)->bool)
    ((from :num->num->bool) (k :num)))
   (\(n :num).
    (((complex_mul :real^2->real^2->real^2) ((g :num->real^2) (n :num)))
     ((f :num->real^2) (n :num))))) [sufficient] by MATCH_MP_TAC SERIES_DIRICHLET_BILINEAR, sufficient2;
qed by ONCE_REWRITE_TAC [COMPLEX_MUL_SYM], sufficient;
|miz}));;

let SERIES_DIRICHLET_COMPLEX = Miz3_inline.prove
 (`!f g N k m.
        bounded {vsum (m..n) f | n IN (:num)} /\
        (!n. real(g n)) /\
        (!n. N <= n ==> Re(g(n + 1)) <= Re(g n)) /\
        (g --> Cx(&0)) sequentially
        ==> summable (from k) (\n. f(n) * g(n))`,
  ("@binding:Multivariate/canal.ml:2888:4:SERIES_DIRICHLET_COMPLEX:0", {miz|!f g N k m. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    ((bounded :(real^2->bool)->bool)
     ((GSPEC :(real^2->bool)->real^2->bool)
      (\(v :real^2).
       (((?) :(num->bool)->bool)
        (\(n :num).
         ((((SETSPEC :real^2->bool->real^2->bool) (v :real^2))
           ((((IN) :num->(num->bool)->bool) (n :num))
            (UNIV :num->bool)))
          (((vsum :(num->bool)->(num->real^2)->real^2)
            ((((..) :num->num->num->bool) (m :num)) (n :num)))
           (f :num->real^2)))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(n :num). ((real :real^2->bool) ((g :num->real^2) (n :num))))))
    ((((/\) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(n :num).
        ((((==>) :bool->bool->bool)
          ((((<=) :num->num->bool) (N :num)) (n :num)))
         (((real_le :real->real->bool)
           ((Re :real^2->real)
            ((g :num->real^2)
             ((((+) :num->num->num) (n :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
          ((Re :real^2->real) ((g :num->real^2) (n :num))))))))
     (((((-->) :(num->real^2)->real^2->(num)net->bool)
        (g :num->real^2))
       ((Cx :real->real^2)
        ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
      (sequentially :(num)net))))))
 (((summable :(num->bool)->(num->real^2)->bool)
   ((from :num->num->bool) (k :num)))
  (\(n :num).
   (((complex_mul :real^2->real^2->real^2) ((f :num->real^2) (n :num)))
    ((g :num->real^2) (n :num)))))))
proof
  let f g be num->real^2;
  let N k m be num;
  assume bounded {vsum (m..n) f | n IN (:num)} /\
  (forall n. real (g n)) /\
  (forall n. N <= n ==> Re (g (n + 1)) <= Re (g n)) /\
  (g --> Cx (&0)) sequentially [hyp];
  bounded {vsum (m..n) f | n IN (:num)} [part] by MESON_TAC, hyp;
  forall n. real (g n) [part2] by MESON_TAC, hyp;
  forall n. N <= n ==> Re (g (n + 1)) <= Re (g n) [part3] by MESON_TAC, hyp;
  (g --> Cx (&0)) sequentially [part4] by MESON_TAC, hyp;
  (lift o (\n. Re (g n)) --> vec 0) sequentially [first]
  proof
    (forall e.
         &0 < e
         ==> (exists N. forall n. N <= n ==> norm (g n - Cx (&0)) < e))
    ==> (forall e.
             &0 < e
             ==> (exists N.
                      forall n. N <= n ==> norm (lift (Re (g n))) < e)) [sufficient4] by (REWRITE_TAC [COMPLEX_SUB_RZERO; NORM_LIFT] THEN MESON_TAC [COMPLEX_NORM_GE_RE_IM; REAL_LET_TRANS]), part, part2, part3;
    (forall e.
         &0 < e ==> (exists N. forall n. N <= n ==> dist (g n,Cx (&0)) < e))
    ==> (lift o (\n. Re (g n)) --> vec 0) sequentially [sufficient3] by REWRITE_TAC [LIM_SEQUENTIALLY; o_THM; dist; VECTOR_SUB_RZERO], sufficient4;
  qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [LIM_SEQUENTIALLY])), part, part2, part3, part4, sufficient3;
  ((((==>) :bool->bool->bool)
    (((summable :(num->bool)->(num->real^2)->bool)
      ((from :num->num->bool) (k :num)))
     (\(n :num).
      ((((%) :real->real^2->real^2)
        ((Re :real^2->real) ((g :num->real^2) (n :num))))
       ((f :num->real^2) (n :num))))))
   (((summable :(num->bool)->(num->real^2)->bool)
     ((from :num->num->bool) (k :num)))
    (\(n :num).
     (((complex_mul :real^2->real^2->real^2) ((f :num->real^2) (n :num)))
      ((g :num->real^2) (n :num)))))) [second]
  proof
    (\n. Re (g n) % f n) = (\n. f n * g n) [sufficient6] by (REWRITE_TAC [COMPLEX_CMUL; FUN_EQ_THM] THEN ASM_MESON_TAC [REAL; COMPLEX_MUL_SYM]), part, part2, part3, part4;
    ((((=) :bool->bool->bool)
      (((summable :(num->bool)->(num->real^2)->bool)
        ((from :num->num->bool) (k :num)))
       (\(n :num).
        ((((%) :real->real^2->real^2)
          ((Re :real^2->real) ((g :num->real^2) (n :num))))
         ((f :num->real^2) (n :num))))))
     (((summable :(num->bool)->(num->real^2)->bool)
       ((from :num->num->bool) (k :num)))
      (\(n :num).
       (((complex_mul :real^2->real^2->real^2) ((f :num->real^2) (n :num)))
        ((g :num->real^2) (n :num)))))) [sufficient5] by AP_TERM_TAC, sufficient6;
  qed by MATCH_MP_TAC EQ_IMP, sufficient5;
  ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      (((((-->) :(num->real^1)->real^1->(num)net->bool)
         ((((o) :(real->real^1)->(num->real)->num->real^1)
           (lift :real->real^1))
          (\(n :num). ((Re :real^2->real) ((g :num->real^2) (n :num))))))
        ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
       (sequentially :(num)net)))
     (((summable :(num->bool)->(num->real^2)->bool)
       ((from :num->num->bool) (k :num)))
      (\(n :num).
       ((((%) :real->real^2->real^2)
         ((Re :real^2->real) ((g :num->real^2) (n :num))))
        ((f :num->real^2) (n :num)))))))
   (((summable :(num->bool)->(num->real^2)->bool)
     ((from :num->num->bool) (k :num)))
    (\(n :num).
     (((complex_mul :real^2->real^2->real^2) ((f :num->real^2) (n :num)))
      ((g :num->real^2) (n :num)))))) [sufficient2] by ANTS_TAC, part, part2, part3, part4, first, second;
  ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((bounded :(real^2->bool)->bool)
         ((GSPEC :(real^2->bool)->real^2->bool)
          (\(v :real^2).
           (((?) :(num->bool)->bool)
            (\(n :num).
             ((((SETSPEC :real^2->bool->real^2->bool) (v :real^2))
               ((((IN) :num->(num->bool)->bool) (n :num))
                (UNIV :num->bool)))
              (((vsum :(num->bool)->(num->real^2)->real^2)
                ((((..) :num->num->num->bool) (m :num)) (n :num)))
               (f :num->real^2)))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(num->bool)->bool)
          (\(n :num).
           ((((==>) :bool->bool->bool)
             ((((<=) :num->num->bool) (N :num)) (n :num)))
            (((real_le :real->real->bool)
              ((\(n :num).
                ((Re :real^2->real) ((g :num->real^2) (n :num))))
               ((((+) :num->num->num) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((\(n :num).
               ((Re :real^2->real) ((g :num->real^2) (n :num))))
              (n :num)))))))
        (((((-->) :(num->real^1)->real^1->(num)net->bool)
           ((((o) :(real->real^1)->(num->real)->num->real^1)
             (lift :real->real^1))
            (\(n :num). ((Re :real^2->real) ((g :num->real^2) (n :num))))))
          ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
         (sequentially :(num)net)))))
     (((summable :(num->bool)->(num->real^2)->bool)
       ((from :num->num->bool) (k :num)))
      (\(n :num).
       ((((%) :real->real^2->real^2)
         ((\(n :num). ((Re :real^2->real) ((g :num->real^2) (n :num))))
          (n :num))) ((f :num->real^2) (n :num)))))))
   (((summable :(num->bool)->(num->real^2)->bool)
     ((from :num->num->bool) (k :num)))
    (\(n :num).
     (((complex_mul :real^2->real^2->real^2) ((f :num->real^2) (n :num)))
      ((g :num->real^2) (n :num)))))) [sufficient] by ASM_REWRITE_TAC [], part, part2, part3, part4, sufficient2;
qed by MP_TAC
  (ISPECL
     [`f:num->complex`;
     `\n:num. Re(g n)`;
     `N:num`;
     `k:num`;
     `m:num`] SERIES_DIRICHLET), part, part2, part3, part4, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Versions with explicit bounds are sometimes useful.                       *)
(* ------------------------------------------------------------------------- *)

let SERIES_DIRICHLET_COMPLEX_VERY_EXPLICIT = Miz3_inline.prove
 (`!f g B p.
        &0 < B /\ 1 <= p /\
        (!m n. p <= m ==> norm(vsum(m..n) f) <= B) /\
        (!n. p <= n ==> real(g n) /\ &0 <= Re(g n)) /\
        (!n. p <= n ==> Re(g(n + 1)) <= Re(g n))
        ==> !m n. p <= m
                  ==> norm(vsum(m..n) (\k. f k * g k)) <= &2 * B * norm(g m)`,
  ("@binding:Multivariate/canal.ml:2911:4:SERIES_DIRICHLET_COMPLEX_VERY_EXPLICIT:0", {miz|!f g B p. (&0 < B /\
1 <= p /\
(forall m n. p <= m ==> norm (vsum (m..n) f) <= B) /\
(forall n. p <= n ==> real (g n) /\ &0 <= Re (g n)) /\
(forall n. p <= n ==> Re (g (n + 1)) <= Re (g n))
==> (forall m n.
         p <= m
         ==> norm (vsum (m..n) (\k. f k * g k)) <= &2 * B * norm (g m)))
proof
  let f g be num->real^2;
  let B be real;
  let p be num;
  assume &0 < B /\
  1 <= p /\
  (forall m n. p <= m ==> norm (vsum (m..n) f) <= B) /\
  (forall n. p <= n ==> real (g n) /\ &0 <= Re (g n)) /\
  (forall n. p <= n ==> Re (g (n + 1)) <= Re (g n)) [hyp];
  let m n be num;
  assume p <= m [hyp2];
  exists y.
      norm (vsum (m..n) (\k. f k * g k)) <= y /\ y <= &2 * B * norm (g m) [sufficient]
  proof
    take norm (vsum (m..n) (\k. (vsum (p..k) f - vsum (p..k - 1) f) * g k));
    thus norm (vsum (m..n) (\k. f k * g k)) <=
    norm (vsum (m..n) (\k. (vsum (p..k) f - vsum (p..k - 1) f) * g k))
    proof
      now [sufficient23]
        let k be num;
        thus m <= k /\ k <= n
        ==> (\k. f k * g k) k =
            (\k. (vsum (p..k) f - vsum (p..k - 1) f) * g k) k
        proof
          assume m <= k /\ k <= n [hyp8];
          p <= k [first2] by ASM_ARITH_TAC, hyp, hyp2, hyp8;
          f k = vsum (k INSERT (p..k - 1)) f - vsum (p..k - 1) f [second2]
          proof
            f k =
            (if p <= k /\ k <= k - 1
             then vsum (p..k - 1) f
             else f k + vsum (p..k - 1) f) -
            vsum (p..k - 1) f [sufficient27]
            proof
              cases;
              suppose p <= k /\ k <= k - 1 [case_hyp3];
                f k = vsum (p..k - 1) f - vsum (p..k - 1) f [reduced2] by ASM_ARITH_TAC, hyp, hyp2, hyp8, case_hyp3;
              qed by REWRITE_TAC, case_hyp3, reduced2;
              suppose ~(p <= k /\ k <= k - 1) [case_hyp4];
                f k = (f k + vsum (p..k - 1) f) - vsum (p..k - 1) f [reduced3] by VECTOR_ARITH_TAC, hyp, hyp2, hyp8, case_hyp4;
              qed by REWRITE_TAC, case_hyp4, reduced3;
            end;
          qed by SIMP_TAC [VSUM_CLAUSES; FINITE_NUMSEG; IN_NUMSEG], hyp, hyp2, hyp8, sufficient27;
          f k = vsum (p..k) f - vsum (p..k - 1) f [sufficient26] by SUBGOAL_THEN `p:num <= k`
            (fun th -> SIMP_TAC [GSYM (MATCH_MP NUMSEG_RREC th)]), hyp, hyp2, hyp8, first2, second2;
          (*) (f k) = (*) (vsum (p..k) f - vsum (p..k - 1) f) [sufficient25] by AP_TERM_TAC, sufficient26;
          f k * g k = (vsum (p..k) f - vsum (p..k - 1) f) * g k [sufficient24] by AP_THM_TAC, hyp, hyp2, hyp8, sufficient25;
        qed by REWRITE_TAC [], sufficient24;
      end;
      forall x.
          m <= x /\ x <= n
          ==> (\k. f k * g k) x =
              (\k. (vsum (p..k) f - vsum (p..k - 1) f) * g k) x [sufficient22] by X_GEN_TAC `k:num`, hyp, hyp2, sufficient23;
      vsum (m..n) (\k. f k * g k) =
      vsum (m..n) (\k. (vsum (p..k) f - vsum (p..k - 1) f) * g k) [sufficient21] by MATCH_MP_TAC VSUM_EQ_NUMSEG, sufficient22;
      norm (vsum (m..n) (\k. f k * g k)) =
      norm (vsum (m..n) (\k. (vsum (p..k) f - vsum (p..k - 1) f) * g k)) [sufficient20] by AP_TERM_TAC, sufficient21;
    qed by MATCH_MP_TAC REAL_EQ_IMP_LE, sufficient20;
    thus norm (vsum (m..n) (\k. (vsum (p..k) f - vsum (p..k - 1) f) * g k)) <=
    &2 * B * norm (g m)
    proof
      norm
      (if m <= n
       then g (n + 1) * vsum (p..n) f -
            g m * vsum (p..m - 1) f -
            vsum (m..n) (\k. (g (k + 1) - g k) * vsum (p..k) f)
       else vec 0) <=
      &2 * B * norm (g m) [sufficient3]
      proof
        cases;
        suppose m <= n [case_hyp];
          exists y.
              norm (vsum (m..n) (\k. (g (k + 1) - g k) * vsum (p..k) f)) <= y /\
              y <=
              &2 * B * norm (g m) -
              norm (g (n + 1) * vsum (p..n) f) -
              norm (g m * vsum (p..m - 1) f) [sufficient5]
          proof
            take sum (m..n) (\k. norm (g (k + 1) - g k) * B);
            thus norm (vsum (m..n) (\k. (g (k + 1) - g k) * vsum (p..k) f)) <=
            sum (m..n) (\k. norm (g (k + 1) - g k) * B)
            proof
              now [sufficient17]
                let k be num;
                thus m <= k /\ k <= n
                ==> norm ((g (k + 1) - g k) * vsum (p..k) f) <=
                    norm (g (k + 1) - g k) * B
                proof
                  assume m <= k /\ k <= n [hyp7];
                  &0 <= norm (g (k + 1) - g k) /\
                  norm (g (k + 1) - g k) <= norm (g (k + 1) - g k) /\
                  &0 <= norm (vsum (p..k) f) /\
                  norm (vsum (p..k) f) <= B [sufficient19] by ASM_SIMP_TAC [REAL_LE_REFL; LE_REFL; NORM_POS_LE], hyp, hyp2, case_hyp, hyp7;
                  norm (g (k + 1) - g k) * norm (vsum (p..k) f) <=
                  norm (g (k + 1) - g k) * B [sufficient18] by MATCH_MP_TAC REAL_LE_MUL2, sufficient19;
                qed by REWRITE_TAC [COMPLEX_NORM_MUL], sufficient18;
              end;
              forall x.
                  m <= x /\ x <= n
                  ==> norm ((g (x + 1) - g x) * vsum (p..x) f) <=
                      norm (g (x + 1) - g x) * B [sufficient16] by X_GEN_TAC `k:num`, hyp, hyp2, case_hyp, sufficient17;
              FINITE (m..n) /\
              (forall x.
                   x IN m..n
                   ==> norm ((\k. (g (k + 1) - g k) * vsum (p..k) f) x) <=
                       (\k. norm (g (k + 1) - g k) * B) x) [sufficient15] by REWRITE_TAC [IN_NUMSEG; FINITE_NUMSEG], sufficient16;
            qed by MATCH_MP_TAC VSUM_NORM_LE, sufficient15;
            thus sum (m..n) (\k. norm (g (k + 1) - g k) * B) <=
            &2 * B * norm (g m) -
            norm (g (n + 1) * vsum (p..n) f) -
            norm (g m * vsum (p..m - 1) f)
            proof
              exists y.
                  sum (m..n) (\k. norm (g (k + 1) - g k) * B) <= y /\
                  y <=
                  &2 * B * norm (g m) -
                  norm (g (n + 1) * vsum (p..n) f) -
                  norm (g m * vsum (p..m - 1) f) [sufficient6]
              proof
                take sum (m..n) (\k. Re (g k) - Re (g (k + 1))) * B;
                thus sum (m..n) (\k. norm (g (k + 1) - g k) * B) <=
                sum (m..n) (\k. Re (g k) - Re (g (k + 1))) * B
                proof
                  forall i.
                      m <= i /\ i <= n
                      ==> (\k. norm (g (k + 1) - g k)) i =
                          (\k. Re (g k) - Re (g (k + 1))) i [sufficient14]
                  proof
                    let i be num;
                    assume m <= i /\ i <= n [hyp6];
                    p <= i /\ p <= i + 1 [fact] by ASM_ARITH_TAC, hyp, hyp2, case_hyp, hyp6;
                  qed by ASM_SIMP_TAC [REAL_NORM; REAL_SUB; RE_SUB; REAL_ARITH `abs(x - y) = y - x <=> x <= y`], hyp, hyp2, case_hyp, hyp6, fact;
                  sum (m..n) (\k. norm (g (k + 1) - g k)) =
                  sum (m..n) (\k. Re (g k) - Re (g (k + 1))) [sufficient13] by MATCH_MP_TAC SUM_EQ_NUMSEG, sufficient14;
                  sum (m..n) (\k. norm (g (k + 1) - g k)) <=
                  sum (m..n) (\k. Re (g k) - Re (g (k + 1))) [sufficient12] by MATCH_MP_TAC REAL_EQ_IMP_LE, sufficient13;
                qed by ASM_SIMP_TAC [SUM_RMUL; REAL_LE_RMUL_EQ], hyp, hyp2, case_hyp, sufficient12;
                thus sum (m..n) (\k. Re (g k) - Re (g (k + 1))) * B <=
                &2 * B * norm (g m) -
                norm (g (n + 1) * vsum (p..n) f) -
                norm (g m * vsum (p..m - 1) f)
                proof
                  p <= m /\ p <= m + 1 /\ p <= n /\ p <= n + 1 [first] by ASM_ARITH_TAC, hyp, hyp2, case_hyp;
                  now [second]
                    assume p <= m + 1 [hyp3];
                    assume p <= n [hyp4];
                    assume p <= n + 1 [hyp5];
                    thus &0 <=
                    &2 * norm (g m) -
                    (Re (g m) - Re (g (n + 1)) + norm (g (n + 1)) + norm (g m)) by (ASM_SIMP_TAC [REAL_NORM; real_abs] THEN REAL_ARITH_TAC), hyp, hyp2, case_hyp, hyp3, hyp4, hyp5;
                  end;
                  &0 <=
                  &2 * norm (g m) -
                  (Re (g m) - Re (g (n + 1)) + norm (g (n + 1)) + norm (g m)) [sufficient11] by SUBGOAL_THEN `p <= m /\ p <= m + 1 /\ p <= n /\ p <= n + 1`
                    STRIP_ASSUME_TAC, hyp, hyp2, case_hyp, first, second;
                  &0 <= B /\
                  &0 <=
                  &2 * norm (g m) -
                  (Re (g m) - Re (g (n + 1)) + norm (g (n + 1)) + norm (g m)) [sufficient10] by ASM_SIMP_TAC [REAL_LT_IMP_LE], hyp, hyp2, case_hyp, sufficient11;
                  &0 <=
                  B *
                  (&2 * norm (g m) -
                   (Re (g m) - Re (g (n + 1)) + norm (g (n + 1)) + norm (g m))) [sufficient9] by MATCH_MP_TAC REAL_LE_MUL, sufficient10;
                  norm (g (n + 1)) * norm (vsum (p..n) f) <= norm (g (n + 1)) * B /\
                  norm (g m) * norm (vsum (p..m - 1) f) <= norm (g m) * B /\
                  &0 <=
                  B *
                  (&2 * norm (g m) -
                   (Re (g m) - Re (g (n + 1)) + norm (g (n + 1)) + norm (g m))) [sufficient8] by REPEAT
                    (thenl_ CONJ_TAC
                       [then_ (MATCH_MP_TAC REAL_LE_LMUL) (ASM_SIMP_TAC [NORM_POS_LE; LE_REFL]);
                       ALL_TAC]), hyp, hyp2, case_hyp, sufficient9;
                  (Re (g m) - Re (g (n + 1))) * B <=
                  &2 * B * norm (g m) -
                  norm (g (n + 1)) * norm (vsum (p..n) f) -
                  norm (g m) * norm (vsum (p..m - 1) f) [sufficient7] by MATCH_MP_TAC
                    (REAL_ARITH
                       `w * n1 <= w * B /\ z * n2 <= z * B /\ &0 <= B * (&2 * y - (x + w + z))
                      ==> x * B <= &2 * B * y - w * n1 - z * n2`), sufficient8;
                qed by ASM_REWRITE_TAC [SUM_DIFFS; COMPLEX_NORM_MUL], hyp, hyp2, case_hyp, sufficient7;
              end;
            qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient6;
          end;
          norm (vsum (m..n) (\k. (g (k + 1) - g k) * vsum (p..k) f)) <=
          &2 * B * norm (g m) -
          norm (g (n + 1) * vsum (p..n) f) -
          norm (g m * vsum (p..m - 1) f) [sufficient4] by MATCH_MP_TAC REAL_LE_TRANS, sufficient5;
          norm
          (g (n + 1) * vsum (p..n) f -
           g m * vsum (p..m - 1) f -
           vsum (m..n) (\k. (g (k + 1) - g k) * vsum (p..k) f)) <=
          &2 * B * norm (g m) [reduced] by MATCH_MP_TAC
            (NORM_ARITH
               `norm(c) <= e - norm(a) - norm(b) ==> norm(a - b - c) <= e`), sufficient4;
        qed by REWRITE_TAC, case_hyp, reduced;
        suppose ~(m <= n) [case_hyp2];
        qed by ASM_SIMP_TAC [NORM_0; REAL_LE_MUL; REAL_POS; REAL_LT_IMP_LE; NORM_POS_LE], hyp, hyp2, case_hyp2;
      end;
      norm (vsum (m..n) (\k. g k * (vsum (p..k) f - vsum (p..k - 1) f))) <=
      &2 * B * norm (g m) [sufficient2] by REWRITE_TAC [MATCH_MP BILINEAR_VSUM_PARTIAL_PRE BILINEAR_COMPLEX_MUL], sufficient3;
    qed by ONCE_REWRITE_TAC [COMPLEX_MUL_SYM], sufficient2;
  end;
qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient;
|miz}));;

let SERIES_DIRICHLET_COMPLEX_EXPLICIT = Miz3_inline.prove
 (`!f g p q.
           1 <= p /\
           bounded {vsum (q..n) f | n IN (:num)} /\
           (!n. p <= n ==> real(g n) /\ &0 <= Re(g n)) /\
           (!n. p <= n ==> Re(g(n + 1)) <= Re(g n))
           ==> ?B. &0 < B /\
                   !m n. p <= m
                         ==> norm(vsum(m..n) (\k. f k * g k))
                                 <= B * norm(g m)`,
  ("@binding:Multivariate/canal.ml:2968:4:SERIES_DIRICHLET_COMPLEX_EXPLICIT:0", {miz|!f g p q. (1 <= p /\
bounded {vsum (q..n) f | n IN (:num)} /\
(forall n. p <= n ==> real (g n) /\ &0 <= Re (g n)) /\
(forall n. p <= n ==> Re (g (n + 1)) <= Re (g n))
==> (exists B.
         &0 < B /\
         (forall m n.
              p <= m
              ==> norm (vsum (m..n) (\k. f k * g k)) <= B * norm (g m))))
proof
  let f g be num->real^2;
  let p q be num;
  assume 1 <= p /\
  bounded {vsum (q..n) f | n IN (:num)} /\
  (forall n. p <= n ==> real (g n) /\ &0 <= Re (g n)) /\
  (forall n. p <= n ==> Re (g (n + 1)) <= Re (g n)) [hyp];
  1 <= p [part] by MESON_TAC, hyp;
  bounded {vsum (q..n) f | n IN (:num)} [part2] by MESON_TAC, hyp;
  forall n. p <= n ==> real (g n) /\ &0 <= Re (g n) [part3] by MESON_TAC, hyp;
  forall n. p <= n ==> Re (g (n + 1)) <= Re (g n) [part4] by MESON_TAC, hyp;
  bounded {vsum (m..n) f | m IN (:num) /\ n IN (:num)} [fact] by MATCH_MP BOUNDED_PARTIAL_SUMS, part2;
  now [sufficient4]
    let B be real;
    thus &0 < B /\ (forall m n. norm (vsum (m..n) f) <= B)
    ==> (exists B.
             &0 < B /\
             (forall m n.
                  p <= m
                  ==> norm (vsum (m..n) (\k. f k * g k)) <= B * norm (g m)))
    proof
      assume &0 < B /\ (forall m n. norm (vsum (m..n) f) <= B) [hyp2];
      &0 < B [part5] by MESON_TAC, hyp2;
      forall m n. norm (vsum (m..n) f) <= B [part6] by MESON_TAC, hyp2;
      take &2 * B;
      &0 < B /\
      1 <= p /\
      (forall m n. p <= m ==> norm (vsum (m..n) f) <= B) /\
      (forall n. p <= n ==> real (g n) /\ &0 <= Re (g n)) /\
      (forall n. p <= n ==> Re (g (n + 1)) <= Re (g n)) [sufficient6] by ASM_SIMP_TAC [], part, part3, part4, part5, part6;
      forall m n.
          p <= m
          ==> norm (vsum (m..n) (\k. f k * g k)) <= &2 * B * norm (g m) [sufficient5] by MATCH_MP_TAC SERIES_DIRICHLET_COMPLEX_VERY_EXPLICIT, sufficient6;
    qed by ASM_SIMP_TAC [GSYM REAL_MUL_ASSOC; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH], part, part3, part4, part5, part6, sufficient5;
  end;
  forall b.
      &0 < b /\ (forall m n. norm (vsum (m..n) f) <= b)
      ==> (exists B.
               &0 < B /\
               (forall m n.
                    p <= m
                    ==> norm (vsum (m..n) (\k. f k * g k)) <=
                        B * norm (g m))) [sufficient3] by X_GEN_TAC `B:real`, part, part3, part4, sufficient4;
  forall b.
      &0 < b /\
      (forall x m n. x = vsum (m..n) f ==> norm (vsum (m..n) f) <= b)
      ==> (exists B.
               &0 < B /\
               (forall m n.
                    p <= m
                    ==> norm (vsum (m..n) (\k. f k * g k)) <=
                        B * norm (g m))) [sufficient2] by REWRITE_TAC
    [MESON [] `(!x a b. x = f a b ==> p a b) <=> (!a b. p a b)`], sufficient3;
  bounded {vsum (m..n) f | m IN (:num) /\ n IN (:num)}
  ==> (exists B.
           &0 < B /\
           (forall m n.
                p <= m
                ==> norm (vsum (m..n) (\k. f k * g k)) <= B * norm (g m))) [sufficient] by SIMP_TAC [BOUNDED_POS; IN_ELIM_THM; IN_UNIV; LEFT_IMP_EXISTS_THM], part, part3, part4, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Integrals and complex multiplication.                                     *)
(* ------------------------------------------------------------------------- *)

let HAS_INTEGRAL_COMPLEX_LMUL = Miz3_inline.prove
 (`!f y i c. (f has_integral y) i ==> ((\x. c * f(x)) has_integral (c * y)) i`,
  ("@binding:Multivariate/canal.ml:2991:4:HAS_INTEGRAL_COMPLEX_LMUL:0", {miz|!(f:real^?1680860->real^2) y i c. ((f has_integral y) i ==> ((\x. c * f x) has_integral c * y) i)
proof
  let f be real^?1680860->real^2;
  let y be real^2;
  let i be real^?1680860->bool;
  let c be real^2;
  assume (f has_integral y) i [hyp];
  (f has_integral y) i /\ linear ((*) c) [sufficient] by (ASM_REWRITE_TAC [linear; COMPLEX_CMUL] THEN CONV_TAC COMPLEX_RING), hyp;
qed by MATCH_MP_TAC (REWRITE_RULE [o_DEF] HAS_INTEGRAL_LINEAR), sufficient;
|miz}));;

let HAS_INTEGRAL_COMPLEX_RMUL = Miz3_inline.prove
 (`!f y i c. (f has_integral y) i ==> ((\x. f(x) * c) has_integral (y * c)) i`,
  ("@binding:Multivariate/canal.ml:2997:4:HAS_INTEGRAL_COMPLEX_RMUL:0", {miz|!(f:real^?1680898->real^2) y i c. ((f has_integral y) i ==> ((\x. f x * c) has_integral y * c) i) by (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN REWRITE_TAC [HAS_INTEGRAL_COMPLEX_LMUL]);
|miz}));;

let HAS_INTEGRAL_COMPLEX_0 = Miz3_inline.prove
 (`!s. ((\x. Cx(&0)) has_integral Cx(&0)) s`,
  ("@binding:Multivariate/canal.ml:3002:4:HAS_INTEGRAL_COMPLEX_0:0", {miz|!(s:real^?1680917->bool). (((\x. Cx (&0)) has_integral Cx (&0)) s) by REWRITE_TAC [GSYM COMPLEX_VEC_0; HAS_INTEGRAL_0];
|miz}));;

let INTEGRABLE_COMPLEX_LMUL = Miz3_inline.prove
 (`!f:real^N->complex s c.
        f integrable_on s ==> (\x. c * f x) integrable_on s`,
  ("@binding:Multivariate/canal.ml:3006:4:INTEGRABLE_COMPLEX_LMUL:0", {miz|!(f:real^N->real^2) s c. (f integrable_on s ==> (\x. c * f x) integrable_on s) by (REWRITE_TAC [integrable_on] THEN MESON_TAC [HAS_INTEGRAL_COMPLEX_LMUL]);
|miz}));;

let INTEGRABLE_COMPLEX_RMUL = Miz3_inline.prove
 (`!f:real^N->complex s c.
        f integrable_on s ==> (\x. f x * c) integrable_on s`,
  ("@binding:Multivariate/canal.ml:3011:4:INTEGRABLE_COMPLEX_RMUL:0", {miz|!(f:real^N->real^2) s c. (f integrable_on s ==> (\x. f x * c) integrable_on s) by (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN REWRITE_TAC [INTEGRABLE_COMPLEX_LMUL]);
|miz}));;

let INTEGRABLE_COMPLEX_0 = Miz3_inline.prove
 (`!s. (\x. Cx(&0)) integrable_on s`,
  ("@binding:Multivariate/canal.ml:3017:4:INTEGRABLE_COMPLEX_0:0", {miz|!(s:real^?1680992->bool). ((\x. Cx (&0)) integrable_on s) by (REWRITE_TAC [integrable_on] THEN MESON_TAC [HAS_INTEGRAL_COMPLEX_0]);
|miz}));;

let INTEGRABLE_COMPLEX_LMUL_EQ = Miz3_inline.prove
 (`!f:real^N->complex s c.
        (\x. c * f x) integrable_on s <=> c = Cx(&0) \/ f integrable_on s`,
  ("@binding:Multivariate/canal.ml:3021:4:INTEGRABLE_COMPLEX_LMUL_EQ:0", {miz|!(f:real^N->real^2) s c. ((\x. c * f x) integrable_on s <=> c = Cx (&0) \/ f integrable_on s)
proof
  now [branch]
    let c be real^2;
    let f be real^N->real^2;
    let s be real^N->bool;
    assume (\x. c * f x) integrable_on s [hyp];
    thus c = Cx (&0) \/ f integrable_on s
    proof
      cases;
      suppose c = Cx (&0) [case_hyp];
      qed by ASM_REWRITE_TAC [], case_hyp;
      suppose ~(c = Cx (&0)) [case_hyp2];
        (\x. inv c * (\x. c * f x) x) integrable_on s ==> f integrable_on s [sufficient2] by ASM_SIMP_TAC [COMPLEX_MUL_ASSOC; COMPLEX_MUL_LID; COMPLEX_MUL_LINV; ETA_AX], case_hyp2;
        f integrable_on s [sufficient] by FIRST_X_ASSUM
          ((o) ((o) MP_TAC (SPEC `inv c:complex`))
             (MATCH_MP INTEGRABLE_COMPLEX_LMUL)), hyp, case_hyp2, sufficient2;
      qed by ASM_REWRITE_TAC [], hyp, case_hyp2, sufficient;
    end;
  end;
  now [branch2]
    let c be real^2;
    let f be real^N->real^2;
    let s be real^N->bool;
    assume c = Cx (&0) [hyp2];
    thus (\x. c * f x) integrable_on s
    proof
      (\x. Cx (&0)) integrable_on s [sufficient3] by REWRITE_TAC [INTEGRABLE_COMPLEX_0];
    qed by ASM_SIMP_TAC [INTEGRABLE_COMPLEX_LMUL; COMPLEX_MUL_LZERO], hyp2, sufficient3;
  end;
  now [branch3]
    let c be real^2;
    let f be real^N->real^2;
    let s be real^N->bool;
    assume f integrable_on s [hyp3];
    thus (\x. c * f x) integrable_on s by ASM_SIMP_TAC [INTEGRABLE_COMPLEX_LMUL; COMPLEX_MUL_LZERO], hyp3;
  end;
qed by REPEAT (orelse_ STRIP_TAC EQ_TAC), branch, branch2, branch3;
|miz}));;

let INTEGRABLE_COMPLEX_RMUL_EQ = Miz3_inline.prove
 (`!f:real^N->complex s c.
        (\x. f x * c) integrable_on s <=> c = Cx(&0) \/ f integrable_on s`,
  ("@binding:Multivariate/canal.ml:3032:4:INTEGRABLE_COMPLEX_RMUL_EQ:0", {miz|!(f:real^N->real^2) s c. ((\x. f x * c) integrable_on s <=> c = Cx (&0) \/ f integrable_on s) by (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN REWRITE_TAC [INTEGRABLE_COMPLEX_LMUL_EQ]);
|miz}));;

let INTEGRAL_COMPLEX_LMUL = Miz3_inline.prove
 (`!f:real^N->complex s c.
        f integrable_on s ==> integral s (\x. c * f x) = c * integral s f`,
  ("@binding:Multivariate/canal.ml:3038:4:INTEGRAL_COMPLEX_LMUL:0", {miz|!(f:real^N->real^2) s c. (f integrable_on s ==> integral s (\x. c * f x) = c * integral s f)
proof
  let f be real^N->real^2;
  let s be real^N->bool;
  let c be real^2;
  assume f integrable_on s [hyp];
  (f has_integral integral s f) s [sufficient2] by ASM_SIMP_TAC [INTEGRABLE_INTEGRAL], hyp;
  ((\x. c * f x) has_integral c * integral s f) s [sufficient] by MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL, sufficient2;
qed by MATCH_MP_TAC INTEGRAL_UNIQUE, sufficient;
|miz}));;

let INTEGRAL_COMPLEX_RMUL = Miz3_inline.prove
 (`!f:real^N->complex s c.
        f integrable_on s ==> integral s (\x. f x * c) = integral s f * c`,
  ("@binding:Multivariate/canal.ml:3045:4:INTEGRAL_COMPLEX_RMUL:0", {miz|!(f:real^N->real^2) s c. (f integrable_on s ==> integral s (\x. f x * c) = integral s f * c) by (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN REWRITE_TAC [INTEGRAL_COMPLEX_LMUL]);
|miz}));;

let ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL = Miz3_inline.prove
 (`!f s c. f absolutely_integrable_on s
           ==> (\x. c * f x) absolutely_integrable_on s`,
  ("@binding:Multivariate/canal.ml:3051:4:ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL:0", {miz|!(f:real^?1681182->real^2) s c. (f absolutely_integrable_on s
==> (\x. c * f x) absolutely_integrable_on s) by SIMP_TAC [absolutely_integrable_on; INTEGRABLE_COMPLEX_LMUL; COMPLEX_NORM_MUL; LIFT_CMUL; INTEGRABLE_CMUL];
|miz}));;

let ABSOLUTELY_INTEGRABLE_COMPLEX_RMUL = Miz3_inline.prove
 (`!f s c. f absolutely_integrable_on s
           ==> (\x. f x * c) absolutely_integrable_on s`,
  ("@binding:Multivariate/canal.ml:3057:4:ABSOLUTELY_INTEGRABLE_COMPLEX_RMUL:0", {miz|!(f:real^?1681211->real^2) s c. (f absolutely_integrable_on s
==> (\x. f x * c) absolutely_integrable_on s) by (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN REWRITE_TAC [ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL]);
|miz}));;

let REAL_COMPLEX_INTEGRAL = Miz3_inline.prove
 (`!f:real^N->complex s.
     f integrable_on s /\ (!x. x IN s ==> real(f x)) ==> real(integral s f)`,
  ("@binding:Multivariate/canal.ml:3063:4:REAL_COMPLEX_INTEGRAL:0", {miz|!(f:real^N->real^2) s. (f integrable_on s /\ (forall x. x IN s ==> real (f x))
==> real (integral s f))
proof
  forall (f :real^N->real^2) s.
      (f :real^N->real^2) integrable_on s /\
      (forall x. x IN s ==> (f :real^N->real^2) x$2 = &0)
      ==> drop (integral s (\x. lift ((f :real^N->real^2) x$2))) = &0 [sufficient2]
  proof
    let f be real^N->real^2;
    let s be real^N->bool;
    assume f integrable_on s /\ (forall x. x IN s ==> f x$2 = &0) [hyp];
    forall x. x IN s ==> (\x. lift (f x$2)) x = vec 0 [sufficient4] by ASM_REWRITE_TAC [GSYM LIFT_NUM; LIFT_EQ], hyp;
    integral s (\x. lift (f x$2)) = vec 0 [sufficient3] by MATCH_MP_TAC INTEGRAL_EQ_0, sufficient4;
  qed by REWRITE_TAC [GSYM LIFT_EQ; LIFT_DROP; LIFT_NUM], sufficient3;
  forall (f :real^N->real^2) s.
      (f :real^N->real^2) integrable_on s /\
      (forall x. x IN s ==> (f :real^N->real^2) x$2 = &0)
      ==> integral s (f :real^N->real^2)$2 = &0 [sufficient] by SIMP_TAC [INTEGRAL_COMPONENT], sufficient2;
qed by REWRITE_TAC [real; IM_DEF], sufficient;
|miz}));;

let INTEGRABLE_BOUNDED_VARIATION_COMPLEX_LMUL = Miz3_inline.prove
 (`!f g a b.
        f integrable_on interval[a,b] /\
        g has_bounded_variation_on interval[a,b]
        ==> (\x. g x * f x) integrable_on interval[a,b]`,
  ("@binding:Multivariate/canal.ml:3071:4:INTEGRABLE_BOUNDED_VARIATION_COMPLEX_LMUL:0", {miz|(forall f g a b.
    f integrable_on interval [a,b] /\
    g has_bounded_variation_on interval [a,b]
    ==> (\x. g x * f x) integrable_on interval [a,b])
proof
  let f g be real^1->real^2;
  let a b be real^1;
  assume (f integrable_on interval [a,b] /\
  g has_bounded_variation_on interval [a,b]) [hyp];
  (bilinear (*) /\
  f integrable_on interval [a,b] /\
  g has_bounded_variation_on interval [a,b]) [sufficient] by ASM_REWRITE_TAC [BILINEAR_COMPLEX_MUL], hyp;
qed by MATCH_MP_TAC INTEGRABLE_BOUNDED_VARIATION_BILINEAR_LMUL, sufficient;
|miz}));;

let INTEGRABLE_BOUNDED_VARIATION_COMPLEX_RMUL = Miz3_inline.prove
 (`!f g a b.
        f integrable_on interval[a,b] /\
        g has_bounded_variation_on interval[a,b]
        ==> (\x. f x * g x) integrable_on interval[a,b]`,
  ("@binding:Multivariate/canal.ml:3080:4:INTEGRABLE_BOUNDED_VARIATION_COMPLEX_RMUL:0", {miz|(forall f g a b.
    f integrable_on interval [a,b] /\
    g has_bounded_variation_on interval [a,b]
    ==> (\x. f x * g x) integrable_on interval [a,b]) by (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN REWRITE_TAC [INTEGRABLE_BOUNDED_VARIATION_COMPLEX_LMUL]);
|miz}));;

let HAS_BOUNDED_VARIATION_ON_COMPLEX_MUL = Miz3_inline.prove
 (`!f g:real^1->complex s.
        f has_bounded_variation_on s /\
        g has_bounded_variation_on s /\
        is_interval s
        ==> (\x. f x * g x) has_bounded_variation_on s`,
  ("@binding:Multivariate/canal.ml:3088:4:HAS_BOUNDED_VARIATION_ON_COMPLEX_MUL:0", {miz|forall f g s.
    f has_bounded_variation_on s /\
    g has_bounded_variation_on s /\
    is_interval s
    ==> (\x. f x * g x) has_bounded_variation_on s
proof
  let f g be real^1->real^2;
  let s be real^1->bool;
  now [first]
    assume (\x. lift (Re (f x))) has_bounded_variation_on s [hyp];
    assume (\x. lift (Im (f x))) has_bounded_variation_on s [hyp2];
    assume (\x. lift (Re (g x))) has_bounded_variation_on s [hyp3];
    assume (\x. lift (Im (g x))) has_bounded_variation_on s [hyp4];
    assume is_interval s [hyp5];
    thus (\x. Re (f x) % lift (Re (g x)) - Im (f x) % lift (Im (g x))) has_bounded_variation_on
    s
    proof
      (\x. Re (f x) % lift (Re (g x))) has_bounded_variation_on s /\
      (\x. Im (f x) % lift (Im (g x))) has_bounded_variation_on s [sufficient4]
      proof
        thus (\x. Re (f x) % lift (Re (g x))) has_bounded_variation_on s
        proof
          (\x. lift (Re (f x))) has_bounded_variation_on s /\
          (\x. lift (Re (g x))) has_bounded_variation_on s /\
          is_interval s [sufficient8] by ASM_REWRITE_TAC [], hyp, hyp3, hyp5;
          (\x. drop (lift (Re (f x))) % lift (Re (g x))) has_bounded_variation_on
          s [sufficient7] by MATCH_MP_TAC HAS_BOUNDED_VARIATION_ON_MUL, sufficient8;
        qed by GEN_REWRITE_TAC ((o) ((o) LAND_CONV BINDER_CONV) LAND_CONV) [GSYM LIFT_DROP], hyp, hyp2, hyp3, hyp4, hyp5, sufficient7;
        thus (\x. Im (f x) % lift (Im (g x))) has_bounded_variation_on s
        proof
          (\x. lift (Im (f x))) has_bounded_variation_on s /\
          (\x. lift (Im (g x))) has_bounded_variation_on s /\
          is_interval s [sufficient6] by ASM_REWRITE_TAC [], hyp2, hyp4, hyp5;
          (\x. drop (lift (Im (f x))) % lift (Im (g x))) has_bounded_variation_on
          s [sufficient5] by MATCH_MP_TAC HAS_BOUNDED_VARIATION_ON_MUL, sufficient6;
        qed by GEN_REWRITE_TAC ((o) ((o) LAND_CONV BINDER_CONV) LAND_CONV) [GSYM LIFT_DROP], hyp, hyp2, hyp3, hyp4, hyp5, sufficient5;
      end;
    qed by MATCH_MP_TAC HAS_BOUNDED_VARIATION_ON_SUB, sufficient4;
  end;
  now [second]
    assume (\x. lift (Re (f x))) has_bounded_variation_on s [hyp6];
    assume (\x. lift (Im (f x))) has_bounded_variation_on s [hyp7];
    assume (\x. lift (Re (g x))) has_bounded_variation_on s [hyp8];
    assume (\x. lift (Im (g x))) has_bounded_variation_on s [hyp9];
    assume is_interval s [hyp10];
    thus (\x. Re (f x) % lift (Im (g x)) + Im (f x) % lift (Re (g x))) has_bounded_variation_on
    s
    proof
      (\x. Re (f x) % lift (Im (g x))) has_bounded_variation_on s /\
      (\x. Im (f x) % lift (Re (g x))) has_bounded_variation_on s [sufficient9]
      proof
        thus (\x. Re (f x) % lift (Im (g x))) has_bounded_variation_on s
        proof
          (\x. lift (Re (f x))) has_bounded_variation_on s /\
          (\x. lift (Im (g x))) has_bounded_variation_on s /\
          is_interval s [sufficient13] by ASM_REWRITE_TAC [], hyp6, hyp9, hyp10;
          (\x. drop (lift (Re (f x))) % lift (Im (g x))) has_bounded_variation_on
          s [sufficient12] by MATCH_MP_TAC HAS_BOUNDED_VARIATION_ON_MUL, sufficient13;
        qed by GEN_REWRITE_TAC ((o) ((o) LAND_CONV BINDER_CONV) LAND_CONV) [GSYM LIFT_DROP], hyp6, hyp7, hyp8, hyp9, hyp10, sufficient12;
        thus (\x. Im (f x) % lift (Re (g x))) has_bounded_variation_on s
        proof
          (\x. lift (Im (f x))) has_bounded_variation_on s /\
          (\x. lift (Re (g x))) has_bounded_variation_on s /\
          is_interval s [sufficient11] by ASM_REWRITE_TAC [], hyp7, hyp8, hyp10;
          (\x. drop (lift (Im (f x))) % lift (Re (g x))) has_bounded_variation_on
          s [sufficient10] by MATCH_MP_TAC HAS_BOUNDED_VARIATION_ON_MUL, sufficient11;
        qed by GEN_REWRITE_TAC ((o) ((o) LAND_CONV BINDER_CONV) LAND_CONV) [GSYM LIFT_DROP], hyp6, hyp7, hyp8, hyp9, hyp10, sufficient10;
      end;
    qed by MATCH_MP_TAC HAS_BOUNDED_VARIATION_ON_ADD, sufficient9;
  end;
  ((\x. lift (Re (f x))) has_bounded_variation_on s /\
   (\x. lift (Im (f x))) has_bounded_variation_on s) /\
  ((\x. lift (Re (g x))) has_bounded_variation_on s /\
   (\x. lift (Im (g x))) has_bounded_variation_on s) /\
  is_interval s
  ==> (\x. Re (f x) % lift (Re (g x)) - Im (f x) % lift (Im (g x))) has_bounded_variation_on
      s /\
      (\x. Re (f x) % lift (Im (g x)) + Im (f x) % lift (Re (g x))) has_bounded_variation_on
      s [sufficient3] by REPEAT STRIP_TAC, first, second;
  ((\x. lift (Re (f x))) has_bounded_variation_on s /\
   (\x. lift (Im (f x))) has_bounded_variation_on s) /\
  ((\x. lift (Re (g x))) has_bounded_variation_on s /\
   (\x. lift (Im (g x))) has_bounded_variation_on s) /\
  is_interval s
  ==> (\x.
           lift
           (Re
           (complex
           (Re (f x) * Re (g x) - Im (f x) * Im (g x),
            Re (f x) * Im (g x) + Im (f x) * Re (g x))))) has_bounded_variation_on
      s /\
      (\x.
           lift
           (Im
           (complex
           (Re (f x) * Re (g x) - Im (f x) * Im (g x),
            Re (f x) * Im (g x) + Im (f x) * Re (g x))))) has_bounded_variation_on
      s [sufficient2] by SIMP_TAC [RE; IM; LIFT_ADD; LIFT_SUB; LIFT_CMUL], sufficient3;
  (forall i.
       1 <= i /\ i <= dimindex (:2)
       ==> (\x. lift (f x$i)) has_bounded_variation_on s) /\
  (forall i.
       1 <= i /\ i <= dimindex (:2)
       ==> (\x. lift (g x$i)) has_bounded_variation_on s) /\
  is_interval s
  ==> (forall i.
           1 <= i /\ i <= dimindex (:2)
           ==> (\x. lift ((\x. f x * g x) x$i)) has_bounded_variation_on
               s) [sufficient] by REWRITE_TAC [complex_mul; DIMINDEX_2; FORALL_2; GSYM IM_DEF; GSYM RE_DEF], sufficient2;
qed by ONCE_REWRITE_TAC [HAS_BOUNDED_VARIATION_ON_COMPONENTWISE], sufficient;
|miz}));;

let HAS_BOUNDED_VARIATION_ON_COMPLEX_INV = Miz3_inline.prove
 (`!f s e. f has_bounded_variation_on s /\
             &0 < e /\ (!x. x IN s ==> e <= norm(f x))
           ==> (\x. inv(f x)) has_bounded_variation_on s`,
  ("@binding:Multivariate/canal.ml:3105:4:HAS_BOUNDED_VARIATION_ON_COMPLEX_INV:0", {miz|!f s e.
    f has_bounded_variation_on s /\
    real_lt (real_of_num 0) e /\
    (!x. x IN s ==> real_le e (vector_norm (f x)))
    ==> (\x. complex_inv (f x)) has_bounded_variation_on s [1]
proof
  !e f s.
      f has_bounded_variation_on s /\
      real_lt (real_of_num 0) e /\
      (!x. x IN s ==> real_le e (vector_norm (f x)))
      ==> (\x. complex_inv (f x)) has_bounded_variation_on s [2]
  proof
    let e be real;
    let f be real^1->real^2;
    let s be real^1->bool;
    (!x. x IN s ==> real_le e (vector_norm (f x)))
    ==> real_lt (real_of_num 0) e
    ==> f has_bounded_variation_on s
    ==> (\x. complex_inv (f x)) has_bounded_variation_on s [3]
    proof
      assume !x. x IN s ==> real_le e (vector_norm (f x)) [4];
      assume real_lt (real_of_num 0) e [5];
      !B.
          (!d t.
               d division_of t /\ t SUBSET s
               ==> real_le
                   (sum d
                   (\k.
                        vector_norm
                        (vector_sub (f (interval_upperbound k))
                        (f (interval_lowerbound k)))))
                   B)
          ==> real_lt (real_of_num 0) B
          ==> (?B.
                   real_lt (real_of_num 0) B /\
                   (!d t.
                        d division_of t /\ t SUBSET s
                        ==> real_le
                            (sum d
                            (\k.
                                 vector_norm
                                 (vector_sub
                                  (complex_inv
                                  (f (interval_upperbound k)))
                                 (complex_inv
                                 (f (interval_lowerbound k))))))
                            B)) [6]
      proof
        let B be real;
        assume !d t.
                   d division_of t /\ t SUBSET s
                   ==> real_le
                       (sum d
                       (\k.
                            vector_norm
                            (vector_sub (f (interval_upperbound k))
                            (f (interval_lowerbound k)))))
                       B [7];
        assume real_lt (real_of_num 0) B [8];
        !t d.
            d division_of t /\ t SUBSET s
            ==> real_le
                (sum d
                (\k.
                     vector_norm
                     (vector_sub
                      (complex_inv (f (interval_upperbound k)))
                     (complex_inv (f (interval_lowerbound k))))))
                (real_div B (real_pow e 2)) [9]
        proof
          let t be real^1->bool;
          let d be (real^1->bool)->bool;
          t SUBSET s
          ==> d division_of t
          ==> real_le
              (sum d
              (\k.
                   vector_norm
                   (vector_sub
                    (complex_inv (f (interval_upperbound k)))
                   (complex_inv (f (interval_lowerbound k))))))
              (real_div B (real_pow e 2)) [10]
          proof
            assume t SUBSET s [11];
            assume d division_of t [12];
            FINITE d
            ==> real_le
                (sum d
                (\k.
                     vector_norm
                     (vector_sub (f (interval_upperbound k))
                     (f (interval_lowerbound k)))))
                B
            ==> real_le
                (sum d
                (\k.
                     vector_norm
                     (vector_sub
                      (complex_inv (f (interval_upperbound k)))
                     (complex_inv (f (interval_lowerbound k))))))
                (real_div B (real_pow e 2)) [13]
            proof
              assume FINITE d [14];
              !b a.
                  closed_interval [a,b] IN d /\
                  ~(closed_interval [a,b] = {})
                  ==> real_le
                      (real_mul
                       (vector_norm
                       (vector_sub (complex_inv (f b))
                       (complex_inv (f a))))
                      (real_pow e 2))
                      (vector_norm (vector_sub (f b) (f a))) [15]
              proof
                let b a be real^1;
                ~(closed_interval [a,b] = {})
                ==> closed_interval [a,b] IN d
                ==> real_le
                    (real_mul
                     (vector_norm
                     (vector_sub (complex_inv (f b))
                     (complex_inv (f a))))
                    (real_pow e 2))
                    (vector_norm (vector_sub (f b) (f a))) [16]
                proof
                  assume ~(closed_interval [a,b] = {}) [17];
                  assume closed_interval [a,b] IN d [18];
                  ~(closed_interval [a,b] = {})
                  ==> closed_interval [a,b] IN d
                  ==> FINITE d
                  ==> t SUBSET s
                  ==> FINITE d /\
                      (!k.
                           k IN d
                           ==> k SUBSET t /\
                               ~(k = {}) /\
                               (?a b. k = closed_interval [a,b])) /\
                      (!k1 k2.
                           k1 IN d /\ k2 IN d /\ ~(k1 = k2)
                           ==> interior k1 INTER interior k2 = {}) /\
                      UNIONS d = t
                  ==> real_lt (real_of_num 0) B
                  ==> (!x. x IN s ==> ~real_lt (vector_norm (f x)) e)
                  ==> ~(f a = Cx (real_of_num 0)) /\
                      ~(f b = Cx (real_of_num 0)) [19]
                  proof
                    assume ~(closed_interval [a,b] = {}) [20];
                    assume closed_interval [a,b] IN d [21];
                    assume FINITE d [22];
                    assume t SUBSET s [23];
                    assume FINITE d /\
                           (!k.
                                k IN d
                                ==> k SUBSET t /\
                                    ~(k = {}) /\
                                    (?a b. k = closed_interval [a,b])) /\
                           (!k1 k2.
                                k1 IN d /\ k2 IN d /\ ~(k1 = k2)
                                ==> interior k1 INTER interior k2 = {}) /\
                           UNIONS d = t [24];
                    assume real_lt (real_of_num 0) B [25];
                    assume !x.
                               x IN s
                               ==> ~real_lt (vector_norm (f x)) e [26];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET; COMPLEX_NORM_0; ENDS_IN_INTERVAL]),5,26,25,24,23,22,21,20;
                  ~(f a = Cx (real_of_num 0)) /\
                  ~(f b = Cx (real_of_num 0)) [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [division_of; GSYM REAL_NOT_LT])),5,4,8,12,11,14,18,17,19;
                  ~(f b = Cx (real_of_num 0))
                  ==> ~(f a = Cx (real_of_num 0))
                  ==> real_le
                      (real_mul
                       (vector_norm
                       (vector_sub (complex_inv (f b))
                       (complex_inv (f a))))
                      (real_pow e 2))
                      (vector_norm (vector_sub (f b) (f a))) [28]
                  proof
                    assume ~(f b = Cx (real_of_num 0)) [29];
                    assume ~(f a = Cx (real_of_num 0)) [30];
                    ~(f b = Cx (real_of_num 0))
                    ==> ~(f a = Cx (real_of_num 0))
                    ==> ~(closed_interval [a,b] = {})
                    ==> closed_interval [a,b] IN d
                    ==> FINITE d
                    ==> t SUBSET s
                    ==> FINITE d /\
                        (!k.
                             k IN d
                             ==> k SUBSET t /\
                                 ~(k = {}) /\
                                 (?a b. k = closed_interval [a,b])) /\
                        (!k1 k2.
                             k1 IN d /\ k2 IN d /\ ~(k1 = k2)
                             ==> interior k1 INTER interior k2 = {}) /\
                        UNIONS d = t
                    ==> a IN s [31]
                    proof
                      assume ~(f b = Cx (real_of_num 0)) [32];
                      assume ~(f a = Cx (real_of_num 0)) [33];
                      assume ~(closed_interval [a,b] = {}) [34];
                      assume closed_interval [a,b] IN d [35];
                      assume FINITE d [36];
                      assume t SUBSET s [37];
                      assume FINITE d /\
                             (!k.
                                  k IN d
                                  ==> k SUBSET t /\
                                      ~(k = {}) /\
                                      (?a b. k = closed_interval [a,b])) /\
                             (!k1 k2.
                                  k1 IN d /\ k2 IN d /\ ~(k1 = k2)
                                  ==> interior k1 INTER interior k2 =
                                      {}) /\
                             UNIONS d = t [38];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET; COMPLEX_NORM_0; ENDS_IN_INTERVAL]),5,8,38,37,36,35,34,33,32;
                    a IN s [39]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [division_of; GSYM REAL_NOT_LT])),5,8,12,11,14,18,17,30,29,31;
                    real_le e (vector_norm (f a)) [40]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,8,12,11,14,18,17,30,29,39;
                    ~(f b = Cx (real_of_num 0))
                    ==> ~(f a = Cx (real_of_num 0))
                    ==> ~(closed_interval [a,b] = {})
                    ==> closed_interval [a,b] IN d
                    ==> FINITE d
                    ==> t SUBSET s
                    ==> FINITE d /\
                        (!k.
                             k IN d
                             ==> k SUBSET t /\
                                 ~(k = {}) /\
                                 (?a b. k = closed_interval [a,b])) /\
                        (!k1 k2.
                             k1 IN d /\ k2 IN d /\ ~(k1 = k2)
                             ==> interior k1 INTER interior k2 = {}) /\
                        UNIONS d = t
                    ==> b IN s [41]
                    proof
                      assume ~(f b = Cx (real_of_num 0)) [42];
                      assume ~(f a = Cx (real_of_num 0)) [43];
                      assume ~(closed_interval [a,b] = {}) [44];
                      assume closed_interval [a,b] IN d [45];
                      assume FINITE d [46];
                      assume t SUBSET s [47];
                      assume FINITE d /\
                             (!k.
                                  k IN d
                                  ==> k SUBSET t /\
                                      ~(k = {}) /\
                                      (?a b. k = closed_interval [a,b])) /\
                             (!k1 k2.
                                  k1 IN d /\ k2 IN d /\ ~(k1 = k2)
                                  ==> interior k1 INTER interior k2 =
                                      {}) /\
                             UNIONS d = t [48];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET; COMPLEX_NORM_0; ENDS_IN_INTERVAL]),5,8,48,47,46,45,44,43,42;
                    b IN s [49]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [division_of; GSYM REAL_NOT_LT])),5,8,12,11,14,18,17,30,29,41;
                    real_le e (vector_norm (f b)) [50]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,8,12,11,14,18,17,30,29,49;
                    real_le e (vector_norm (f a)) /\
                    real_le e (vector_norm (f b)) [51]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,12,11,14,18,17,30,29,40,50;
                    real_le (real_of_num 0) e /\
                    real_le e (vector_norm (f a)) /\
                    real_le (real_of_num 0) e /\
                    real_le e (vector_norm (f b)) [52]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_IMP_LE]),5,4,8,12,11,14,18,17,30,29,51;
                    real_le (real_mul e e)
                    (real_mul (vector_norm (f a)) (vector_norm (f b))) [53]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),5,4,8,12,11,14,18,17,30,29,52;
                    real_lt (real_of_num 0) (real_pow e 2) /\
                    real_le (real_pow e 2)
                    (vector_norm (complex_mul (f a) (f b))) [54]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [COMPLEX_NORM_MUL; REAL_POW_2; REAL_LT_MUL]),5,4,8,12,11,14,18,17,30,29,53;
                    real_le
                    (real_inv (vector_norm (complex_mul (f a) (f b))))
                    (real_inv (real_pow e 2)) [55]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),5,4,8,12,11,14,18,17,30,29,54;
                    real_le (real_of_num 0)
                    (vector_norm (vector_sub (f b) (f a))) /\
                    real_le
                    (real_inv (vector_norm (complex_mul (f a) (f b))))
                    (real_inv (real_pow e 2)) [56]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_POS_LE]),5,4,8,12,11,14,18,17,30,29,55;
                    real_le
                    (real_mul (vector_norm (vector_sub (f b) (f a)))
                    (real_inv (vector_norm (complex_mul (f a) (f b)))))
                    (real_mul (vector_norm (vector_sub (f b) (f a)))
                    (real_inv (real_pow e 2))) [57]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),5,4,8,12,11,14,18,17,30,29,56;
                    real_le
                    (real_div
                     (vector_norm
                     (vector_neg (vector_sub (f b) (f a))))
                    (vector_norm (complex_mul (f a) (f b))))
                    (real_div (vector_norm (vector_sub (f b) (f a)))
                    (real_pow e 2)) [58]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_NEG; real_div]),5,4,8,12,11,14,18,17,30,29,57;
                    real_le
                    (real_mul
                     (vector_norm
                     (complex_div (vector_neg (vector_sub (f b) (f a)))
                     (complex_mul (f a) (f b))))
                    (real_pow e 2))
                    (vector_norm (vector_sub (f b) (f a))) [59]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM REAL_LE_RDIV_EQ; REAL_POW_LT; COMPLEX_NORM_DIV]),5,4,8,12,11,14,18,17,30,29,58;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [COMPLEX_FIELD
     (parse_term
        "~(w = Cx(&0)) /\\ ~(z = Cx(&0))\n      ==> inv w - inv z = --(w - z) / (z * w)")]),5,4,8,12,11,14,18,17,30,29,59;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "~(f(a:real^1) = Cx(&0)) /\\ ~(f(b:real^1) = Cx(&0))")
  STRIP_ASSUME_TAC),5,4,8,12,11,14,18,17,27,28;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,8,12,11,14,16;
              !a b.
                  closed_interval [a,b] IN d /\
                  ~(closed_interval [a,b] = {})
                  ==> real_le
                      (real_mul
                       (vector_norm
                       (vector_sub (complex_inv (f b))
                       (complex_inv (f a))))
                      (real_pow e 2))
                      (vector_norm (vector_sub (f b) (f a))) [60]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:real^1"; parse_term "b:real^1"]),5,4,8,12,11,14,15;
              !a b.
                  closed_interval [a,b] IN d /\
                  ~(closed_interval [a,b] = {})
                  ==> real_le
                      (real_mul
                       (vector_norm
                       (vector_sub
                        (complex_inv
                        (f
                        (interval_upperbound (closed_interval [a,b]))))
                       (complex_inv
                       (f
                       (interval_lowerbound (closed_interval [a,b]))))))
                      (real_pow e 2))
                      (vector_norm
                      (vector_sub
                       (f
                       (interval_upperbound (closed_interval [a,b])))
                      (f (interval_lowerbound (closed_interval [a,b]))))) [61]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INTERVAL_LOWERBOUND_NONEMPTY; INTERVAL_UPPERBOUND_NONEMPTY]),5,4,8,12,11,14,60;
              !x.
                  x IN d
                  ==> real_le
                      (real_mul
                       (vector_norm
                       (vector_sub
                        (complex_inv (f (interval_upperbound x)))
                       (complex_inv (f (interval_lowerbound x)))))
                      (real_pow e 2))
                      (vector_norm
                      (vector_sub (f (interval_upperbound x))
                      (f (interval_lowerbound x)))) [62]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP FORALL_IN_DIVISION_NONEMPTY th])),5,4,8,12,11,14,61;
              FINITE d /\
              (!x.
                   x IN d
                   ==> real_le
                       ((\x.
                             real_mul
                             (vector_norm
                             (vector_sub
                              (complex_inv (f (interval_upperbound x)))
                             (complex_inv (f (interval_lowerbound x)))))
                             (real_pow e 2))
                       x)
                       ((\k.
                             vector_norm
                             (vector_sub (f (interval_upperbound k))
                             (f (interval_lowerbound k))))
                       x)) [63]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),5,4,8,12,11,14,62;
              real_le
              (sum d
              (\x.
                   real_mul
                   (vector_norm
                   (vector_sub
                    (complex_inv (f (interval_upperbound x)))
                   (complex_inv (f (interval_lowerbound x)))))
                   (real_pow e 2)))
              (sum d
              (\k.
                   vector_norm
                   (vector_sub (f (interval_upperbound k))
                   (f (interval_lowerbound k))))) [64]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_LE),5,4,8,12,11,14,63;
              real_le
              (sum d
              (\k.
                   vector_norm
                   (vector_sub (f (interval_upperbound k))
                   (f (interval_lowerbound k)))))
              B
              ==> real_le
                  (sum d
                  (\x.
                       real_mul
                       (vector_norm
                       (vector_sub
                        (complex_inv (f (interval_upperbound x)))
                       (complex_inv (f (interval_lowerbound x)))))
                       (real_pow e 2)))
                  B [65]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] REAL_LE_TRANS)),5,4,8,12,11,14,64;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_RDIV_EQ; REAL_POW_LT; GSYM SUM_RMUL]),5,4,8,12,11,14,65;
            real_le
            (sum d
            (\k.
                 vector_norm
                 (vector_sub (f (interval_upperbound k))
                 (f (interval_lowerbound k)))))
            B
            ==> real_le
                (sum d
                (\k.
                     vector_norm
                     (vector_sub
                      (complex_inv (f (interval_upperbound k)))
                     (complex_inv (f (interval_lowerbound k))))))
                (real_div B (real_pow e 2)) [66]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP DIVISION_OF_FINITE))),5,4,8,12,11,13;
            (d division_of t /\ t SUBSET s
             ==> real_le
                 (sum d
                 (\k.
                      vector_norm
                      (vector_sub (f (interval_upperbound k))
                      (f (interval_lowerbound k)))))
                 B)
            ==> real_le
                (sum d
                (\k.
                     vector_norm
                     (vector_sub
                      (complex_inv (f (interval_upperbound k)))
                     (complex_inv (f (interval_lowerbound k))))))
                (real_div B (real_pow e 2)) [67]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,12,11,66;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "d:(real^1->bool)->bool"; parse_term "t:real^1->bool"]))),5,4,8,7,12,11,67;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),5,4,8,7,10;
        !d t.
            d division_of t /\ t SUBSET s
            ==> real_le
                (sum d
                (\k.
                     vector_norm
                     (vector_sub
                      (complex_inv (f (interval_upperbound k)))
                     (complex_inv (f (interval_lowerbound k))))))
                (real_div B (real_pow e 2)) [68]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "d:(real^1->bool)->bool"; parse_term "t:real^1->bool"]),5,4,8,7,9;
        real_lt (real_of_num 0) (real_div B (real_pow e 2)) /\
        (!d t.
             d division_of t /\ t SUBSET s
             ==> real_le
                 (sum d
                 (\k.
                      vector_norm
                      (vector_sub
                       (complex_inv (f (interval_upperbound k)))
                      (complex_inv (f (interval_lowerbound k))))))
                 (real_div B (real_pow e 2))) [69]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_DIV; REAL_POW_LT]),5,4,8,7,68;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(B / e pow 2):real")),5,4,8,7,69;
      (?B.
           real_lt (real_of_num 0) B /\
           (!d t.
                d division_of t /\ t SUBSET s
                ==> real_le
                    (sum d
                    (\k.
                         vector_norm
                         (vector_sub (f (interval_upperbound k))
                         (f (interval_lowerbound k)))))
                    B))
      ==> (?B.
               real_lt (real_of_num 0) B /\
               (!d t.
                    d division_of t /\ t SUBSET s
                    ==> real_le
                        (sum d
                        (\k.
                             vector_norm
                             (vector_sub
                              (complex_inv (f (interval_upperbound k)))
                             (complex_inv (f (interval_lowerbound k))))))
                        B)) [70]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "B:real") STRIP_ASSUME_TAC)),5,4,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [has_bounded_variation_on; HAS_BOUNDED_SETVARIATION_ON]),5,4,70;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Relations among convergence and absolute convergence for power series.    *)
(* ------------------------------------------------------------------------- *)

let ABEL_LEMMA = Miz3_inline.prove
 (`!a M r r0.
        &0 <= r /\ r < r0 /\
        (!n. n IN k ==> norm(a n) * r0 pow n <= M)
        ==> summable k (\n. Cx(norm(a(n)) * r pow n))`,
  ("@binding:Multivariate/canal.ml:3147:4:ABEL_LEMMA:0", {miz|parameter k be num->bool;
!(a:num->real^?1681677) M r r0. (&0 <= r /\ r < r0 /\ (forall n. n IN k ==> norm (a n) * r0 pow n <= M)
==> summable k (\n. Cx (norm (a n) * r pow n)))
proof
  let a be num->real^?1681677;
  let M r r0 be real;
  assume &0 <= r /\ r < r0 /\ (forall n. n IN k ==> norm (a n) * r0 pow n <= M) [hyp];
  &0 <= r [part] by MESON_TAC, hyp;
  r < r0 [part2] by MESON_TAC, hyp;
  forall n. n IN k ==> norm (a n) * r0 pow n <= M [part3] by MESON_TAC, hyp;
  &0 < r0 [fact] by ASM_REAL_ARITH_TAC, part, part2;
  cases;
  suppose k = {} [case_hyp];
  qed by ASM_REWRITE_TAC [SUMMABLE_TRIVIAL], case_hyp;
  suppose ~(k = {}) [case_hyp2];
    &0 <= M [fact2]
    proof
      (exists x. x IN k) ==> &0 <= M [sufficient14]
      proof
        assume exists x. x IN k [given];
        consider i such that i IN k [given_fact] by MESON_TAC, given;
        i IN k ==> norm (a i) * r0 pow i <= M [fact3] by SPEC `i:num`, part3;
        &0 <= norm (a i) /\ &0 <= r0 pow i [sufficient18] by ASM_SIMP_TAC [NORM_POS_LE; REAL_POW_LE; REAL_LT_IMP_LE], fact;
        &0 <= norm (a i) * r0 pow i [sufficient17] by MATCH_MP_TAC REAL_LE_MUL, sufficient18;
        norm (a i) * r0 pow i <= M ==> &0 <= M [sufficient16] by MATCH_MP_TAC (REAL_ARITH `&0 <= x ==> x <= y ==> &0 <= y`), sufficient17;
        (i IN k ==> norm (a i) * r0 pow i <= M) ==> &0 <= M [sufficient15] by ASM_REWRITE_TAC [], part, part2, fact, given_fact, sufficient16;
      qed by MATCH_MP_TAC, sufficient15, fact3;
    qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY])), part, part2, part3, fact, case_hyp2, sufficient14;
    exists g.
        summable k g /\
        (forall n. n IN k ==> real (g n) /\ &0 <= Re (g n)) /\
        (exists N.
             forall n.
                 n >= N /\ n IN k
                 ==> norm ((\n. Cx (norm (a n) * r pow n)) n) <= norm (g n)) [sufficient]
    proof
      take \n. Cx (M * (r / r0) pow n);
      summable k (\n. Cx (M * (r / r0) pow n)) [branch]
      proof
        abs (r / r0) < &1 [sufficient5] by ASM_SIMP_TAC [REAL_ABS_DIV; real_abs; REAL_LT_IMP_LE; REAL_LT_LDIV_EQ; REAL_MUL_LID], part, part2, part3, fact, case_hyp2, fact2;
        norm (Cx (r / r0)) < &1 [sufficient4] by REWRITE_TAC [COMPLEX_NORM_CX], sufficient5;
        summable k (\n. Cx (r / r0) pow n) [sufficient3] by MATCH_MP_TAC SUMMABLE_GP, sufficient4;
        summable k (\n. Cx M * Cx (r / r0) pow n) [sufficient2] by MATCH_MP_TAC SUMMABLE_COMPLEX_LMUL, sufficient3;
      qed by REWRITE_TAC [CX_MUL; CX_POW], sufficient2;
      forall n.
          n IN k
          ==> real ((\n. Cx (M * (r / r0) pow n)) n) /\
              &0 <= Re ((\n. Cx (M * (r / r0) pow n)) n) [branch2]
      proof
        forall n. n IN k ==> &0 <= M * (r / r0) pow n [sufficient6]
        proof
          let n be num;
          assume n IN k [hyp2];
          &0 <= M /\ &0 <= (r / r0) pow n [sufficient7] by (ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [REAL_LE_DIV; REAL_POW_LE; REAL_LT_IMP_LE]), part, part2, part3, fact, case_hyp2, fact2, hyp2;
        qed by MATCH_MP_TAC REAL_LE_MUL, sufficient7;
      qed by REWRITE_TAC [REAL_CX; RE_CX], sufficient6;
      exists N.
          forall n.
              n >= N /\ n IN k
              ==> norm ((\n. Cx (norm (a n) * r pow n)) n) <=
                  norm ((\n. Cx (M * (r / r0) pow n)) n) [branch3]
      proof
        take 0;
        forall n.
            n >= 0 /\ n IN k
            ==> abs (norm (a n) * r pow n) <= abs (M * (r / r0) pow n) [sufficient8]
        proof
          let n be num;
          assume n >= 0 /\ n IN k [hyp3];
          n >= 0 [part4] by MESON_TAC, hyp3;
          n IN k [part5] by MESON_TAC, hyp3;
          (norm (a n) * r0 pow n) * r pow n <= M * r pow n [sufficient13] by ASM_SIMP_TAC [REAL_LE_RMUL; REAL_POW_LE; REAL_LT_IMP_LE], part, part2, part3, fact, case_hyp2, fact2, part4, part5;
          (norm (a n) * r pow n) * r0 pow n <= M * r pow n [sufficient12] by ONCE_REWRITE_TAC [REAL_ARITH `(a * b) * c:real = (a * c) * b`], sufficient13;
          norm (a n) * r pow n <= (M * r pow n) * inv (r0 pow n) [sufficient11] by ASM_SIMP_TAC [GSYM real_div; REAL_LE_RDIV_EQ; REAL_POW_LT], part, part2, part3, fact, case_hyp2, fact2, part4, part5, sufficient12;
          norm (a n) * r pow n <= M * r pow n / r0 pow n [sufficient10] by REWRITE_TAC [real_div; REAL_MUL_ASSOC], sufficient11;
          norm (a n) * abs r pow n <= abs M * (abs r / abs r0) pow n [sufficient9] by ASM_SIMP_TAC [real_abs; REAL_LT_IMP_LE; REAL_POW_DIV], part, part2, part3, fact, case_hyp2, fact2, part4, part5, sufficient10;
        qed by REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_POW; REAL_ABS_NORM; REAL_ABS_DIV], sufficient9;
      qed by REWRITE_TAC [COMPLEX_NORM_CX], sufficient8;
    qed by REPEAT CONJ_TAC, part, part2, part3, fact, case_hyp2, fact2, branch, branch2, branch3;
  qed by MATCH_MP_TAC SERIES_COMPARISON_COMPLEX, sufficient;
end;
|miz}));;

let POWER_SERIES_CONV_IMP_ABSCONV = Miz3_inline.prove
 (`!a k w z.
        summable k (\n. a(n) * z pow n) /\ norm(w) < norm(z)
        ==> summable k (\n. Cx(norm(a(n) * w pow n)))`,
  ("@binding:Multivariate/canal.ml:3181:4:POWER_SERIES_CONV_IMP_ABSCONV:0", {miz|forall a k w z.
    summable k (\n. a n * z pow n) /\ norm w < norm z
    ==> summable k (\n. Cx (norm (a n * w pow n)))
proof
  let a be num->real^2;
  let k be num->bool;
  let w z be real^2;
  assume summable k (\n. a n * z pow n) /\ norm w < norm z [hyp];
  summable k (\n. a n * z pow n) [part] by MESON_TAC, hyp;
  norm w < norm z [part2] by MESON_TAC, hyp;
  bounded (IMAGE (\n. a n * z pow n) k) [fact] by MATCH_MP SUMMABLE_IMP_BOUNDED, part;
  now [sufficient6]
    let B be real;
    thus &0 < B /\ (forall x. x IN k ==> norm (a x * z pow x) <= B)
    ==> (exists r0.
             &0 <= norm w /\
             norm w < r0 /\
             (forall n. n IN k ==> norm (a n) * r0 pow n <= B))
    proof
      assume &0 < B /\ (forall x. x IN k ==> norm (a x * z pow x) <= B) [hyp2];
      &0 < B [part3] by MESON_TAC, hyp2;
      forall x. x IN k ==> norm (a x * z pow x) <= B [part4] by MESON_TAC, hyp2;
      take norm z;
    qed by (REWRITE_TAC [NORM_POS_LE] THEN ASM_REWRITE_TAC [GSYM COMPLEX_NORM_POW; GSYM COMPLEX_NORM_MUL]), part, part2, part3, part4;
  end;
  forall b.
      &0 < b /\ (forall x. x IN k ==> norm (a x * z pow x) <= b)
      ==> (exists r0.
               &0 <= norm w /\
               norm w < r0 /\
               (forall n. n IN k ==> norm (a n) * r0 pow n <= b)) [sufficient5] by X_GEN_TAC `B:real`, part, part2, sufficient6;
  (exists b. &0 < b /\ (forall x. x IN k ==> norm (a x * z pow x) <= b))
  ==> (exists M r0.
           &0 <= norm w /\
           norm w < r0 /\
           (forall n. n IN k ==> norm (a n) * r0 pow n <= M)) [sufficient4] by MATCH_MP_TAC MONO_EXISTS, sufficient5;
  bounded (IMAGE (\n. a n * z pow n) k)
  ==> (exists M r0.
           &0 <= norm w /\
           norm w < r0 /\
           (forall n. n IN k ==> norm (a n) * r0 pow n <= M)) [sufficient3] by REWRITE_TAC [BOUNDED_POS; FORALL_IN_IMAGE], sufficient4;
  exists M r0.
      &0 <= norm w /\
      norm w < r0 /\
      (forall n. n IN k ==> norm (a n) * r0 pow n <= M) [sufficient2] by MATCH_MP_TAC, sufficient3, fact;
  summable k (\n. Cx (norm (a n) * norm w pow n)) [sufficient] by MATCH_MP_TAC ABEL_LEMMA, sufficient2;
qed by REWRITE_TAC [COMPLEX_NORM_MUL; COMPLEX_NORM_POW], sufficient;
|miz}));;

let POWER_SERIES_CONV_IMP_ABSCONV_WEAK = Miz3_inline.prove
 (`!a k w z.
        summable k (\n. a(n) * z pow n) /\ norm(w) < norm(z)
        ==> summable k (\n. Cx(norm(a(n))) * w pow n)`,
  ("@binding:Multivariate/canal.ml:3194:4:POWER_SERIES_CONV_IMP_ABSCONV_WEAK:0", {miz|forall a k w z.
    summable k (\n. a n * z pow n) /\ norm w < norm z
    ==> summable k (\n. Cx (norm (a n)) * w pow n)
proof
  let a be num->real^2;
  let k be num->bool;
  let w z be real^2;
  assume summable k (\n. a n * z pow n) /\ norm w < norm z [hyp];
  exists g.
      summable k g /\
      (forall n. n IN k ==> real (g n) /\ &0 <= Re (g n)) /\
      (exists N.
           forall n.
               n >= N /\ n IN k
               ==> norm ((\n. Cx (norm (a n)) * w pow n) n) <= norm (g n)) [sufficient]
  proof
    take \n. Cx (norm (a n * w pow n));
    thus summable k (\n. Cx (norm (a n * w pow n)))
    proof
      exists z. summable k (\n. a n * z pow n) /\ norm w < norm z [sufficient3] by (EXISTS_TAC `z:complex` THEN ASM_REWRITE_TAC []), hyp;
    qed by MATCH_MP_TAC POWER_SERIES_CONV_IMP_ABSCONV, sufficient3;
    thus (forall n.
         n IN k
         ==> real ((\n. Cx (norm (a n * w pow n))) n) /\
             &0 <= Re ((\n. Cx (norm (a n * w pow n))) n)) /\
    (exists N.
         forall n.
             n >= N /\ n IN k
             ==> norm ((\n. Cx (norm (a n)) * w pow n) n) <=
                 norm ((\n. Cx (norm (a n * w pow n))) n))
    proof
      exists N.
          forall n.
              n >= N /\ n IN k
              ==> norm (Cx (norm (a n)) * w pow n) <=
                  norm (Cx (norm (a n * w pow n))) [sufficient2] by REWRITE_TAC
        [COMPLEX_NORM_MUL;
        COMPLEX_NORM_CX;
        REAL_ABS_NORM;
        REAL_ABS_MUL;
        REAL_LE_REFL];
    qed by REWRITE_TAC [REAL_CX; RE_CX; NORM_POS_LE], sufficient2;
  end;
qed by MATCH_MP_TAC SERIES_COMPARISON_COMPLEX, sufficient;
|miz}));;

let POWER_SERIES_RADIUS_OF_CONVERGENCE = Miz3_inline.prove
 (`!a k w z.
           summable k (\n. a n * z pow n) /\ norm w < norm z
           ==> summable k (\n. a n * w pow n)`,
  ("@binding:Multivariate/canal.ml:3207:4:POWER_SERIES_RADIUS_OF_CONVERGENCE:0", {miz|forall a k w z.
    summable k (\n. a n * z pow n) /\ norm w < norm z
    ==> summable k (\n. a n * w pow n)
proof
  let a be num->real^2;
  let k be num->bool;
  let w z be real^2;
  assume summable k (\n. a n * z pow n) /\ norm w < norm z [hyp];
  summable k (\n. Cx (norm ((\n. a n * w pow n) n))) [sufficient] by (REWRITE_TAC [] THEN ASM_MESON_TAC [POWER_SERIES_CONV_IMP_ABSCONV]), hyp;
qed by MATCH_MP_TAC SERIES_ABSCONV_IMP_CONV, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Comparing sums and "integrals" via complex antiderivatives.               *)
(* ------------------------------------------------------------------------- *)

let SUM_INTEGRAL_UBOUND_INCREASING = Miz3_inline.prove
 (`!f g m n.
      m <= n /\
      (!x. x IN segment[Cx(&m),Cx(&n + &1)]
           ==> (g has_complex_derivative f(x)) (at x)) /\
      (!x y. &m <= x /\ x <= y /\ y <= &n + &1 ==> Re(f(Cx x)) <= Re(f(Cx y)))
      ==> sum(m..n) (\k. Re(f(Cx(&k)))) <= Re(g(Cx(&n + &1)) - g(Cx(&m)))`,
  ("@binding:Multivariate/canal.ml:3218:4:SUM_INTEGRAL_UBOUND_INCREASING:0", {miz|!f g m n.
    m <= n /\
    (!x.
         x IN
         closed_segment
         [Cx (real_of_num m),
          Cx (real_add (real_of_num n) (real_of_num 1))]
         ==> (g has_complex_derivative f x) (at x)) /\
    (!x y.
         real_le (real_of_num m) x /\
         real_le x y /\
         real_le y (real_add (real_of_num n) (real_of_num 1))
         ==> real_le (Re (f (Cx x))) (Re (f (Cx y))))
    ==> real_le (sum (m..n) (\k. Re (f (Cx (real_of_num k)))))
        (Re
        (vector_sub (g (Cx (real_add (real_of_num n) (real_of_num 1))))
        (g (Cx (real_of_num m))))) [1]
proof
  !f g n m.
      (!x y.
           real_le (real_of_num m) x /\
           real_le x y /\
           real_le y (real_add (real_of_num n) (real_of_num 1))
           ==> real_le (Re (f (Cx x))) (Re (f (Cx y))))
      ==> (!x.
               x IN
               closed_segment
               [Cx (real_of_num m),
                Cx (real_add (real_of_num n) (real_of_num 1))]
               ==> (g has_complex_derivative f x) (at x))
      ==> m <= n
      ==> real_le (sum (m..n) (\k. Re (f (Cx (real_of_num k)))))
          (Re
          (vector_sub
           (g (Cx (real_add (real_of_num n) (real_of_num 1))))
          (g (Cx (real_of_num m))))) [2]
  proof
    let f g be real^2->real^2;
    let n m be num;
    assume !x y.
               real_le (real_of_num m) x /\
               real_le x y /\
               real_le y (real_add (real_of_num n) (real_of_num 1))
               ==> real_le (Re (f (Cx x))) (Re (f (Cx y))) [3];
    assume !x.
               x IN
               closed_segment
               [Cx (real_of_num m),
                Cx (real_add (real_of_num n) (real_of_num 1))]
               ==> (g has_complex_derivative f x) (at x) [4];
    assume m <= n [5];
    !r.
    m <= r /\ r <= n
    ==> real_le (Re (f (Cx (real_of_num r))))
    (real_sub (Re (g (Cx (real_of_num (r + 1)))))
    (Re (g (Cx (real_of_num r))))) [6]
    proof
      let r be num;
      r <= n
      ==> m <= r
      ==> real_le (Re (f (Cx (real_of_num r))))
          (real_sub (Re (g (Cx (real_of_num (r + 1)))))
          (Re (g (Cx (real_of_num r))))) [7]
      proof
        assume r <= n [8];
        assume m <= r [9];
        !u.
            u IN
            closed_segment
            [Cx (real_of_num r),
             Cx (real_add (real_of_num r) (real_of_num 1))]
            ==> (g has_complex_derivative f u) (at u) [10]
        proof
          let u be real^2;
          u IN
          closed_segment
          [Cx (real_of_num r),
           Cx (real_add (real_of_num r) (real_of_num 1))]
          ==> (g has_complex_derivative f u) (at u) [11]
          proof
            assume (u IN
                   closed_segment
                   [Cx (real_of_num r),
                    Cx (real_add (real_of_num r) (real_of_num 1))]) [12];
            (!x.
                x = Cx (real_of_num r)
                ==> x IN
                    closed_segment
                    [Cx (real_of_num m),
                     Cx (real_add (real_of_num n) (real_of_num 1))]) [13]
            proof
              let x be real^2;
              assume x = Cx (real_of_num r) [14];
              m <= r /\ r <= n + 1 \/ n + 1 <= r /\ r <= m [15]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,3,9,8,14;
              real_le (real_of_num m) (real_of_num r) /\
              real_le (real_of_num r)
              (real_add (real_of_num n) (real_of_num 1)) \/
              real_le (real_add (real_of_num n) (real_of_num 1))
              (real_of_num r) /\
              real_le (real_of_num r) (real_of_num m) [16]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_LE]),5,3,9,8,14,15;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_SEGMENT_CX]),5,3,9,8,14,16;
            (!x.
                x = Cx (real_add (real_of_num r) (real_of_num 1))
                ==> x IN
                    closed_segment
                    [Cx (real_of_num m),
                     Cx (real_add (real_of_num n) (real_of_num 1))]) [17]
            proof
              let x be real^2;
              assume x = Cx (real_add (real_of_num r) (real_of_num 1)) [18];
              m <= r + 1 /\ r + 1 <= n + 1 \/
              n + 1 <= r + 1 /\ r + 1 <= m [19]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,3,9,8,18;
              real_le (real_of_num m)
              (real_add (real_of_num r) (real_of_num 1)) /\
              real_le (real_add (real_of_num r) (real_of_num 1))
              (real_add (real_of_num n) (real_of_num 1)) \/
              real_le (real_add (real_of_num n) (real_of_num 1))
              (real_add (real_of_num r) (real_of_num 1)) /\
              real_le (real_add (real_of_num r) (real_of_num 1))
              (real_of_num m) [20]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_LE]),5,3,9,8,18,19;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_SEGMENT_CX]),5,3,9,8,18,20;
            (!x.
                x = Cx (real_of_num r) \/
                x = Cx (real_add (real_of_num r) (real_of_num 1))
                ==> x IN
                    closed_segment
                    [Cx (real_of_num m),
                     Cx (real_add (real_of_num n) (real_of_num 1))]) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (REPEAT STRIP_TAC),5,3,9,8,13,17;
            {Cx (real_of_num r),
             Cx (real_add (real_of_num r) (real_of_num 1))} SUBSET
            convex hull
            {Cx (real_of_num m),
             Cx (real_add (real_of_num n) (real_of_num 1))} [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_INSERT; NOT_IN_EMPTY; GSYM SEGMENT_CONVEX_HULL]),5,3,9,8,21;
            {Cx (real_of_num r),
             Cx (real_add (real_of_num r) (real_of_num 1))} SUBSET
            convex hull
            {Cx (real_of_num m),
             Cx (real_add (real_of_num n) (real_of_num 1))} /\
            convex
            (convex hull
             {Cx (real_of_num m),
              Cx (real_add (real_of_num n) (real_of_num 1))}) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_CONVEX_HULL]),5,3,9,8,22;
            convex hull
            {Cx (real_of_num r),
             Cx (real_add (real_of_num r) (real_of_num 1))} SUBSET
            convex hull
            {Cx (real_of_num m),
             Cx (real_add (real_of_num n) (real_of_num 1))} [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MINIMAL),5,3,9,8,23;
            !u.
                u IN
                convex hull
                {Cx (real_of_num r),
                 Cx (real_add (real_of_num r) (real_of_num 1))}
                ==> u IN
                    convex hull
                    {Cx (real_of_num m),
                     Cx (real_add (real_of_num n) (real_of_num 1))} [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SUBSET]),5,3,9,8,24;
            u IN
            convex hull
            {Cx (real_of_num r),
             Cx (real_add (real_of_num r) (real_of_num 1))}
            ==> u IN
                convex hull
                {Cx (real_of_num m),
                 Cx (real_add (real_of_num n) (real_of_num 1))} [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "u:complex"), (parse_term "u:complex"))),5,3,9,8,25;
            (u IN
            closed_segment
            [Cx (real_of_num r),
             Cx (real_add (real_of_num r) (real_of_num 1))]
            ==> u IN
                closed_segment
                [Cx (real_of_num m),
                 Cx (real_add (real_of_num n) (real_of_num 1))]) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SEGMENT_CONVEX_HULL]),5,3,9,8,26;
            (u IN
            closed_segment
            [Cx (real_of_num m),
             Cx (real_add (real_of_num n) (real_of_num 1))]) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "u IN segment[Cx(&r),Cx(&r + &1)]")),5,3,9,8,12,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,3,9,8,12,28;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,9,8,11;
        !u.
            u IN
            closed_segment
            [Cx (real_of_num r),
             Cx (real_add (real_of_num r) (real_of_num 1))]
            ==> real_le (Re (f (Cx (real_of_num r))))
                (Re
                (complex_mul (f u)
                (vector_sub
                 (Cx (real_add (real_of_num r) (real_of_num 1)))
                (Cx (real_of_num r))))) [29]
        proof
          let u be real^2;
          assume (u IN
                 closed_segment
                 [Cx (real_of_num r),
                  Cx (real_add (real_of_num r) (real_of_num 1))]) [30];
          ?y. u = Cx y [31]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_SEGMENT; REAL_CX; REAL]),5,4,3,9,8,30;
          !y.
              Cx y IN
              closed_segment
              [Cx (real_of_num r),
               Cx (real_add (real_of_num r) (real_of_num 1))]
              ==> real_le (Re (f (Cx (real_of_num r)))) (Re (f (Cx y))) [32]
          proof
            let y be real;
            assume (Cx y IN
                   closed_segment
                   [Cx (real_of_num r),
                    Cx (real_add (real_of_num r) (real_of_num 1))]) [33];
            real_le (real_of_num m) (real_of_num n)
            ==> real_le (real_of_num m) (real_of_num r)
            ==> real_le (real_of_num r) (real_of_num n)
            ==> real_le (real_of_num r) y /\
                real_le y (real_add (real_of_num r) (real_of_num 1)) \/
                real_le (real_add (real_of_num r) (real_of_num 1)) y /\
                real_le y (real_of_num r)
            ==> real_le (real_of_num m) (real_of_num r) /\
                real_le (real_of_num r) y /\
                real_le y (real_add (real_of_num n) (real_of_num 1)) [34]
              by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),4;
            real_le (real_of_num r) y /\
            real_le y (real_add (real_of_num r) (real_of_num 1)) \/
            real_le (real_add (real_of_num r) (real_of_num 1)) y /\
            real_le y (real_of_num r)
            ==> real_le (real_of_num m) (real_of_num r) /\
                real_le (real_of_num r) y /\
                real_le y (real_add (real_of_num n) (real_of_num 1)) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM REAL_OF_NUM_LE])))),5,4,9,8,34;
            real_le (real_of_num m) (real_of_num r) /\
            real_le (real_of_num r) y /\
            real_le y (real_add (real_of_num n) (real_of_num 1)) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN_SEGMENT_CX]))),5,4,9,8,33,35;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,3,9,8,33,36;
          real_le (Re (f (Cx (real_of_num r)))) (Re (f u)) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?y. u = Cx y") (CHOOSE_THEN SUBST_ALL_TAC)),5,4,3,9,8,30,31,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CX_ADD; COMPLEX_RING (parse_term "y * ((x + Cx(&1)) - x) = y")]),5,4,3,9,8,30,37;
        (?u.
             u IN
             closed_segment
             [Cx (real_of_num r),
              Cx (real_add (real_of_num r) (real_of_num 1))] /\
             real_sub
             (Re (g (Cx (real_add (real_of_num r) (real_of_num 1)))))
             (Re (g (Cx (real_of_num r)))) =
             Re
             (complex_mul (f u)
             (vector_sub
              (Cx (real_add (real_of_num r) (real_of_num 1)))
             (Cx (real_of_num r)))))
        ==> real_le (Re (f (Cx (real_of_num r))))
            (real_sub
             (Re (g (Cx (real_add (real_of_num r) (real_of_num 1)))))
            (Re (g (Cx (real_of_num r))))) [38] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "u:complex")
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))),5,4,3,9,8,29;
        (?u.
             u IN
             closed_segment
             [Cx (real_of_num r),
              Cx (real_add (real_of_num r) (real_of_num 1))] /\
             real_sub
             (Re (g (Cx (real_add (real_of_num r) (real_of_num 1)))))
             (Re (g (Cx (real_of_num r)))) =
             Re
             (complex_mul (f u)
             (vector_sub
              (Cx (real_add (real_of_num r) (real_of_num 1)))
             (Cx (real_of_num r)))))
        ==> real_le (Re (f (Cx (real_of_num r))))
            (real_sub (Re (g (Cx (real_of_num (r + 1)))))
            (Re (g (Cx (real_of_num r))))) [39]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD]),5,4,3,9,8,38;
        ((!u.
              u IN
              closed_segment
              [Cx (real_of_num r),
               Cx (real_add (real_of_num r) (real_of_num 1))]
              ==> (g has_complex_derivative f u) (at u))
         ==> (?u.
                  u IN
                  closed_segment
                  [Cx (real_of_num r),
                   Cx (real_add (real_of_num r) (real_of_num 1))] /\
                  real_sub
                  (Re
                  (g (Cx (real_add (real_of_num r) (real_of_num 1)))))
                  (Re (g (Cx (real_of_num r)))) =
                  Re
                  (complex_mul (f u)
                  (vector_sub
                   (Cx (real_add (real_of_num r) (real_of_num 1)))
                  (Cx (real_of_num r))))))
        ==> real_le (Re (f (Cx (real_of_num r))))
            (real_sub (Re (g (Cx (real_of_num (r + 1)))))
            (Re (g (Cx (real_of_num r))))) [40]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,3,9,8,10,39;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "g:complex->complex";
     parse_term "f:complex->complex";
     parse_term "Cx(&r)";
     parse_term "Cx(&r + &1)"] COMPLEX_MVT_LINE)),5,4,3,9,8,40;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,4,3,7;
    !i.
    m <= i /\ i <= n
    ==> real_le (Re (f (Cx (real_of_num i))))
    (real_sub (Re (g (Cx (real_of_num (i + 1)))))
    (Re (g (Cx (real_of_num i))))) [41]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "r:num")),5,4,3,6;
    !i.
    m <= i /\ i <= n
    ==> real_le ((\k. Re (f (Cx (real_of_num k)))) i)
    ((\x.
        real_neg
        (real_sub (Re (g (Cx (real_of_num x))))
        (Re (g (Cx (real_of_num (x + 1)))))))
    i) [42]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_NEG_SUB])),5,4,3,41;
    real_le (sum (m..n) (\k. Re (f (Cx (real_of_num k)))))
    (sum (m..n)
    (\x.
    real_neg
    (real_sub (Re (g (Cx (real_of_num x))))
    (Re (g (Cx (real_of_num (x + 1)))))))) [43]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUM_LE_NUMSEG),5,4,3,42;
    real_le (sum (m..n) (\k. Re (f (Cx (real_of_num k)))))
    (real_neg
    (sum (m..n)
    (\k.
    real_sub (Re (g (Cx (real_of_num k))))
    (Re (g (Cx (real_of_num (k + 1)))))))) [44]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM SUM_NEG]),5,4,3,43;
    real_le
    (real_sub (Re (g (Cx (real_of_num (n + 1))))) (Re (g (Cx (real_of_num m)))))
    (real_sub (Re (g (Cx (real_of_num (n + 1))))) (Re (g (Cx (real_of_num m))))) [45]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [REAL_LE_REFL]),5,4,3;
    real_le
    (real_neg
    (sum (m..n)
    (\k.
    real_sub (Re (g (Cx (real_of_num k))))
    (Re (g (Cx (real_of_num (k + 1))))))))
    (Re
    (vector_sub (g (Cx (real_add (real_of_num n) (real_of_num 1))))
    (g (Cx (real_of_num m))))) [46]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [SUM_DIFFS; RE_SUB; REAL_NEG_SUB; REAL_OF_NUM_ADD]),5,4,3,45;
    real_le (sum (m..n) (\k. Re (f (Cx (real_of_num k)))))
    (real_neg
    (sum (m..n)
    (\k.
    real_sub (Re (g (Cx (real_of_num k))))
    (Re (g (Cx (real_of_num (k + 1)))))))) /\
    real_le
    (real_neg
    (sum (m..n)
    (\k.
    real_sub (Re (g (Cx (real_of_num k))))
    (Re (g (Cx (real_of_num (k + 1))))))))
    (Re
    (vector_sub (g (Cx (real_add (real_of_num n) (real_of_num 1))))
    (g (Cx (real_of_num m))))) [47]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,3,44,46;
    ?y.
    real_le (sum (m..n) (\k. Re (f (Cx (real_of_num k))))) y /\
    real_le y
    (Re
    (vector_sub (g (Cx (real_add (real_of_num n) (real_of_num 1))))
    (g (Cx (real_of_num m))))) [48]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term "--sum(m..n) (\\k. Re(g(Cx(&k))) - Re(g(Cx(&(k + 1)))))")),5,4,3,47;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),5,4,3,48;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let SUM_INTEGRAL_UBOUND_DECREASING = Miz3_inline.prove
 (`!f g m n.
      m <= n /\
      (!x. x IN segment[Cx(&m - &1),Cx(&n)]
           ==> (g has_complex_derivative f(x)) (at x)) /\
      (!x y. &m - &1 <= x /\ x <= y /\ y <= &n ==> Re(f(Cx y)) <= Re(f(Cx x)))
      ==> sum(m..n) (\k. Re(f(Cx(&k)))) <= Re(g(Cx(&n)) - g(Cx(&m - &1)))`,
  ("@binding:Multivariate/canal.ml:3256:4:SUM_INTEGRAL_UBOUND_DECREASING:0", {miz|!f g m n.
    m <= n /\
    (!x.
         x IN
         closed_segment
         [Cx (real_sub (real_of_num m) (real_of_num 1)),
          Cx (real_of_num n)]
         ==> (g has_complex_derivative f x) (at x)) /\
    (!x y.
         real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
         real_le x y /\
         real_le y (real_of_num n)
         ==> real_le (Re (f (Cx y))) (Re (f (Cx x))))
    ==> real_le (sum (m..n) (\k. Re (f (Cx (real_of_num k)))))
        (Re
        (vector_sub (g (Cx (real_of_num n)))
        (g (Cx (real_sub (real_of_num m) (real_of_num 1)))))) [1]
proof
  !f g n m.
      (!x y.
           real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
           real_le x y /\
           real_le y (real_of_num n)
           ==> real_le (Re (f (Cx y))) (Re (f (Cx x))))
      ==> (!x.
               x IN
               closed_segment
               [Cx (real_sub (real_of_num m) (real_of_num 1)),
                Cx (real_of_num n)]
               ==> (g has_complex_derivative f x) (at x))
      ==> m <= n
      ==> real_le (sum (m..n) (\k. Re (f (Cx (real_of_num k)))))
          (Re
          (vector_sub (g (Cx (real_of_num n)))
          (g (Cx (real_sub (real_of_num m) (real_of_num 1)))))) [2]
  proof
    let f g be real^2->real^2;
    let n m be num;
    assume !x y.
               real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
               real_le x y /\
               real_le y (real_of_num n)
               ==> real_le (Re (f (Cx y))) (Re (f (Cx x))) [3];
    assume !x.
               x IN
               closed_segment
               [Cx (real_sub (real_of_num m) (real_of_num 1)),
                Cx (real_of_num n)]
               ==> (g has_complex_derivative f x) (at x) [4];
    assume m <= n [5];
    !r.
    m <= r /\ r <= n
    ==> real_le (Re (f (Cx (real_of_num r))))
    (real_sub
    (Re (g (Cx (real_sub (real_of_num (r + 1)) (real_of_num 1)))))
    (Re (g (Cx (real_sub (real_of_num r) (real_of_num 1)))))) [6]
    proof
      let r be num;
      r <= n
      ==> m <= r
      ==> real_le (Re (f (Cx (real_of_num r))))
          (real_sub
           (Re
           (g (Cx (real_sub (real_of_num (r + 1)) (real_of_num 1)))))
          (Re (g (Cx (real_sub (real_of_num r) (real_of_num 1)))))) [7]
      proof
        assume r <= n [8];
        assume m <= r [9];
        !u.
            u IN
            closed_segment
            [Cx (real_sub (real_of_num r) (real_of_num 1)),
             Cx (real_of_num r)]
            ==> (g has_complex_derivative f u) (at u) [10]
        proof
          let u be real^2;
          u IN
          closed_segment
          [Cx (real_sub (real_of_num r) (real_of_num 1)),
           Cx (real_of_num r)]
          ==> (g has_complex_derivative f u) (at u) [11]
          proof
            assume (u IN
                   closed_segment
                   [Cx (real_sub (real_of_num r) (real_of_num 1)),
                    Cx (real_of_num r)]) [12];
            (!x.
                x = Cx (real_sub (real_of_num r) (real_of_num 1))
                ==> x IN
                    closed_segment
                    [Cx (real_sub (real_of_num m) (real_of_num 1)),
                     Cx (real_of_num n)]) [13]
            proof
              let x be real^2;
              assume x = Cx (real_sub (real_of_num r) (real_of_num 1)) [14];
              real_le (real_of_num m) (real_of_num n)
              ==> (!x y.
                       real_le
                       (real_sub (real_of_num m) (real_of_num 1))
                       x /\
                       real_le x y /\
                       real_le y (real_of_num n)
                       ==> real_le (Re (f (Cx y))) (Re (f (Cx x))))
              ==> real_le (real_of_num m) (real_of_num r)
              ==> real_le (real_of_num r) (real_of_num n)
              ==> x = Cx (real_sub (real_of_num r) (real_of_num 1))
              ==> real_le (real_sub (real_of_num m) (real_of_num 1))
                  (real_sub (real_of_num r) (real_of_num 1)) /\
                  real_le (real_sub (real_of_num r) (real_of_num 1))
                  (real_of_num n) \/
                  real_le (real_of_num n)
                  (real_sub (real_of_num r) (real_of_num 1)) /\
                  real_le (real_sub (real_of_num r) (real_of_num 1))
                  (real_sub (real_of_num m) (real_of_num 1)) [15]
                from REAL_ARITH_TAC;
              m <= n
              ==> (!x y.
                       real_le
                       (real_sub (real_of_num m) (real_of_num 1))
                       x /\
                       real_le x y /\
                       real_le y (real_of_num n)
                       ==> real_le (Re (f (Cx y))) (Re (f (Cx x))))
              ==> m <= r
              ==> r <= n
              ==> x = Cx (real_sub (real_of_num r) (real_of_num 1))
              ==> real_le (real_sub (real_of_num m) (real_of_num 1))
                  (real_sub (real_of_num r) (real_of_num 1)) /\
                  real_le (real_sub (real_of_num r) (real_of_num 1))
                  (real_of_num n) \/
                  real_le (real_of_num n)
                  (real_sub (real_of_num r) (real_of_num 1)) /\
                  real_le (real_sub (real_of_num r) (real_of_num 1))
                  (real_sub (real_of_num m) (real_of_num 1)) [16]
                by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_LE]),15;
              real_le (real_sub (real_of_num m) (real_of_num 1))
              (real_sub (real_of_num r) (real_of_num 1)) /\
              real_le (real_sub (real_of_num r) (real_of_num 1))
              (real_of_num n) \/
              real_le (real_of_num n)
              (real_sub (real_of_num r) (real_of_num 1)) /\
              real_le (real_sub (real_of_num r) (real_of_num 1))
              (real_sub (real_of_num m) (real_of_num 1)) [17]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),5,3,9,8,14,16;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_SEGMENT_CX]),5,3,9,8,14,17;
            (!x.
                x = Cx (real_of_num r)
                ==> x IN
                    closed_segment
                    [Cx (real_sub (real_of_num m) (real_of_num 1)),
                     Cx (real_of_num n)]) [18]
            proof
              let x be real^2;
              assume x = Cx (real_of_num r) [19];
              real_le (real_of_num m) (real_of_num n)
              ==> (!x y.
                       real_le
                       (real_sub (real_of_num m) (real_of_num 1))
                       x /\
                       real_le x y /\
                       real_le y (real_of_num n)
                       ==> real_le (Re (f (Cx y))) (Re (f (Cx x))))
              ==> real_le (real_of_num m) (real_of_num r)
              ==> real_le (real_of_num r) (real_of_num n)
              ==> x = Cx (real_of_num r)
              ==> real_le (real_sub (real_of_num m) (real_of_num 1))
                  (real_of_num r) /\
                  real_le (real_of_num r) (real_of_num n) \/
                  real_le (real_of_num n) (real_of_num r) /\
                  real_le (real_of_num r)
                  (real_sub (real_of_num m) (real_of_num 1)) [20]
                from REAL_ARITH_TAC;
              m <= n
              ==> (!x y.
                       real_le
                       (real_sub (real_of_num m) (real_of_num 1))
                       x /\
                       real_le x y /\
                       real_le y (real_of_num n)
                       ==> real_le (Re (f (Cx y))) (Re (f (Cx x))))
              ==> m <= r
              ==> r <= n
              ==> x = Cx (real_of_num r)
              ==> real_le (real_sub (real_of_num m) (real_of_num 1))
                  (real_of_num r) /\
                  real_le (real_of_num r) (real_of_num n) \/
                  real_le (real_of_num n) (real_of_num r) /\
                  real_le (real_of_num r)
                  (real_sub (real_of_num m) (real_of_num 1)) [21]
                by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_LE]),20;
              real_le (real_sub (real_of_num m) (real_of_num 1))
              (real_of_num r) /\
              real_le (real_of_num r) (real_of_num n) \/
              real_le (real_of_num n) (real_of_num r) /\
              real_le (real_of_num r)
              (real_sub (real_of_num m) (real_of_num 1)) [22]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),5,3,9,8,19,21;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_SEGMENT_CX]),5,3,9,8,19,22;
            (!x.
                x = Cx (real_sub (real_of_num r) (real_of_num 1)) \/
                x = Cx (real_of_num r)
                ==> x IN
                    closed_segment
                    [Cx (real_sub (real_of_num m) (real_of_num 1)),
                     Cx (real_of_num n)]) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (REPEAT STRIP_TAC),5,3,9,8,13,18;
            {Cx (real_sub (real_of_num r) (real_of_num 1)),
             Cx (real_of_num r)} SUBSET
            convex hull
            {Cx (real_sub (real_of_num m) (real_of_num 1)),
             Cx (real_of_num n)} [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_INSERT; NOT_IN_EMPTY; GSYM SEGMENT_CONVEX_HULL]),5,3,9,8,23;
            {Cx (real_sub (real_of_num r) (real_of_num 1)),
             Cx (real_of_num r)} SUBSET
            convex hull
            {Cx (real_sub (real_of_num m) (real_of_num 1)),
             Cx (real_of_num n)} /\
            convex
            (convex hull
             {Cx (real_sub (real_of_num m) (real_of_num 1)),
              Cx (real_of_num n)}) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_CONVEX_HULL]),5,3,9,8,24;
            convex hull
            {Cx (real_sub (real_of_num r) (real_of_num 1)),
             Cx (real_of_num r)} SUBSET
            convex hull
            {Cx (real_sub (real_of_num m) (real_of_num 1)),
             Cx (real_of_num n)} [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MINIMAL),5,3,9,8,25;
            !u.
                u IN
                convex hull
                {Cx (real_sub (real_of_num r) (real_of_num 1)),
                 Cx (real_of_num r)}
                ==> u IN
                    convex hull
                    {Cx (real_sub (real_of_num m) (real_of_num 1)),
                     Cx (real_of_num n)} [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SUBSET]),5,3,9,8,26;
            u IN
            convex hull
            {Cx (real_sub (real_of_num r) (real_of_num 1)),
             Cx (real_of_num r)}
            ==> u IN
                convex hull
                {Cx (real_sub (real_of_num m) (real_of_num 1)),
                 Cx (real_of_num n)} [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "u:complex"), (parse_term "u:complex"))),5,3,9,8,27;
            (u IN
            closed_segment
            [Cx (real_sub (real_of_num r) (real_of_num 1)),
             Cx (real_of_num r)]
            ==> u IN
                closed_segment
                [Cx (real_sub (real_of_num m) (real_of_num 1)),
                 Cx (real_of_num n)]) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SEGMENT_CONVEX_HULL]),5,3,9,8,28;
            (u IN
            closed_segment
            [Cx (real_sub (real_of_num m) (real_of_num 1)),
             Cx (real_of_num n)]) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "u IN segment[Cx(&r - &1),Cx(&r)]")),5,3,9,8,12,29;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,3,9,8,12,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,9,8,11;
        !u.
            u IN
            closed_segment
            [Cx (real_sub (real_of_num r) (real_of_num 1)),
             Cx (real_of_num r)]
            ==> real_le (Re (f (Cx (real_of_num r))))
                (Re
                (complex_mul (f u)
                (vector_sub (Cx (real_of_num r))
                (Cx (real_sub (real_of_num r) (real_of_num 1)))))) [31]
        proof
          let u be real^2;
          assume (u IN
                 closed_segment
                 [Cx (real_sub (real_of_num r) (real_of_num 1)),
                  Cx (real_of_num r)]) [32];
          ?y. u = Cx y [33]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_SEGMENT; REAL_CX; REAL]),5,4,3,9,8,32;
          !y.
              Cx y IN
              closed_segment
              [Cx (real_sub (real_of_num r) (real_of_num 1)),
               Cx (real_of_num r)]
              ==> real_le (Re (f (Cx (real_of_num r)))) (Re (f (Cx y))) [34]
          proof
            let y be real;
            assume (Cx y IN
                   closed_segment
                   [Cx (real_sub (real_of_num r) (real_of_num 1)),
                    Cx (real_of_num r)]) [35];
            real_le (real_of_num m) (real_of_num n)
            ==> real_le (real_of_num m) (real_of_num r)
            ==> real_le (real_of_num r) (real_of_num n)
            ==> real_le (real_sub (real_of_num r) (real_of_num 1)) y /\
                real_le y (real_of_num r) \/
                real_le (real_of_num r) y /\
                real_le y (real_sub (real_of_num r) (real_of_num 1))
            ==> real_le (real_sub (real_of_num m) (real_of_num 1)) y /\
                real_le y (real_of_num r) /\
                real_le (real_of_num r) (real_of_num n) [36]
              by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),4;
            real_le (real_sub (real_of_num r) (real_of_num 1)) y /\
            real_le y (real_of_num r) \/
            real_le (real_of_num r) y /\
            real_le y (real_sub (real_of_num r) (real_of_num 1))
            ==> real_le (real_sub (real_of_num m) (real_of_num 1)) y /\
                real_le y (real_of_num r) /\
                real_le (real_of_num r) (real_of_num n) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM REAL_OF_NUM_LE])))),5,4,9,8,36;
            real_le (real_sub (real_of_num m) (real_of_num 1)) y /\
            real_le y (real_of_num r) /\
            real_le (real_of_num r) (real_of_num n) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN_SEGMENT_CX]))),5,4,9,8,35,37;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,3,9,8,35,38;
          real_le (Re (f (Cx (real_of_num r)))) (Re (f u)) [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?y. u = Cx y") (CHOOSE_THEN SUBST_ALL_TAC)),5,4,3,9,8,32,33,34;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CX_SUB; COMPLEX_RING (parse_term "y * (x - (x - Cx(&1))) = y")]),5,4,3,9,8,32,39;
        (?u.
             u IN
             closed_segment
             [Cx (real_sub (real_of_num r) (real_of_num 1)),
              Cx (real_of_num r)] /\
             real_sub (Re (g (Cx (real_of_num r))))
             (Re (g (Cx (real_sub (real_of_num r) (real_of_num 1))))) =
             Re
             (complex_mul (f u)
             (vector_sub (Cx (real_of_num r))
             (Cx (real_sub (real_of_num r) (real_of_num 1))))))
        ==> real_le (Re (f (Cx (real_of_num r))))
            (real_sub (Re (g (Cx (real_of_num r))))
            (Re (g (Cx (real_sub (real_of_num r) (real_of_num 1)))))) [40] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "u:complex")
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))),5,4,3,9,8,31;
        ((!u.
              u IN
              closed_segment
              [Cx (real_sub (real_of_num r) (real_of_num 1)),
               Cx (real_of_num r)]
              ==> (g has_complex_derivative f u) (at u))
         ==> (?u.
                  u IN
                  closed_segment
                  [Cx (real_sub (real_of_num r) (real_of_num 1)),
                   Cx (real_of_num r)] /\
                  real_sub (Re (g (Cx (real_of_num r))))
                  (Re
                  (g (Cx (real_sub (real_of_num r) (real_of_num 1))))) =
                  Re
                  (complex_mul (f u)
                  (vector_sub (Cx (real_of_num r))
                  (Cx (real_sub (real_of_num r) (real_of_num 1)))))))
        ==> real_le (Re (f (Cx (real_of_num r))))
            (real_sub (Re (g (Cx (real_of_num r))))
            (Re (g (Cx (real_sub (real_of_num r) (real_of_num 1)))))) [41]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,3,9,8,10,40;
        real_le (Re (f (Cx (real_of_num r))))
        (real_sub (Re (g (Cx (real_of_num r))))
        (Re (g (Cx (real_sub (real_of_num r) (real_of_num 1)))))) [42] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "g:complex->complex";
     parse_term "f:complex->complex";
     parse_term "Cx(&r - &1)";
     parse_term "Cx(&r)"] COMPLEX_MVT_LINE)),5,4,3,9,8,41;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM REAL_OF_NUM_ADD; REAL_ARITH (parse_term "(x + &1) - &1 = x")]),5,4,3,9,8,42;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,4,3,7;
    !i.
    m <= i /\ i <= n
    ==> real_le (Re (f (Cx (real_of_num i))))
    (real_sub
    (Re (g (Cx (real_sub (real_of_num (i + 1)) (real_of_num 1)))))
    (Re (g (Cx (real_sub (real_of_num i) (real_of_num 1)))))) [43]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "r:num")),5,4,3,6;
    !i.
    m <= i /\ i <= n
    ==> real_le ((\k. Re (f (Cx (real_of_num k)))) i)
    ((\x.
        real_neg
        (real_sub
         (Re (g (Cx (real_sub (real_of_num x) (real_of_num 1)))))
        (Re (g (Cx (real_sub (real_of_num (x + 1)) (real_of_num 1)))))))
    i) [44]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_NEG_SUB])),5,4,3,43;
    real_le (sum (m..n) (\k. Re (f (Cx (real_of_num k)))))
    (sum (m..n)
    (\x.
    real_neg
    (real_sub (Re (g (Cx (real_sub (real_of_num x) (real_of_num 1)))))
    (Re (g (Cx (real_sub (real_of_num (x + 1)) (real_of_num 1)))))))) [45]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUM_LE_NUMSEG),5,4,3,44;
    real_le (sum (m..n) (\k. Re (f (Cx (real_of_num k)))))
    (real_neg
    (sum (m..n)
    (\k.
    real_sub (Re (g (Cx (real_sub (real_of_num k) (real_of_num 1)))))
    (Re (g (Cx (real_sub (real_of_num (k + 1)) (real_of_num 1)))))))) [46]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM SUM_NEG]),5,4,3,45;
    real_le
    (real_sub
    (Re
    (g
    (Cx (real_sub (real_add (real_of_num n) (real_of_num 1)) (real_of_num 1)))))
    (Re (g (Cx (real_sub (real_of_num m) (real_of_num 1))))))
    (Re
    (vector_sub (g (Cx (real_of_num n)))
    (g (Cx (real_sub (real_of_num m) (real_of_num 1)))))) [47]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC
  [RE_SUB; REAL_ARITH (parse_term "(x + &1) - &1 = x"); REAL_LE_REFL]),5,4,3;
    real_le
    (real_sub (Re (g (Cx (real_sub (real_of_num (n + 1)) (real_of_num 1)))))
    (Re (g (Cx (real_sub (real_of_num m) (real_of_num 1))))))
    (Re
    (vector_sub (g (Cx (real_of_num n)))
    (g (Cx (real_sub (real_of_num m) (real_of_num 1)))))) [48]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_SUB]),5,4,3,47;
    real_le
    (real_neg
    (sum (m..n)
    (\k.
    real_sub (Re (g (Cx (real_sub (real_of_num k) (real_of_num 1)))))
    (Re (g (Cx (real_sub (real_of_num (k + 1)) (real_of_num 1))))))))
    (Re
    (vector_sub (g (Cx (real_of_num n)))
    (g (Cx (real_sub (real_of_num m) (real_of_num 1)))))) [49]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [SUM_DIFFS; REAL_NEG_SUB]),5,4,3,48;
    real_le (sum (m..n) (\k. Re (f (Cx (real_of_num k)))))
    (real_neg
    (sum (m..n)
    (\k.
    real_sub (Re (g (Cx (real_sub (real_of_num k) (real_of_num 1)))))
    (Re (g (Cx (real_sub (real_of_num (k + 1)) (real_of_num 1)))))))) /\
    real_le
    (real_neg
    (sum (m..n)
    (\k.
    real_sub (Re (g (Cx (real_sub (real_of_num k) (real_of_num 1)))))
    (Re (g (Cx (real_sub (real_of_num (k + 1)) (real_of_num 1))))))))
    (Re
    (vector_sub (g (Cx (real_of_num n)))
    (g (Cx (real_sub (real_of_num m) (real_of_num 1)))))) [50]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,3,46,49;
    ?y.
    real_le (sum (m..n) (\k. Re (f (Cx (real_of_num k))))) y /\
    real_le y
    (Re
    (vector_sub (g (Cx (real_of_num n)))
    (g (Cx (real_sub (real_of_num m) (real_of_num 1)))))) [51]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "--sum(m..n) (\\k. Re(g(Cx(&(k) - &1))) - Re(g(Cx(&(k+1) - &1))))")),5,4,3,50;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),5,4,3,51;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let SUM_INTEGRAL_LBOUND_INCREASING = Miz3_inline.prove
 (`!f g m n.
      m <= n /\
      (!x. x IN segment[Cx(&m - &1),Cx(&n)]
           ==> (g has_complex_derivative f(x)) (at x)) /\
      (!x y. &m - &1 <= x /\ x <= y /\ y <= &n ==> Re(f(Cx x)) <= Re(f(Cx y)))
      ==> Re(g(Cx(&n)) - g(Cx(&m - &1))) <= sum(m..n) (\k. Re(f(Cx(&k))))`,
  ("@binding:Multivariate/canal.ml:3296:4:SUM_INTEGRAL_LBOUND_INCREASING:0", {miz|forall f g m n.
    m <= n /\
    (forall x.
         x IN segment [Cx (&m - &1),Cx (&n)]
         ==> (g has_complex_derivative f x) (at x)) /\
    (forall x y.
         &m - &1 <= x /\ x <= y /\ y <= &n
         ==> Re (f (Cx x)) <= Re (f (Cx y)))
    ==> Re (g (Cx (&n)) - g (Cx (&m - &1))) <=
        sum (m..n) (\k. Re (f (Cx (&k))))
proof
  let f g be real^2->real^2;
  let m n be num;
  assume m <= n /\
  (forall x.
       x IN segment [Cx (&m - &1),Cx (&n)]
       ==> (g has_complex_derivative f x) (at x)) /\
  (forall x y.
       &m - &1 <= x /\ x <= y /\ y <= &n
       ==> Re (f (Cx x)) <= Re (f (Cx y))) [hyp];
  (m <= n /\
   (forall x.
        x IN segment [Cx (&m - &1),Cx (&n)]
        ==> ((\z. --g z) has_complex_derivative --f x) (at x)) /\
   (forall x y.
        &m - &1 <= x /\ x <= y /\ y <= &n
        ==> Re (f (Cx x)) <= Re (f (Cx y)))
   ==> Re (g (Cx (&n))) - Re (g (Cx (&m - &1))) <=
       sum (m..n) (\k. Re (f (Cx (&k)))))
  ==> Re (g (Cx (&n))) - Re (g (Cx (&m - &1))) <=
      sum (m..n) (\k. Re (f (Cx (&k)))) [sufficient2] by ASM_SIMP_TAC [HAS_COMPLEX_DERIVATIVE_NEG], hyp;
  (m <= n /\
   (forall x.
        x IN segment [Cx (&m - &1),Cx (&n)]
        ==> ((\z. --g z) has_complex_derivative (\z. --f z) x) (at x)) /\
   (forall x y.
        &m - &1 <= x /\ x <= y /\ y <= &n
        ==> Re ((\z. --f z) (Cx y)) <= Re ((\z. --f z) (Cx x)))
   ==> sum (m..n) (\k. Re ((\z. --f z) (Cx (&k)))) <=
       Re ((\z. --g z) (Cx (&n)) - (\z. --g z) (Cx (&m - &1))))
  ==> Re (g (Cx (&n)) - g (Cx (&m - &1))) <=
      sum (m..n) (\k. Re (f (Cx (&k)))) [sufficient] by REWRITE_TAC
    [RE_NEG;
    RE_SUB;
    SUM_NEG;
    REAL_LE_NEG2;
    REAL_ARITH `--x - --y:real = --(x - y)`], sufficient2;
qed by MP_TAC
  (ISPECL
     [`\z. --((f:complex->complex) z)`;
     `\z. --((g:complex->complex) z)`;
     `m:num`;
     `n:num`] SUM_INTEGRAL_UBOUND_DECREASING), hyp, sufficient;
|miz}));;

let SUM_INTEGRAL_LBOUND_DECREASING = Miz3_inline.prove
 (`!f g m n.
      m <= n /\
      (!x. x IN segment[Cx(&m),Cx(&n + &1)]
           ==> (g has_complex_derivative f(x)) (at x)) /\
      (!x y. &m <= x /\ x <= y /\ y <= &n + &1 ==> Re(f(Cx y)) <= Re(f(Cx x)))
      ==> Re(g(Cx(&n + &1)) - g(Cx(&m))) <= sum(m..n) (\k. Re(f(Cx(&k))))`,
  ("@binding:Multivariate/canal.ml:3311:4:SUM_INTEGRAL_LBOUND_DECREASING:0", {miz|forall f g m n.
    m <= n /\
    (forall x.
         x IN segment [Cx (&m),Cx (&n + &1)]
         ==> (g has_complex_derivative f x) (at x)) /\
    (forall x y.
         &m <= x /\ x <= y /\ y <= &n + &1
         ==> Re (f (Cx y)) <= Re (f (Cx x)))
    ==> Re (g (Cx (&n + &1)) - g (Cx (&m))) <=
        sum (m..n) (\k. Re (f (Cx (&k))))
proof
  let f g be real^2->real^2;
  let m n be num;
  assume m <= n /\
  (forall x.
       x IN segment [Cx (&m),Cx (&n + &1)]
       ==> (g has_complex_derivative f x) (at x)) /\
  (forall x y.
       &m <= x /\ x <= y /\ y <= &n + &1
       ==> Re (f (Cx y)) <= Re (f (Cx x))) [hyp];
  (m <= n /\
   (forall x.
        x IN segment [Cx (&m),Cx (&n + &1)]
        ==> ((\z. --g z) has_complex_derivative --f x) (at x)) /\
   (forall x y.
        &m <= x /\ x <= y /\ y <= &n + &1
        ==> Re (f (Cx y)) <= Re (f (Cx x)))
   ==> Re (g (Cx (&n + &1))) - Re (g (Cx (&m))) <=
       sum (m..n) (\k. Re (f (Cx (&k)))))
  ==> Re (g (Cx (&n + &1))) - Re (g (Cx (&m))) <=
      sum (m..n) (\k. Re (f (Cx (&k)))) [sufficient2] by ASM_SIMP_TAC [HAS_COMPLEX_DERIVATIVE_NEG], hyp;
  (m <= n /\
   (forall x.
        x IN segment [Cx (&m),Cx (&n + &1)]
        ==> ((\z. --g z) has_complex_derivative (\z. --f z) x) (at x)) /\
   (forall x y.
        &m <= x /\ x <= y /\ y <= &n + &1
        ==> Re ((\z. --f z) (Cx x)) <= Re ((\z. --f z) (Cx y)))
   ==> sum (m..n) (\k. Re ((\z. --f z) (Cx (&k)))) <=
       Re ((\z. --g z) (Cx (&n + &1)) - (\z. --g z) (Cx (&m))))
  ==> Re (g (Cx (&n + &1)) - g (Cx (&m))) <=
      sum (m..n) (\k. Re (f (Cx (&k)))) [sufficient] by REWRITE_TAC
    [RE_NEG;
    RE_SUB;
    SUM_NEG;
    REAL_LE_NEG2;
    REAL_ARITH `--x - --y:real = --(x - y)`], sufficient2;
qed by MP_TAC
  (ISPECL
     [`\z. --((f:complex->complex) z)`;
     `\z. --((g:complex->complex) z)`;
     `m:num`;
     `n:num`] SUM_INTEGRAL_UBOUND_INCREASING), hyp, sufficient;
|miz}));;

let SUM_INTEGRAL_BOUNDS_INCREASING = Miz3_inline.prove
 (`!f g m n.
         m <= n /\
         (!x. x IN segment[Cx(&m - &1),Cx (&n + &1)]
              ==> (g has_complex_derivative f x) (at x)) /\
         (!x y.
              &m - &1 <= x /\ x <= y /\ y <= &n + &1
              ==> Re(f(Cx x)) <= Re(f(Cx y)))
         ==> Re(g(Cx(&n)) - g(Cx(&m - &1))) <= sum(m..n) (\k. Re(f(Cx(&k)))) /\
             sum (m..n) (\k. Re(f(Cx(&k)))) <= Re(g(Cx(&n + &1)) - g(Cx(&m)))`,
  ("@binding:Multivariate/canal.ml:3326:4:SUM_INTEGRAL_BOUNDS_INCREASING:0", {miz|!f g m n.
    m <= n /\
    (!x.
         x IN
         closed_segment
         [Cx (real_sub (real_of_num m) (real_of_num 1)),
          Cx (real_add (real_of_num n) (real_of_num 1))]
         ==> (g has_complex_derivative f x) (at x)) /\
    (!x y.
         real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
         real_le x y /\
         real_le y (real_add (real_of_num n) (real_of_num 1))
         ==> real_le (Re (f (Cx x))) (Re (f (Cx y))))
    ==> real_le
        (Re
        (vector_sub (g (Cx (real_of_num n)))
        (g (Cx (real_sub (real_of_num m) (real_of_num 1))))))
        (sum (m..n) (\k. Re (f (Cx (real_of_num k))))) /\
        real_le (sum (m..n) (\k. Re (f (Cx (real_of_num k)))))
        (Re
        (vector_sub (g (Cx (real_add (real_of_num n) (real_of_num 1))))
        (g (Cx (real_of_num m))))) [1]
proof
  !g f m n.
      (!x y.
           real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
           real_le x y /\
           real_le y (real_add (real_of_num n) (real_of_num 1))
           ==> real_le (Re (f (Cx x))) (Re (f (Cx y))))
      ==> (!x.
               x IN
               closed_segment
               [Cx (real_sub (real_of_num m) (real_of_num 1)),
                Cx (real_add (real_of_num n) (real_of_num 1))]
               ==> (g has_complex_derivative f x) (at x))
      ==> m <= n
      ==> real_le
          (Re
          (vector_sub (g (Cx (real_of_num n)))
          (g (Cx (real_sub (real_of_num m) (real_of_num 1))))))
          (sum (m..n) (\k. Re (f (Cx (real_of_num k))))) [2]
  proof
    let g f be real^2->real^2;
    let m n be num;
    assume !x y.
               real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
               real_le x y /\
               real_le y (real_add (real_of_num n) (real_of_num 1))
               ==> real_le (Re (f (Cx x))) (Re (f (Cx y))) [3];
    assume !x.
               x IN
               closed_segment
               [Cx (real_sub (real_of_num m) (real_of_num 1)),
                Cx (real_add (real_of_num n) (real_of_num 1))]
               ==> (g has_complex_derivative f x) (at x) [4];
    assume m <= n [5];
    !x.
    x IN
    closed_segment
    [Cx (real_sub (real_of_num m) (real_of_num 1)),Cx (real_of_num n)]
    ==> (g has_complex_derivative f x) (at x) [6]
    proof
      let x be real^2;
      assume (x IN
             closed_segment
             [Cx (real_sub (real_of_num m) (real_of_num 1)),
              Cx (real_of_num n)]) [7];
      (Im x = (real_of_num 0) /\
      (real_le (real_sub (real_of_num m) (real_of_num 1)) (Re x) /\
       real_le (Re x) (real_of_num n) \/
       real_le (real_of_num n) (Re x) /\
       real_le (Re x) (real_sub (real_of_num m) (real_of_num 1)))
      ==> (!x y.
               real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
               real_le x y /\
               real_le y (real_add (real_of_num n) (real_of_num 1))
               ==> real_le (Re (f (Cx x))) (Re (f (Cx y))))
      ==> real_le (real_of_num m) (real_of_num n)
      ==> x IN
          closed_segment
          [Cx (real_sub (real_of_num m) (real_of_num 1)),
           Cx (real_add (real_of_num n) (real_of_num 1))]) [8]
      proof
        assume Im x = (real_of_num 0) /\
               (real_le (real_sub (real_of_num m) (real_of_num 1))
                (Re x) /\
                real_le (Re x) (real_of_num n) \/
                real_le (real_of_num n) (Re x) /\
                real_le (Re x)
                (real_sub (real_of_num m) (real_of_num 1))) [9];
        assume !x y.
                   real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
                   real_le x y /\
                   real_le y (real_add (real_of_num n) (real_of_num 1))
                   ==> real_le (Re (f (Cx x))) (Re (f (Cx y))) [10];
        assume real_le (real_of_num m) (real_of_num n) [11];
        Im x = (real_of_num 0) /\
        (real_le (real_sub (real_of_num m) (real_of_num 1)) (Re x) /\
         real_le (Re x) (real_add (real_of_num n) (real_of_num 1)) \/
         real_le (real_add (real_of_num n) (real_of_num 1)) (Re x) /\
         real_le (Re x) (real_sub (real_of_num m) (real_of_num 1))) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REAL_ARITH_TAC),11,10,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_SEGMENT_CX_GEN]),11,10,9,12;
      (x IN
      closed_segment
      [Cx (real_sub (real_of_num m) (real_of_num 1)),
       Cx (real_add (real_of_num n) (real_of_num 1))]) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_SEGMENT_CX_GEN; GSYM REAL_OF_NUM_LE])),5,3,7,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,3,7,13;
    !x y.
    real_le y (real_of_num n)
    ==> real_le x y
    ==> real_le (real_sub (real_of_num m) (real_of_num 1)) x
    ==> real_le (Re (f (Cx x))) (Re (f (Cx y))) [14]
    proof
      let x y be real;
      assume real_le y (real_of_num n) [15];
      assume real_le x y [16];
      assume real_le (real_sub (real_of_num m) (real_of_num 1)) x [17];
      real_le y (real_of_num n)
      ==> real_le x y
      ==> real_le (real_sub (real_of_num m) (real_of_num 1)) x
      ==> (!x.
               Im x = (real_of_num 0) /\
               (real_le (real_sub (real_of_num m) (real_of_num 1))
                (Re x) /\
                real_le (Re x)
                (real_add (real_of_num n) (real_of_num 1)) \/
                real_le (real_add (real_of_num n) (real_of_num 1))
                (Re x) /\
                real_le (Re x)
                (real_sub (real_of_num m) (real_of_num 1)))
               ==> (g has_complex_derivative f x) (at x))
      ==> real_le (real_of_num m) (real_of_num n)
      ==> real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
          real_le x y /\
          real_le y (real_add (real_of_num n) (real_of_num 1)) [18]
      proof
        assume real_le y (real_of_num n) [19];
        assume real_le x y [20];
        assume real_le (real_sub (real_of_num m) (real_of_num 1)) x [21];
        assume !x.
                   Im x = (real_of_num 0) /\
                   (real_le (real_sub (real_of_num m) (real_of_num 1))
                    (Re x) /\
                    real_le (Re x)
                    (real_add (real_of_num n) (real_of_num 1)) \/
                    real_le (real_add (real_of_num n) (real_of_num 1))
                    (Re x) /\
                    real_le (Re x)
                    (real_sub (real_of_num m) (real_of_num 1)))
                   ==> (g has_complex_derivative f x) (at x) [22];
        assume real_le (real_of_num m) (real_of_num n) [23];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),23,22,21,20,19;
      real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
      real_le x y /\
      real_le y (real_add (real_of_num n) (real_of_num 1)) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_SEGMENT_CX_GEN; GSYM REAL_OF_NUM_LE])),5,4,17,16,15,18;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,3,17,16,15,24;
    m <= n /\
    (!x.
    x IN
    closed_segment
    [Cx (real_sub (real_of_num m) (real_of_num 1)),Cx (real_of_num n)]
    ==> (g has_complex_derivative f x) (at x)) /\
    (!x y.
    real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
    real_le x y /\
    real_le y (real_of_num n)
    ==> real_le (Re (f (Cx x))) (Re (f (Cx y)))) [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT STRIP_TAC),5,4,3,5,6,14;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUM_INTEGRAL_LBOUND_INCREASING),5,4,3,25;
  !f g n m.
      (!x y.
           real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
           real_le x y /\
           real_le y (real_add (real_of_num n) (real_of_num 1))
           ==> real_le (Re (f (Cx x))) (Re (f (Cx y))))
      ==> (!x.
               x IN
               closed_segment
               [Cx (real_sub (real_of_num m) (real_of_num 1)),
                Cx (real_add (real_of_num n) (real_of_num 1))]
               ==> (g has_complex_derivative f x) (at x))
      ==> m <= n
      ==> real_le (sum (m..n) (\k. Re (f (Cx (real_of_num k)))))
          (Re
          (vector_sub
           (g (Cx (real_add (real_of_num n) (real_of_num 1))))
          (g (Cx (real_of_num m))))) [26]
  proof
    let f g be real^2->real^2;
    let n m be num;
    assume !x y.
               real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
               real_le x y /\
               real_le y (real_add (real_of_num n) (real_of_num 1))
               ==> real_le (Re (f (Cx x))) (Re (f (Cx y))) [27];
    assume !x.
               x IN
               closed_segment
               [Cx (real_sub (real_of_num m) (real_of_num 1)),
                Cx (real_add (real_of_num n) (real_of_num 1))]
               ==> (g has_complex_derivative f x) (at x) [28];
    assume m <= n [29];
    !x.
    x IN
    closed_segment
    [Cx (real_of_num m),Cx (real_add (real_of_num n) (real_of_num 1))]
    ==> (g has_complex_derivative f x) (at x) [30]
    proof
      let x be real^2;
      assume (x IN
             closed_segment
             [Cx (real_of_num m),
              Cx (real_add (real_of_num n) (real_of_num 1))]) [31];
      (Im x = (real_of_num 0) /\
      (real_le (real_of_num m) (Re x) /\
       real_le (Re x) (real_add (real_of_num n) (real_of_num 1)) \/
       real_le (real_add (real_of_num n) (real_of_num 1)) (Re x) /\
       real_le (Re x) (real_of_num m))
      ==> (!x y.
               real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
               real_le x y /\
               real_le y (real_add (real_of_num n) (real_of_num 1))
               ==> real_le (Re (f (Cx x))) (Re (f (Cx y))))
      ==> real_le (real_of_num m) (real_of_num n)
      ==> x IN
          closed_segment
          [Cx (real_sub (real_of_num m) (real_of_num 1)),
           Cx (real_add (real_of_num n) (real_of_num 1))]) [32]
      proof
        assume Im x = (real_of_num 0) /\
               (real_le (real_of_num m) (Re x) /\
                real_le (Re x)
                (real_add (real_of_num n) (real_of_num 1)) \/
                real_le (real_add (real_of_num n) (real_of_num 1))
                (Re x) /\
                real_le (Re x) (real_of_num m)) [33];
        assume !x y.
                   real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
                   real_le x y /\
                   real_le y (real_add (real_of_num n) (real_of_num 1))
                   ==> real_le (Re (f (Cx x))) (Re (f (Cx y))) [34];
        assume real_le (real_of_num m) (real_of_num n) [35];
        Im x = (real_of_num 0) /\
        (real_le (real_sub (real_of_num m) (real_of_num 1)) (Re x) /\
         real_le (Re x) (real_add (real_of_num n) (real_of_num 1)) \/
         real_le (real_add (real_of_num n) (real_of_num 1)) (Re x) /\
         real_le (Re x) (real_sub (real_of_num m) (real_of_num 1))) [36]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REAL_ARITH_TAC),35,34,33;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_SEGMENT_CX_GEN]),35,34,33,36;
      (x IN
      closed_segment
      [Cx (real_sub (real_of_num m) (real_of_num 1)),
       Cx (real_add (real_of_num n) (real_of_num 1))]) [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_SEGMENT_CX_GEN; GSYM REAL_OF_NUM_LE])),29,27,31,32;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),29,28,27,31,37;
    !x y.
    real_le y (real_add (real_of_num n) (real_of_num 1))
    ==> real_le x y
    ==> real_le (real_of_num m) x
    ==> real_le (Re (f (Cx x))) (Re (f (Cx y))) [38]
    proof
      let x y be real;
      assume real_le y (real_add (real_of_num n) (real_of_num 1)) [39];
      assume real_le x y [40];
      assume real_le (real_of_num m) x [41];
      real_le y (real_add (real_of_num n) (real_of_num 1))
      ==> real_le x y
      ==> real_le (real_of_num m) x
      ==> (!x.
               Im x = (real_of_num 0) /\
               (real_le (real_sub (real_of_num m) (real_of_num 1))
                (Re x) /\
                real_le (Re x)
                (real_add (real_of_num n) (real_of_num 1)) \/
                real_le (real_add (real_of_num n) (real_of_num 1))
                (Re x) /\
                real_le (Re x)
                (real_sub (real_of_num m) (real_of_num 1)))
               ==> (g has_complex_derivative f x) (at x))
      ==> real_le (real_of_num m) (real_of_num n)
      ==> real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
          real_le x y /\
          real_le y (real_add (real_of_num n) (real_of_num 1)) [42]
      proof
        assume real_le y (real_add (real_of_num n) (real_of_num 1)) [43];
        assume real_le x y [44];
        assume real_le (real_of_num m) x [45];
        assume !x.
                   Im x = (real_of_num 0) /\
                   (real_le (real_sub (real_of_num m) (real_of_num 1))
                    (Re x) /\
                    real_le (Re x)
                    (real_add (real_of_num n) (real_of_num 1)) \/
                    real_le (real_add (real_of_num n) (real_of_num 1))
                    (Re x) /\
                    real_le (Re x)
                    (real_sub (real_of_num m) (real_of_num 1)))
                   ==> (g has_complex_derivative f x) (at x) [46];
        assume real_le (real_of_num m) (real_of_num n) [47];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),47,46,45,44,43;
      real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
      real_le x y /\
      real_le y (real_add (real_of_num n) (real_of_num 1)) [48]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_SEGMENT_CX_GEN; GSYM REAL_OF_NUM_LE])),29,28,41,40,39,42;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),29,28,27,41,40,39,48;
    m <= n /\
    (!x.
    x IN
    closed_segment
    [Cx (real_of_num m),Cx (real_add (real_of_num n) (real_of_num 1))]
    ==> (g has_complex_derivative f x) (at x)) /\
    (!x y.
    real_le (real_of_num m) x /\
    real_le x y /\
    real_le y (real_add (real_of_num n) (real_of_num 1))
    ==> real_le (Re (f (Cx x))) (Re (f (Cx y)))) [49]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT STRIP_TAC),29,28,27,29,30,38;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUM_INTEGRAL_UBOUND_INCREASING),29,28,27,49;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,26;
|miz}));;

let SUM_INTEGRAL_BOUNDS_DECREASING = Miz3_inline.prove
 (`!f g m n.
      m <= n /\
      (!x. x IN segment[Cx(&m - &1),Cx(&n + &1)]
           ==> (g has_complex_derivative f(x)) (at x)) /\
      (!x y. &m - &1 <= x /\ x <= y /\ y <= &n + &1
             ==> Re(f(Cx y)) <= Re(f(Cx x)))
      ==> Re(g(Cx(&n + &1)) - g(Cx(&m))) <= sum(m..n) (\k. Re(f(Cx(&k)))) /\
          sum(m..n) (\k. Re(f(Cx(&k)))) <= Re(g(Cx(&n)) - g(Cx(&m - &1)))`,
  ("@binding:Multivariate/canal.ml:3344:4:SUM_INTEGRAL_BOUNDS_DECREASING:0", {miz|!f g m n.
    m <= n /\
    (!x.
         x IN
         closed_segment
         [Cx (real_sub (real_of_num m) (real_of_num 1)),
          Cx (real_add (real_of_num n) (real_of_num 1))]
         ==> (g has_complex_derivative f x) (at x)) /\
    (!x y.
         real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
         real_le x y /\
         real_le y (real_add (real_of_num n) (real_of_num 1))
         ==> real_le (Re (f (Cx y))) (Re (f (Cx x))))
    ==> real_le
        (Re
        (vector_sub (g (Cx (real_add (real_of_num n) (real_of_num 1))))
        (g (Cx (real_of_num m)))))
        (sum (m..n) (\k. Re (f (Cx (real_of_num k))))) /\
        real_le (sum (m..n) (\k. Re (f (Cx (real_of_num k)))))
        (Re
        (vector_sub (g (Cx (real_of_num n)))
        (g (Cx (real_sub (real_of_num m) (real_of_num 1)))))) [1]
proof
  !g f m n.
      (!x y.
           real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
           real_le x y /\
           real_le y (real_add (real_of_num n) (real_of_num 1))
           ==> real_le (Re (f (Cx y))) (Re (f (Cx x))))
      ==> (!x.
               x IN
               closed_segment
               [Cx (real_sub (real_of_num m) (real_of_num 1)),
                Cx (real_add (real_of_num n) (real_of_num 1))]
               ==> (g has_complex_derivative f x) (at x))
      ==> m <= n
      ==> real_le
          (Re
          (vector_sub
           (g (Cx (real_add (real_of_num n) (real_of_num 1))))
          (g (Cx (real_of_num m)))))
          (sum (m..n) (\k. Re (f (Cx (real_of_num k))))) [2]
  proof
    let g f be real^2->real^2;
    let m n be num;
    assume !x y.
               real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
               real_le x y /\
               real_le y (real_add (real_of_num n) (real_of_num 1))
               ==> real_le (Re (f (Cx y))) (Re (f (Cx x))) [3];
    assume !x.
               x IN
               closed_segment
               [Cx (real_sub (real_of_num m) (real_of_num 1)),
                Cx (real_add (real_of_num n) (real_of_num 1))]
               ==> (g has_complex_derivative f x) (at x) [4];
    assume m <= n [5];
    !x.
    x IN
    closed_segment
    [Cx (real_of_num m),Cx (real_add (real_of_num n) (real_of_num 1))]
    ==> (g has_complex_derivative f x) (at x) [6]
    proof
      let x be real^2;
      assume (x IN
             closed_segment
             [Cx (real_of_num m),
              Cx (real_add (real_of_num n) (real_of_num 1))]) [7];
      (Im x = (real_of_num 0) /\
      (real_le (real_of_num m) (Re x) /\
       real_le (Re x) (real_add (real_of_num n) (real_of_num 1)) \/
       real_le (real_add (real_of_num n) (real_of_num 1)) (Re x) /\
       real_le (Re x) (real_of_num m))
      ==> (!x y.
               real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
               real_le x y /\
               real_le y (real_add (real_of_num n) (real_of_num 1))
               ==> real_le (Re (f (Cx y))) (Re (f (Cx x))))
      ==> real_le (real_of_num m) (real_of_num n)
      ==> x IN
          closed_segment
          [Cx (real_sub (real_of_num m) (real_of_num 1)),
           Cx (real_add (real_of_num n) (real_of_num 1))]) [8]
      proof
        assume Im x = (real_of_num 0) /\
               (real_le (real_of_num m) (Re x) /\
                real_le (Re x)
                (real_add (real_of_num n) (real_of_num 1)) \/
                real_le (real_add (real_of_num n) (real_of_num 1))
                (Re x) /\
                real_le (Re x) (real_of_num m)) [9];
        assume !x y.
                   real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
                   real_le x y /\
                   real_le y (real_add (real_of_num n) (real_of_num 1))
                   ==> real_le (Re (f (Cx y))) (Re (f (Cx x))) [10];
        assume real_le (real_of_num m) (real_of_num n) [11];
        Im x = (real_of_num 0) /\
        (real_le (real_sub (real_of_num m) (real_of_num 1)) (Re x) /\
         real_le (Re x) (real_add (real_of_num n) (real_of_num 1)) \/
         real_le (real_add (real_of_num n) (real_of_num 1)) (Re x) /\
         real_le (Re x) (real_sub (real_of_num m) (real_of_num 1))) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REAL_ARITH_TAC),11,10,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_SEGMENT_CX_GEN]),11,10,9,12;
      (x IN
      closed_segment
      [Cx (real_sub (real_of_num m) (real_of_num 1)),
       Cx (real_add (real_of_num n) (real_of_num 1))]) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_SEGMENT_CX_GEN; GSYM REAL_OF_NUM_LE])),5,3,7,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,3,7,13;
    !y x.
    real_le y (real_add (real_of_num n) (real_of_num 1))
    ==> real_le x y
    ==> real_le (real_of_num m) x
    ==> real_le (Re (f (Cx y))) (Re (f (Cx x))) [14]
    proof
      let y x be real;
      assume real_le y (real_add (real_of_num n) (real_of_num 1)) [15];
      assume real_le x y [16];
      assume real_le (real_of_num m) x [17];
      real_le y (real_add (real_of_num n) (real_of_num 1))
      ==> real_le x y
      ==> real_le (real_of_num m) x
      ==> (!x.
               Im x = (real_of_num 0) /\
               (real_le (real_sub (real_of_num m) (real_of_num 1))
                (Re x) /\
                real_le (Re x)
                (real_add (real_of_num n) (real_of_num 1)) \/
                real_le (real_add (real_of_num n) (real_of_num 1))
                (Re x) /\
                real_le (Re x)
                (real_sub (real_of_num m) (real_of_num 1)))
               ==> (g has_complex_derivative f x) (at x))
      ==> real_le (real_of_num m) (real_of_num n)
      ==> real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
          real_le x y /\
          real_le y (real_add (real_of_num n) (real_of_num 1)) [18]
      proof
        assume real_le y (real_add (real_of_num n) (real_of_num 1)) [19];
        assume real_le x y [20];
        assume real_le (real_of_num m) x [21];
        assume !x.
                   Im x = (real_of_num 0) /\
                   (real_le (real_sub (real_of_num m) (real_of_num 1))
                    (Re x) /\
                    real_le (Re x)
                    (real_add (real_of_num n) (real_of_num 1)) \/
                    real_le (real_add (real_of_num n) (real_of_num 1))
                    (Re x) /\
                    real_le (Re x)
                    (real_sub (real_of_num m) (real_of_num 1)))
                   ==> (g has_complex_derivative f x) (at x) [22];
        assume real_le (real_of_num m) (real_of_num n) [23];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),23,22,21,20,19;
      real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
      real_le x y /\
      real_le y (real_add (real_of_num n) (real_of_num 1)) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_SEGMENT_CX_GEN; GSYM REAL_OF_NUM_LE])),5,4,17,16,15,18;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,3,17,16,15,24;
    m <= n /\
    (!x.
    x IN
    closed_segment
    [Cx (real_of_num m),Cx (real_add (real_of_num n) (real_of_num 1))]
    ==> (g has_complex_derivative f x) (at x)) /\
    (!x y.
    real_le (real_of_num m) x /\
    real_le x y /\
    real_le y (real_add (real_of_num n) (real_of_num 1))
    ==> real_le (Re (f (Cx y))) (Re (f (Cx x)))) [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT STRIP_TAC),5,4,3,5,6,14;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUM_INTEGRAL_LBOUND_DECREASING),5,4,3,25;
  !f g n m.
      (!x y.
           real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
           real_le x y /\
           real_le y (real_add (real_of_num n) (real_of_num 1))
           ==> real_le (Re (f (Cx y))) (Re (f (Cx x))))
      ==> (!x.
               x IN
               closed_segment
               [Cx (real_sub (real_of_num m) (real_of_num 1)),
                Cx (real_add (real_of_num n) (real_of_num 1))]
               ==> (g has_complex_derivative f x) (at x))
      ==> m <= n
      ==> real_le (sum (m..n) (\k. Re (f (Cx (real_of_num k)))))
          (Re
          (vector_sub (g (Cx (real_of_num n)))
          (g (Cx (real_sub (real_of_num m) (real_of_num 1)))))) [26]
  proof
    let f g be real^2->real^2;
    let n m be num;
    assume !x y.
               real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
               real_le x y /\
               real_le y (real_add (real_of_num n) (real_of_num 1))
               ==> real_le (Re (f (Cx y))) (Re (f (Cx x))) [27];
    assume !x.
               x IN
               closed_segment
               [Cx (real_sub (real_of_num m) (real_of_num 1)),
                Cx (real_add (real_of_num n) (real_of_num 1))]
               ==> (g has_complex_derivative f x) (at x) [28];
    assume m <= n [29];
    !x.
    x IN
    closed_segment
    [Cx (real_sub (real_of_num m) (real_of_num 1)),Cx (real_of_num n)]
    ==> (g has_complex_derivative f x) (at x) [30]
    proof
      let x be real^2;
      assume (x IN
             closed_segment
             [Cx (real_sub (real_of_num m) (real_of_num 1)),
              Cx (real_of_num n)]) [31];
      (Im x = (real_of_num 0) /\
      (real_le (real_sub (real_of_num m) (real_of_num 1)) (Re x) /\
       real_le (Re x) (real_of_num n) \/
       real_le (real_of_num n) (Re x) /\
       real_le (Re x) (real_sub (real_of_num m) (real_of_num 1)))
      ==> (!x y.
               real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
               real_le x y /\
               real_le y (real_add (real_of_num n) (real_of_num 1))
               ==> real_le (Re (f (Cx y))) (Re (f (Cx x))))
      ==> real_le (real_of_num m) (real_of_num n)
      ==> x IN
          closed_segment
          [Cx (real_sub (real_of_num m) (real_of_num 1)),
           Cx (real_add (real_of_num n) (real_of_num 1))]) [32]
      proof
        assume Im x = (real_of_num 0) /\
               (real_le (real_sub (real_of_num m) (real_of_num 1))
                (Re x) /\
                real_le (Re x) (real_of_num n) \/
                real_le (real_of_num n) (Re x) /\
                real_le (Re x)
                (real_sub (real_of_num m) (real_of_num 1))) [33];
        assume !x y.
                   real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
                   real_le x y /\
                   real_le y (real_add (real_of_num n) (real_of_num 1))
                   ==> real_le (Re (f (Cx y))) (Re (f (Cx x))) [34];
        assume real_le (real_of_num m) (real_of_num n) [35];
        Im x = (real_of_num 0) /\
        (real_le (real_sub (real_of_num m) (real_of_num 1)) (Re x) /\
         real_le (Re x) (real_add (real_of_num n) (real_of_num 1)) \/
         real_le (real_add (real_of_num n) (real_of_num 1)) (Re x) /\
         real_le (Re x) (real_sub (real_of_num m) (real_of_num 1))) [36]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REAL_ARITH_TAC),35,34,33;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_SEGMENT_CX_GEN]),35,34,33,36;
      (x IN
      closed_segment
      [Cx (real_sub (real_of_num m) (real_of_num 1)),
       Cx (real_add (real_of_num n) (real_of_num 1))]) [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_SEGMENT_CX_GEN; GSYM REAL_OF_NUM_LE])),29,27,31,32;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),29,28,27,31,37;
    !y x.
    real_le y (real_of_num n)
    ==> real_le x y
    ==> real_le (real_sub (real_of_num m) (real_of_num 1)) x
    ==> real_le (Re (f (Cx y))) (Re (f (Cx x))) [38]
    proof
      let y x be real;
      assume real_le y (real_of_num n) [39];
      assume real_le x y [40];
      assume real_le (real_sub (real_of_num m) (real_of_num 1)) x [41];
      real_le y (real_of_num n)
      ==> real_le x y
      ==> real_le (real_sub (real_of_num m) (real_of_num 1)) x
      ==> (!x.
               Im x = (real_of_num 0) /\
               (real_le (real_sub (real_of_num m) (real_of_num 1))
                (Re x) /\
                real_le (Re x)
                (real_add (real_of_num n) (real_of_num 1)) \/
                real_le (real_add (real_of_num n) (real_of_num 1))
                (Re x) /\
                real_le (Re x)
                (real_sub (real_of_num m) (real_of_num 1)))
               ==> (g has_complex_derivative f x) (at x))
      ==> real_le (real_of_num m) (real_of_num n)
      ==> real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
          real_le x y /\
          real_le y (real_add (real_of_num n) (real_of_num 1)) [42]
      proof
        assume real_le y (real_of_num n) [43];
        assume real_le x y [44];
        assume real_le (real_sub (real_of_num m) (real_of_num 1)) x [45];
        assume !x.
                   Im x = (real_of_num 0) /\
                   (real_le (real_sub (real_of_num m) (real_of_num 1))
                    (Re x) /\
                    real_le (Re x)
                    (real_add (real_of_num n) (real_of_num 1)) \/
                    real_le (real_add (real_of_num n) (real_of_num 1))
                    (Re x) /\
                    real_le (Re x)
                    (real_sub (real_of_num m) (real_of_num 1)))
                   ==> (g has_complex_derivative f x) (at x) [46];
        assume real_le (real_of_num m) (real_of_num n) [47];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),47,46,45,44,43;
      real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
      real_le x y /\
      real_le y (real_add (real_of_num n) (real_of_num 1)) [48]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_SEGMENT_CX_GEN; GSYM REAL_OF_NUM_LE])),29,28,41,40,39,42;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),29,28,27,41,40,39,48;
    m <= n /\
    (!x.
    x IN
    closed_segment
    [Cx (real_sub (real_of_num m) (real_of_num 1)),Cx (real_of_num n)]
    ==> (g has_complex_derivative f x) (at x)) /\
    (!x y.
    real_le (real_sub (real_of_num m) (real_of_num 1)) x /\
    real_le x y /\
    real_le y (real_of_num n)
    ==> real_le (Re (f (Cx y))) (Re (f (Cx x)))) [49]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT STRIP_TAC),29,28,27,29,30,38;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUM_INTEGRAL_UBOUND_DECREASING),29,28,27,49;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,26;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Relating different kinds of complex limits.                               *)
(* ------------------------------------------------------------------------- *)

let LIM_INFINITY_SEQUENTIALLY_COMPLEX = Miz3_inline.prove
 (`!f l. (f --> l) at_infinity ==> ((\n. f(Cx(&n))) --> l) sequentially`,
  ("@binding:Multivariate/canal.ml:3365:4:LIM_INFINITY_SEQUENTIALLY_COMPLEX:0", {miz|!(f :real^2->real^?1683142) l.
    ((f :real^2->real^?1683142) --> l) at_infinity
    ==> ((\n. (f :real^2->real^?1683142) (Cx (real_of_num n))) --> l)
        sequentially [1]
proof
  let f be real^2->real^?1683142;
  let l be real^?1683142;
  (!e.
       real_lt (real_of_num 0) e
       ==> (?b.
                !x.
                    real_ge (vector_norm x) b
                    ==> real_lt (distance (f x,l)) e))
  ==> (!e.
           real_lt (real_of_num 0) e
           ==> (?N.
                    !n.
                        N <= n
                        ==> real_lt
                            (distance (f (Cx (real_of_num n)),l))
                            e)) [2]
  proof
    assume !e.
               real_lt (real_of_num 0) e
               ==> (?b.
                        !x.
                            real_ge (vector_norm x) b
                            ==> real_lt (distance (f x,l)) e) [3];
    !e.
    real_lt (real_of_num 0) e
    ==> (?N. !n. N <= n ==> real_lt (distance (f (Cx (real_of_num n)),l)) e) [4]
    proof
      let e be real;
      real_lt (real_of_num 0) e
      ==> (?N.
               !n.
                   N <= n
                   ==> real_lt (distance (f (Cx (real_of_num n)),l)) e) [5]
      proof
        assume real_lt (real_of_num 0) e [6];
        !B.
            (!x.
                 real_ge (vector_norm x) B
                 ==> real_lt (distance (f x,l)) e)
            ==> (?N.
                     !n.
                         N <= n
                         ==> real_lt
                             (distance (f (Cx (real_of_num n)),l))
                             e) [7]
        proof
          let B be real;
          assume !x.
                     real_ge (vector_norm x) B
                     ==> real_lt (distance (f x,l)) e [8];
          !N.
              real_le B (real_of_num N)
              ==> (!n'.
                       N <= n'
                       ==> real_lt
                           (distance (f (Cx (real_of_num n')),l))
                           e) [9]
          proof
            let N be num;
            !n'.
                N <= n'
                ==> real_le B (real_of_num N)
                ==> real_lt (distance (f (Cx (real_of_num n')),l)) e [10]
            proof
              let n' be num;
              assume N <= n' [11];
              assume real_le B (real_of_num N) [12];
              real_lt (real_of_num 0) e
              ==> real_le B (real_of_num N)
              ==> real_le (real_of_num N) (real_of_num n')
              ==> real_ge (real_abs (real_of_num n')) B [13]
                from REAL_ARITH_TAC;
              real_lt (real_of_num 0) e
              ==> real_le B (real_of_num N)
              ==> N <= n'
              ==> real_ge (real_abs (real_of_num n')) B [14]
                by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_LE]),13;
              real_ge (real_abs (real_of_num n')) B [15]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),6,12,11,14;
              real_ge (vector_norm (Cx (real_of_num n'))) B [16]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_CX]),6,12,11,15;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),6,8,12,11,16;
          qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),6,8,10;
          !n.
              real_le B (real_of_num n)
              ==> (!n'.
                       n <= n'
                       ==> real_lt
                           (distance (f (Cx (real_of_num n')),l))
                           e) [17]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "N:num")),6,8,9;
          (?n. real_le B (real_of_num n))
          ==> (?N.
                   !n.
                       N <= n
                       ==> real_lt
                           (distance (f (Cx (real_of_num n)),l))
                           e) [18]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),6,8,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (ISPEC (parse_term "B:real") REAL_ARCH_SIMPLE)),6,8,18;
        (?b.
             !x.
                 real_ge (vector_norm x) b
                 ==> real_lt (distance (f x,l)) e)
        ==> (?N.
                 !n.
                     N <= n
                     ==> real_lt (distance (f (Cx (real_of_num n)),l))
                         e) [19]
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "B:real"))),6,7;
        (real_lt (real_of_num 0) e
         ==> (?b.
                  !x.
                      real_ge (vector_norm x) b
                      ==> real_lt (distance (f x,l)) e))
        ==> (?N.
                 !n.
                     N <= n
                     ==> real_lt (distance (f (Cx (real_of_num n)),l))
                         e) [20]
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "e:real")))),3,6,20;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "e:real")),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LIM_AT_INFINITY; LIM_SEQUENTIALLY]),2;
|miz}));;

let LIM_AT_INFINITY_COMPLEX_0 = Miz3_inline.prove
 (`!f l:real^N.
        (f --> l) at_infinity <=> ((f o inv) --> l) (at(Cx(&0)))`,
  ("@binding:Multivariate/canal.ml:3378:4:LIM_AT_INFINITY_COMPLEX_0:0", {miz|!(f:real^2->real^N) l. ((f --> l) at_infinity <=> (f o inv --> l) (at (Cx (&0))))
proof
  let f be real^2->real^N;
  let l be real^N;
  now [forward]
    assume forall e.
        &0 < e
        ==> (exists b.
                 &0 < b /\ (forall x. b <= norm x ==> norm (f x - l) < e)) [hyp];
    thus forall e.
        &0 < e
        ==> (exists d.
                 &0 < d /\
                 (forall x.
                      ~(x = Cx (&0)) /\ norm x <= d
                      ==> norm (f (inv x) - l) < e))
    proof
      let e be real;
      assume &0 < e [hyp2];
      &0 < e
      ==> (exists b.
               &0 < b /\ (forall x. b <= norm x ==> norm (f x - l) < e)) [fact] by SPEC `e:real`, hyp;
      now [sufficient6]
        let b be real;
        assume &0 < b [hyp3];
        assume forall x. b <= norm x ==> norm (f x - l) < e [hyp4];
        thus exists d.
            &0 < d /\
            (forall x.
                 ~(x = Cx (&0)) /\ norm x <= d ==> norm (f (inv x) - l) < e)
        proof
          take inv b;
          now [sufficient8]
            let z be real^2;
            thus ~(z = Cx (&0)) /\ norm z <= inv b ==> norm (f (inv z) - l) < e
            proof
              assume ~(z = Cx (&0)) /\ norm z <= inv b [hyp5];
              &0 < norm z /\ norm z <= inv b [sufficient12] by ASM_REWRITE_TAC [COMPLEX_NORM_NZ], hyp5;
              inv (inv b) <= inv (norm z) [sufficient11] by MATCH_MP_TAC REAL_LE_INV2, sufficient12;
              inv (inv b) <= norm (inv z) [sufficient10] by REWRITE_TAC [COMPLEX_NORM_INV], sufficient11;
              b <= norm (inv z) [sufficient9] by GEN_REWRITE_TAC LAND_CONV [GSYM REAL_INV_INV], hyp2, hyp3, hyp5, sufficient10;
            qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp2, hyp3, hyp4, hyp5, sufficient9;
          end;
          forall x.
              ~(x = Cx (&0)) /\ norm x <= inv b ==> norm (f (inv x) - l) < e [sufficient7] by X_GEN_TAC `z:complex`, hyp2, hyp3, hyp4, sufficient8;
        qed by ASM_REWRITE_TAC [REAL_LT_INV_EQ], hyp2, hyp3, hyp4, sufficient7;
      end;
      (exists b. &0 < b /\ (forall x. b <= norm x ==> norm (f x - l) < e))
      ==> (exists d.
               &0 < d /\
               (forall x.
                    ~(x = Cx (&0)) /\ norm x <= d
                    ==> norm (f (inv x) - l) < e)) [sufficient5] by DISCH_THEN (X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC), hyp2, sufficient6;
      (&0 < e
       ==> (exists b.
                &0 < b /\ (forall x. b <= norm x ==> norm (f x - l) < e)))
      ==> (exists d.
               &0 < d /\
               (forall x.
                    ~(x = Cx (&0)) /\ norm x <= d
                    ==> norm (f (inv x) - l) < e)) [sufficient4] by ASM_REWRITE_TAC [real_ge], hyp2, sufficient5;
    qed by MATCH_MP_TAC, sufficient4, fact;
  end;
  now [backward]
    assume forall e.
        &0 < e
        ==> (exists d.
                 &0 < d /\
                 (forall x.
                      ~(x = Cx (&0)) /\ norm x <= d
                      ==> norm (f (inv x) - l) < e)) [hyp6];
    thus forall e.
        &0 < e
        ==> (exists b.
                 &0 < b /\ (forall x. b <= norm x ==> norm (f x - l) < e))
    proof
      let e be real;
      assume &0 < e [hyp7];
      &0 < e
      ==> (exists d.
               &0 < d /\
               (forall x.
                    ~(x = Cx (&0)) /\ norm x <= d
                    ==> norm (f (inv x) - l) < e)) [fact2] by SPEC `e:real`, hyp6;
      now [sufficient15]
        let b be real;
        assume &0 < b [hyp8];
        assume forall x. ~(x = Cx (&0)) /\ norm x <= b ==> norm (f (inv x) - l) < e [hyp9];
        thus exists b. &0 < b /\ (forall x. b <= norm x ==> norm (f x - l) < e)
        proof
          take inv b;
          now [sufficient17]
            let z be real^2;
            thus inv b <= norm z ==> norm (f z - l) < e
            proof
              assume inv b <= norm z [hyp10];
              ~(z = Cx (&0)) /\ norm (inv z) <= b [sufficient20]
              proof
                thus ~(z = Cx (&0))
                proof
                  &0 < norm z [sufficient24] by (TRANS_TAC REAL_LTE_TRANS `inv(b:real)` THEN ASM_REWRITE_TAC [REAL_LT_INV_EQ]), hyp7, hyp8, hyp10;
                qed by REWRITE_TAC [GSYM COMPLEX_NORM_NZ], sufficient24;
                thus norm (inv z) <= b
                proof
                  &0 < inv b /\ inv b <= norm z [sufficient23] by ASM_REWRITE_TAC [REAL_LT_INV_EQ], hyp8, hyp10;
                  inv (norm z) <= inv (inv b) [sufficient22] by MATCH_MP_TAC REAL_LE_INV2, sufficient23;
                  norm (inv z) <= inv (inv b) [sufficient21] by REWRITE_TAC [COMPLEX_NORM_INV], sufficient22;
                qed by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV], hyp7, hyp8, hyp10, sufficient21;
              end;
              ~(inv z = Cx (&0)) /\ norm (inv z) <= b [sufficient19] by ASM_REWRITE_TAC [COMPLEX_INV_EQ_0], hyp7, hyp8, hyp10, sufficient20;
              norm (f (inv (inv z)) - l) < e [sufficient18] by FIRST_X_ASSUM MATCH_MP_TAC, hyp7, hyp8, hyp9, hyp10, sufficient19;
            qed by SUBST1_TAC (SYM (SPEC `z:complex` COMPLEX_INV_INV)), hyp7, hyp8, hyp9, hyp10, sufficient18;
          end;
          forall x. inv b <= norm x ==> norm (f x - l) < e [sufficient16] by X_GEN_TAC `z:complex`, hyp7, hyp8, hyp9, sufficient17;
        qed by ASM_REWRITE_TAC [REAL_LT_INV_EQ], hyp7, hyp8, hyp9, sufficient16;
      end;
      (exists d.
           &0 < d /\
           (forall x.
                ~(x = Cx (&0)) /\ norm x <= d ==> norm (f (inv x) - l) < e))
      ==> (exists b.
               &0 < b /\ (forall x. b <= norm x ==> norm (f x - l) < e)) [sufficient14] by DISCH_THEN (X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC), hyp7, sufficient15;
      (&0 < e
       ==> (exists d.
                &0 < d /\
                (forall x.
                     ~(x = Cx (&0)) /\ norm x <= d
                     ==> norm (f (inv x) - l) < e)))
      ==> (exists b.
               &0 < b /\ (forall x. b <= norm x ==> norm (f x - l) < e)) [sufficient13] by ASM_REWRITE_TAC [real_ge], hyp7, sufficient14;
    qed by MATCH_MP_TAC, sufficient13, fact2;
  end;
  (forall e.
       &0 < e
       ==> (exists b.
                &0 < b /\ (forall x. b <= norm x ==> norm (f x - l) < e))) <=>
  (forall e.
       &0 < e
       ==> (exists d.
                &0 < d /\
                (forall x.
                     ~(x = Cx (&0)) /\ norm x <= d
                     ==> norm (f (inv x) - l) < e))) [sufficient3] by EQ_TAC, forward, backward;
  (forall e.
       &0 < e
       ==> (exists b.
                &0 < b /\ (forall x. b <= norm x ==> dist (f x,l) < e))) <=>
  (forall e.
       &0 < e
       ==> (exists d.
                &0 < d /\
                (forall x.
                     ~(x = Cx (&0)) /\ dist (x,Cx (&0)) <= d
                     ==> dist (f (inv x),l) < e))) [sufficient2] by REWRITE_TAC [dist; COMPLEX_SUB_RZERO], sufficient3;
  (forall e.
       &0 < e
       ==> (exists b.
                &0 < b /\ (forall x. norm x >= b ==> dist (f x,l) < e))) <=>
  (forall e.
       &0 < e
       ==> (exists d.
                &0 < d /\
                (forall x.
                     &0 < dist (x,Cx (&0)) /\ dist (x,Cx (&0)) <= d
                     ==> dist (f (inv x),l) < e))) [sufficient] by REWRITE_TAC [GSYM DIST_NZ; real_ge], sufficient2;
qed by REWRITE_TAC [LIM_AT_LE; LIM_AT_INFINITY_POS; o_DEF], sufficient;
|miz}));;

let LIM_ZERO_INFINITY_COMPLEX = Miz3_inline.prove
 (`!f l:real^N.
     ((\x. f(Cx(&1) / x)) --> l) (at (Cx(&0))) ==> (f --> l) at_infinity`,
  ("@binding:Multivariate/canal.ml:3402:4:LIM_ZERO_INFINITY_COMPLEX:0", {miz|!(f:real^2->real^N) l. (((\x. f (Cx (&1) / x)) --> l) (at (Cx (&0))) ==> (f --> l) at_infinity) by REWRITE_TAC [LIM_AT_INFINITY_COMPLEX_0; o_DEF; complex_div; COMPLEX_MUL_LID];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Transforming complex limits to real ones.                                 *)
(* ------------------------------------------------------------------------- *)

let LIM_COMPLEX_REAL = Miz3_inline.prove
 (`!f g l m.
         eventually (\n. Re(g n) = f n) sequentially /\
         Re m = l /\
         (g --> m) sequentially
         ==> !e. &0 < e ==> ?N. !n. N <= n ==> abs(f n - l) < e`,
  ("@binding:Multivariate/canal.ml:3412:4:LIM_COMPLEX_REAL:0", {miz|forall f g l m.
    eventually (\n. Re (g n) = f n) sequentially /\
    Re m = l /\
    (g --> m) sequentially
    ==> (forall e.
             &0 < e
             ==> (exists N. forall n. N <= n ==> abs (f n - l) < e))
proof
  let f be num->real;
  let g be num->real^2;
  let l be real;
  let m be real^2;
  now [sufficient2]
    let N1 be num;
    assume forall n. N1 <= n ==> Re (g n) = f n [hyp];
    assume forall e. &0 < e ==> (exists N. forall n. N <= n ==> dist (g n,m) < e) [hyp2];
    thus forall e.
        &0 < e ==> (exists N. forall n. N <= n ==> abs (f n - Re m) < e)
    proof
      let e be real;
      assume &0 < e [hyp3];
      &0 < e ==> (exists N. forall n. N <= n ==> dist (g n,m) < e) [fact] by SPEC `e:real`, hyp2;
      (exists N. forall n. N <= n ==> norm (g n - m) < e)
      ==> (exists N. forall n. N <= n ==> abs (f n - Re m) < e) [sufficient4]
      proof
        assume exists N. forall n. N <= n ==> norm (g n - m) < e [given];
        consider N0 such that forall n. N0 <= n ==> norm (g n - m) < e [given_fact] by MESON_TAC, given;
        take N0 + N1;
        let n be num;
        now [sufficient5]
          assume N0 <= n [hyp4];
          assume N1 <= n [hyp5];
          thus abs (f n - Re m) < e
          proof
            N1 <= n ==> Re (g n) = f n [fact2] by SPEC `n:num`, hyp;
            abs (Re (g n - m)) <= norm (g n - m) [sufficient11] by REWRITE_TAC [COMPLEX_NORM_GE_RE_IM];
            norm (g n - m) < e ==> abs (Re (g n - m)) < e [sufficient10] by MATCH_MP_TAC (REAL_ARITH `x <= y ==> y < e ==> x < e`), sufficient11;
            norm (g n - m) < e ==> abs (Re (g n) - Re m) < e [sufficient9] by REWRITE_TAC [GSYM RE_SUB], sufficient10;
            Re (g n) = f n ==> norm (g n - m) < e ==> abs (f n - Re m) < e [sufficient8] by DISCH_THEN ((o) SUBST1_TAC SYM), hyp3, hyp4, hyp5, sufficient9;
            (N1 <= n ==> Re (g n) = f n)
            ==> (N0 <= n ==> norm (g n - m) < e)
            ==> abs (f n - Re m) < e [sufficient7] by ASM_REWRITE_TAC [], hyp3, hyp4, hyp5, sufficient8;
            (N0 <= n ==> norm (g n - m) < e) ==> abs (f n - Re m) < e [sufficient6] by MATCH_MP_TAC, sufficient7, fact2;
          qed by UNDISCH_THEN `!n. N0 <= n ==> norm ((g:num->complex) n - m) < e`
            ((o) MP_TAC (SPEC `n:num`)), hyp, hyp3, given_fact, hyp4, hyp5, sufficient6;
        end;
      qed by DISCH_THEN
        ((o) STRIP_ASSUME_TAC
           (MATCH_MP
              (ARITH_RULE `N0 + N1:num <= n ==> N0 <= n /\ N1 <= n`))), hyp, hyp3, given_fact, sufficient5;
      (&0 < e ==> (exists N. forall n. N <= n ==> dist (g n,m) < e))
      ==> (exists N. forall n. N <= n ==> abs (f n - Re m) < e) [sufficient3] by ASM_REWRITE_TAC [dist], hyp, hyp3, sufficient4;
    qed by MATCH_MP_TAC, sufficient3, fact;
  end;
  (exists N. forall n. N <= n ==> Re (g n) = f n) /\
  Re m = l /\
  (forall e.
       &0 < e ==> (exists N. forall n. N <= n ==> dist (g n,m) < e))
  ==> (forall e.
           &0 < e ==> (exists N. forall n. N <= n ==> abs (f n - l) < e)) [sufficient] by DISCH_THEN
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `N1:num`)
       (CONJUNCTS_THEN2 ((o) SUBST1_TAC SYM) ASSUME_TAC)), sufficient2;
qed by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY; LIM_SEQUENTIALLY], sufficient;
|miz}));;

let LIM_COMPLEX_REAL_0 = Miz3_inline.prove
 (`!f g. eventually (\n. Re(g n) = f n) sequentially /\
         (g --> Cx(&0)) sequentially
         ==> !e. &0 < e ==> ?N. !n. N <= n ==> abs(f n) < e`,
  ("@binding:Multivariate/canal.ml:3434:4:LIM_COMPLEX_REAL_0:0", {miz|forall f g.
    eventually (\n. Re (g n) = f n) sequentially /\
    (g --> Cx (&0)) sequentially
    ==> (forall e.
             &0 < e ==> (exists N. forall n. N <= n ==> abs (f n) < e))
proof
  now [sufficient2]
    let g be num->real^2;
    let f be num->real;
    thus (forall l m.
         eventually (\n. Re (g n) = f n) sequentially /\
         Re m = l /\
         (g --> m) sequentially
         ==> (forall e.
                  &0 < e
                  ==> (exists N. forall n. N <= n ==> abs (f n - l) < e)))
    ==> eventually (\n. Re (g n) = f n) sequentially /\
        (g --> Cx (&0)) sequentially
    ==> (forall e.
             &0 < e ==> (exists N. forall n. N <= n ==> abs (f n) < e)) by (DISCH_THEN ((o) MP_TAC (SPECL [`&0`; `Cx(&0)`])) THEN REWRITE_TAC [RE_CX; REAL_SUB_RZERO]);
  end;
  (forall f g l m.
       eventually (\n. Re (g n) = f n) sequentially /\
       Re m = l /\
       (g --> m) sequentially
       ==> (forall e.
                &0 < e
                ==> (exists N. forall n. N <= n ==> abs (f n - l) < e)))
  ==> (forall f g.
           eventually (\n. Re (g n) = f n) sequentially /\
           (g --> Cx (&0)) sequentially
           ==> (forall e.
                    &0 < e
                    ==> (exists N. forall n. N <= n ==> abs (f n) < e))) [sufficient] by REPLICATE_TAC 2 (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient2;
qed by MP_TAC LIM_COMPLEX_REAL, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Uniform convergence of power series in a "Stolz angle".                   *)
(* ------------------------------------------------------------------------- *)

let POWER_SERIES_UNIFORM_CONVERGENCE_STOLZ_1 = Miz3_inline.prove
 (`!M a s e.
        summable s a /\ &0 < M /\ &0 < e
        ==> eventually
             (\n. !z. norm(Cx(&1) - z) <= M * (&1 - norm z)
                      ==> norm(vsum (s INTER (0..n)) (\i. a i * z pow i) -
                               infsum s (\i. a i * z pow i)) < e)
             sequentially`,
  ("@binding:Multivariate/canal.ml:3447:4:POWER_SERIES_UNIFORM_CONVERGENCE_STOLZ_1:0", {miz|!M a s e.
    summable s a /\
    real_lt (real_of_num 0) M /\
    real_lt (real_of_num 0) e
    ==> eventually
        (\n.
             !z.
                 real_le
                 (vector_norm (vector_sub (Cx (real_of_num 1)) z))
                 (real_mul M
                 (real_sub (real_of_num 1) (vector_norm z)))
                 ==> real_lt
                     (vector_norm
                     (vector_sub
                      (vsum (s INTER (0..n))
                      (\i. complex_mul (a i) (complex_pow z i)))
                     (infsum s
                     (\i. complex_mul (a i) (complex_pow z i)))))
                     e)
        sequentially [1]
proof
  !M e a.
      real_lt (real_of_num 0) e
      ==> real_lt (real_of_num 0) M
      ==> summable (:num) a
      ==> eventually
          (\n.
               !z.
                   real_le
                   (vector_norm (vector_sub (Cx (real_of_num 1)) z))
                   (real_mul M
                   (real_sub (real_of_num 1) (vector_norm z)))
                   ==> real_lt
                       (vector_norm
                       (vector_sub
                        (vsum (0..n)
                        (\i. complex_mul (a i) (complex_pow z i)))
                       (infsum (:num)
                       (\i. complex_mul (a i) (complex_pow z i)))))
                       e)
          sequentially [2]
  proof
    let M e be real;
    let a be num->real^2;
    assume real_lt (real_of_num 0) e [3];
    assume real_lt (real_of_num 0) M [4];
    assume summable (:num) a [5];
    (a sums infsum (:num) a) (:num)
    ==> ((\n. vsum (0..n) a) --> infsum (:num) a) sequentially [6]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [sums; INTER_UNIV]),4;
    ((\n. vsum (0..n) a) --> infsum (:num) a) sequentially [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM SUMS_INFSUM]))),5,4,6;
    !e.
    real_lt (real_of_num 0) e
    ==> eventually
    (\n.
       real_lt
       (vector_norm
       (vector_sub
        (vsum (0..n)
        (\i. complex_mul (a i) (complex_pow (Cx (real_of_num 1)) i)))
       (infsum (:num)
       (\i. complex_mul (a i) (complex_pow (Cx (real_of_num 1)) i)))))
       e)
    sequentially [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [GSYM tendsto; COMPLEX_POW_ONE; COMPLEX_MUL_RID; GSYM dist; ETA_AX]),5,4,7;
    real_lt (real_of_num 0) e
    ==> eventually
    (\n.
    real_lt
    (vector_norm
    (vector_sub
    (vsum (0..n)
    (\i. complex_mul (a i) (complex_pow (Cx (real_of_num 1)) i)))
    (infsum (:num)
    (\i. complex_mul (a i) (complex_pow (Cx (real_of_num 1)) i)))))
    e)
    sequentially [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "e:real"), (parse_term "e:real"))),5,4,8;
    eventually
    (\n.
    real_lt
    (vector_norm
    (vector_sub
    (vsum (0..n)
    (\i. complex_mul (a i) (complex_pow (Cx (real_of_num 1)) i)))
    (infsum (:num)
    (\i. complex_mul (a i) (complex_pow (Cx (real_of_num 1)) i)))))
    e)
    sequentially [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "&0 < e")),5,4,3,9;
    eventually
    (\n.
    real_le
    (vector_norm (vector_sub (Cx (real_of_num 1)) (Cx (real_of_num 1))))
    (real_mul M
    (real_sub (real_of_num 1) (vector_norm (Cx (real_of_num 1)))))
    ==> real_lt
    (vector_norm
    (vector_sub
    (vsum (0..n)
    (\i. complex_mul (a i) (complex_pow (Cx (real_of_num 1)) i)))
    (infsum (:num)
    (\i. complex_mul (a i) (complex_pow (Cx (real_of_num 1)) i)))))
    e)
    sequentially [11] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [COMPLEX_NORM_CX;
  REAL_ABS_NUM;
  COMPLEX_SUB_REFL;
  REAL_SUB_REFL;
  REAL_MUL_RZERO;
  REAL_LE_REFL]),5,4,3,10;
    !e.
    real_lt (real_of_num 0) e
    ==> (?N.
       !m n z.
           N <= m /\
           N <= n /\
           ~(z = Cx (real_of_num 1)) /\
           real_le (distance (Cx (real_of_num 1),z))
           (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
           ==> real_lt
               (distance
               (vsum (0..m) (\i. complex_mul (a i) (complex_pow z i)),
                vsum (0..n) (\i. complex_mul (a i) (complex_pow z i))))
               e) [12]
    proof
      let e be real;
      real_lt (real_of_num 0) e
      ==> (?N.
               !m n z.
                   N <= m /\
                   N <= n /\
                   ~(z = Cx (real_of_num 1)) /\
                   real_le (distance (Cx (real_of_num 1),z))
                   (real_mul M
                   (real_sub (real_of_num 1) (vector_norm z)))
                   ==> real_lt
                       (distance
                       (vsum (0..m)
                        (\i. complex_mul (a i) (complex_pow z i)),
                        vsum (0..n)
                        (\i. complex_mul (a i) (complex_pow z i))))
                       e) [13]
      proof
        assume real_lt (real_of_num 0) e [14];
        !m n f.
            m <= n
            ==> (distance :real^2#real^2->real)
                (vsum (0..m) f,vsum (0..n) f) =
                vector_norm (vsum (m + 1..n) f) [15]
        proof
          let m n be num;
          let f be num->real^2;
          assume m <= n [16];
          0 <= m + 1 /\ m <= n [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),4,14,16;
          vector_add (vsum (0..m) f) (vsum (m + 1..n) f) =
          vsum (0..n) f [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC VSUM_COMBINE_R),4,14,16,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (NORM_ARITH (parse_term "a + c = b ==> dist(a,b) = norm c"))),4,14,16,18;
        !f m n.
            m <= n
            ==> (distance :real^2#real^2->real)
                (vsum (0..m) f,vsum (0..n) f) =
                vector_norm (vsum (m + 1..n) f) [19]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),4,14,15;
        !N.
            (!m n.
                 N <= m /\ N <= n /\ m <= n
                 ==> real_lt (vector_norm (vsum (m + 1..n) a))
                     (real_min (real_div e (real_of_num 2))
                     (real_div (real_div e (real_of_num 2)) M)))
            ==> (!z.
                     ~(z = Cx (real_of_num 1)) /\
                     real_le (distance (Cx (real_of_num 1),z))
                     (real_mul M
                     (real_sub (real_of_num 1) (vector_norm z)))
                     ==> (!m n.
                              N <= m /\ N <= n /\ m <= n
                              ==> real_lt
                                  (vector_norm
                                  (vsum (m + 1..n)
                                  (\i.
                                       complex_mul (a i)
                                       (complex_pow z i))))
                                  e)) [20]
        proof
          let N be num;
          (!m n.
               N <= m /\ N <= n /\ m <= n
               ==> real_lt (vector_norm (vsum (m + 1..n) a))
                   (real_div e (real_of_num 2)) /\
                   real_lt (vector_norm (vsum (m + 1..n) a))
                   (real_div (real_div e (real_of_num 2)) M))
          ==> (!z.
                   ~(z = Cx (real_of_num 1)) /\
                   real_le (distance (Cx (real_of_num 1),z))
                   (real_mul M
                   (real_sub (real_of_num 1) (vector_norm z)))
                   ==> (!m n.
                            N <= m /\ N <= n /\ m <= n
                            ==> real_lt
                                (vector_norm
                                (vsum (m + 1..n)
                                (\i.
                                     complex_mul (a i)
                                     (complex_pow z i))))
                                e)) [21]
          proof
            assume !m n.
                       N <= m /\ N <= n /\ m <= n
                       ==> real_lt (vector_norm (vsum (m + 1..n) a))
                           (real_div e (real_of_num 2)) /\
                           real_lt (vector_norm (vsum (m + 1..n) a))
                           (real_div (real_div e (real_of_num 2)) M) [22];
            !z.
                ~(z = Cx (real_of_num 1)) /\
                real_le (distance (Cx (real_of_num 1),z))
                (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
                ==> (!m n.
                         N <= m /\ N <= n /\ m <= n
                         ==> real_lt
                             (vector_norm
                             (vsum (m + 1..n)
                             (\i. complex_mul (a i) (complex_pow z i))))
                             e) [23]
            proof
              let z be real^2;
              real_le (vector_norm (vector_sub (Cx (real_of_num 1)) z))
              (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
              ==> ~(z = Cx (real_of_num 1))
              ==> (!m n.
                       N <= m /\ N <= n /\ m <= n
                       ==> real_lt
                           (vector_norm
                           (vsum (m + 1..n)
                           (\i. complex_mul (a i) (complex_pow z i))))
                           e) [24]
              proof
                assume real_le
                       (vector_norm
                       (vector_sub (Cx (real_of_num 1)) z))
                       (real_mul M
                       (real_sub (real_of_num 1) (vector_norm z))) [25];
                assume ~(z = Cx (real_of_num 1)) [26];
                ~real_lt (vector_norm z) (real_of_num 1)
                ==> z = Cx (real_of_num 1) [27]
                proof
                  assume ~real_lt (vector_norm z) (real_of_num 1) [28];
                  real_le (real_of_num 0) M /\
                  real_le (real_of_num 0)
                  (real_sub (vector_norm z) (real_of_num 1)) [29]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REAL_ARITH_TAC),4,14,22,28;
                  real_le (real_of_num 0)
                  (real_mul M
                  (real_sub (vector_norm z) (real_of_num 1))) [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL),4,14,22,28,29;
                  real_le (real_of_num 0)
                  (real_neg
                  (real_mul M
                  (real_sub (real_of_num 1) (vector_norm z)))) [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_MUL_RNEG; REAL_NEG_SUB]),4,14,22,28,30;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (NORM_ARITH (parse_term "norm(a - b) <= M ==> &0 <= --M ==> b = a"))))),4,14,22,25,28,31;
                ~real_lt (vector_norm z) (real_of_num 1)
                ==> ~ ~(z = Cx (real_of_num 1)) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NORM_POS_LT; VECTOR_SUB_EQ]),4,14,22,25,27;
                ~(z = Cx (real_of_num 1))
                ==> real_lt (vector_norm z) (real_of_num 1) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),4,14,22,25,32;
                real_lt (vector_norm z) (real_of_num 1) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(z = Cx(&1))")),4,14,22,26,25,33;
                real_lt (vector_norm z) (real_of_num 1)
                ==> (!m n.
                         N <= m /\ N <= n /\ m <= n
                         ==> real_lt
                             (vector_norm
                             (vsum (m + 1..n)
                             (\i. complex_mul (a i) (complex_pow z i))))
                             e) [35]
                proof
                  assume real_lt (vector_norm z) (real_of_num 1) [36];
                  !m n.
                      N <= m /\ N <= n /\ m <= n
                      ==> real_lt
                          (vector_norm
                          (vsum (m + 1..n)
                          (\i. complex_mul (a i) (complex_pow z i))))
                          e [37]
                  proof
                    let m n be num;
                    m <= n
                    ==> N <= n
                    ==> N <= m
                    ==> real_lt
                        (vector_norm
                        (vsum (m + 1..n)
                        (\i. complex_mul (a i) (complex_pow z i))))
                        e [38]
                    proof
                      assume m <= n [39];
                      assume N <= n [40];
                      assume N <= m [41];
                      m + 1 < n
                      ==> real_lt
                          (vector_norm
                          (vsum (m + 1..n)
                          (\i. complex_mul (a i) (complex_pow z i))))
                          e [42]
                      proof
                        assume m + 1 < n [43];
                        !p.
                            m + 1 <= p /\ p <= n - 1
                            ==> real_le
                                (vector_norm
                                (complex_mul (vsum (m + 1..p) a)
                                (complex_pow z p)))
                                (real_mul
                                 (real_div (real_div e (real_of_num 2))
                                 M)
                                (real_pow (vector_norm z) p)) [44]
                        proof
                          let p be num;
                          p <= n - 1
                          ==> m + 1 <= p
                          ==> real_le
                              (vector_norm
                              (complex_mul (vsum (m + 1..p) a)
                              (complex_pow z p)))
                              (real_mul
                               (real_div (real_div e (real_of_num 2))
                               M)
                              (real_pow (vector_norm z) p)) [45]
                          proof
                            assume p <= n - 1 [46];
                            assume m + 1 <= p [47];
                            N <= m /\ N <= p /\ m <= p [48]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,14,26,25,36,41,40,39,43,47,46;
                            real_lt (vector_norm (vsum (m + 1..p) a))
                            (real_div e (real_of_num 2)) /\
                            real_lt (vector_norm (vsum (m + 1..p) a))
                            (real_div (real_div e (real_of_num 2)) M) [49]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,14,22,26,25,36,41,40,39,43,47,46,48;
                            real_le (vector_norm (vsum (m + 1..p) a))
                            (real_div (real_div e (real_of_num 2)) M) [50]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "x < e / &2 /\\ x < e / &2 / M ==> x <= e / &2 / M"))),4,14,22,26,25,36,41,40,39,43,47,46,49;
                            real_le (vector_norm (vsum (m + 1..p) a))
                            (real_div (real_div e (real_of_num 2)) M) /\
                            real_le (real_of_num 0)
                            (real_pow (vector_norm z) p) [51]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_POW_LE; NORM_POS_LE]),4,14,22,26,25,36,41,40,39,43,47,46,50;
                            real_le
                            (real_mul (vector_norm (vsum (m + 1..p) a))
                            (real_pow (vector_norm z) p))
                            (real_mul
                             (real_div (real_div e (real_of_num 2)) M)
                            (real_pow (vector_norm z) p)) [52]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RMUL),4,14,22,26,25,36,41,40,39,43,47,46,51;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [COMPLEX_NORM_MUL; COMPLEX_NORM_POW]),4,14,22,26,25,36,41,40,39,43,47,46,52;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,14,22,26,25,36,41,40,39,43,45;
                        !x.
                            m + 1 <= x /\ x <= n - 1
                            ==> real_le
                                (vector_norm
                                (complex_mul (vsum (m + 1..x) a)
                                (complex_pow z x)))
                                (real_mul
                                 (real_div (real_div e (real_of_num 2))
                                 M)
                                (real_pow (vector_norm z) x)) [53]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "p:num")),4,14,22,26,25,36,41,40,39,43,44;
                        FINITE (m + 1..n - 1) /\
                        (!x.
                             x IN m + 1..n - 1
                             ==> real_le
                                 (vector_norm
                                 ((\i.
                                       complex_mul (vsum (m + 1..i) a)
                                       (complex_pow z i))
                                 x))
                                 ((\i.
                                       real_mul
                                       (real_div
                                        (real_div e (real_of_num 2))
                                       M)
                                       (real_pow (vector_norm z) i))
                                 x)) [54]
                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG])),4,14,22,26,25,36,41,40,39,43,53;
                        real_le
                        (vector_norm
                        (vsum (m + 1..n - 1)
                        (\i.
                             complex_mul (vsum (m + 1..i) a)
                             (complex_pow z i))))
                        (sum (m + 1..n - 1)
                        (\i.
                             real_mul
                             (real_div (real_div e (real_of_num 2)) M)
                             (real_pow (vector_norm z) i))) [55]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC VSUM_NORM_LE),4,14,22,26,25,36,41,40,39,43,54;
                        real_le (real_of_num 0)
                        (vector_norm
                        (vector_sub (Cx (real_of_num 1)) z)) /\
                        real_le
                        (vector_norm
                        (vector_sub (Cx (real_of_num 1)) z))
                        (real_mul M
                        (real_sub (real_of_num 1) (vector_norm z))) /\
                        real_le (real_of_num 0)
                        (vector_norm
                        (vsum (m + 1..n - 1)
                        (\i.
                             complex_mul (vsum (m + 1..i) a)
                             (complex_pow z i)))) /\
                        real_le
                        (vector_norm
                        (vsum (m + 1..n - 1)
                        (\i.
                             complex_mul (vsum (m + 1..i) a)
                             (complex_pow z i))))
                        (sum (m + 1..n - 1)
                        (\i.
                             real_mul
                             (real_div (real_div e (real_of_num 2)) M)
                             (real_pow (vector_norm z) i))) [56]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NORM_POS_LE]),4,14,22,26,25,36,41,40,39,43,55;
                        real_le
                        (real_mul
                         (vector_norm
                         (vector_sub (Cx (real_of_num 1)) z))
                        (vector_norm
                        (vsum (m + 1..n - 1)
                        (\i.
                             complex_mul (vsum (m + 1..i) a)
                             (complex_pow z i)))))
                        (real_mul
                         (real_mul M
                         (real_sub (real_of_num 1) (vector_norm z)))
                        (sum (m + 1..n - 1)
                        (\i.
                             real_mul
                             (real_div (real_div e (real_of_num 2)) M)
                             (real_pow (vector_norm z) i)))) [57]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),4,14,22,26,25,36,41,40,39,43,56;
                        n - 1 < m + 1
                        ==> real_lt (real_of_num 0)
                            (real_div (real_of_num 1)
                            (real_sub (real_of_num 1) (vector_norm z))) [58]
                        proof
                          assume n - 1 < m + 1 [59];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,14,22,26,25,36,41,40,39,43,59;
                        ~(n - 1 < m + 1)
                        ==> real_lt
                            (if vector_norm z = (real_of_num 1)
                             then (real_of_num ((n - 1 + 1) - (m + 1)))
                             else real_div
                                  (real_sub
                                   (real_pow (vector_norm z) (m + 1))
                                  (real_pow (vector_norm z)
                                  (SUC (n - 1))))
                                  (real_sub (real_of_num 1)
                                  (vector_norm z)))
                            (real_div (real_of_num 1)
                            (real_sub (real_of_num 1) (vector_norm z))) [60]
                        proof
                          assume ~(n - 1 < m + 1) [61];
                          vector_norm z = (real_of_num 1)
                          ==> real_lt
                              (real_of_num ((n - 1 + 1) - (m + 1)))
                              (real_div (real_of_num 1)
                              (real_sub (real_of_num 1)
                              (vector_norm z))) [62]
                          proof
                            assume vector_norm z = (real_of_num 1) [63];
                            real_le
                            (vector_norm
                            (vector_sub (Cx (real_of_num 1)) z))
                            (real_of_num 0)
                            ==> real_lt
                                (real_of_num ((n - 1 + 1) - (m + 1)))
                                (real_div (real_of_num 1)
                                (real_of_num 0)) [64]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC
  [NORM_ARITH (parse_term "norm(x - y:complex) <= &0 <=> x = y")]),4,14,22,26,36,41,40,39,43,61,63;
                            real_le
                            (vector_norm
                            (vector_sub (Cx (real_of_num 1)) z))
                            (real_mul M
                            (real_sub (real_of_num 1) (vector_norm z)))
                            ==> real_lt
                                (real_of_num ((n - 1 + 1) - (m + 1)))
                                (real_div (real_of_num 1)
                                (real_sub (real_of_num 1)
                                (vector_norm z))) [65]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_SUB_REFL; REAL_MUL_RZERO]),4,14,22,26,36,41,40,39,43,61,63,64;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "norm(Cx(&1) - z) <= M * (&1 - norm z)")),4,14,22,26,25,36,41,40,39,43,61,63,65;
                          ~(vector_norm z = (real_of_num 1))
                          ==> real_lt
                              (real_div
                               (real_sub
                                (real_pow (vector_norm z) (m + 1))
                               (real_pow (vector_norm z) (SUC (n - 1))))
                              (real_sub (real_of_num 1)
                              (vector_norm z)))
                              (real_div (real_of_num 1)
                              (real_sub (real_of_num 1)
                              (vector_norm z))) [66]
                          proof
                            assume ~(vector_norm z = (real_of_num 1)) [67];
                            ~(m + 1 = 0) [68]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),4,14,22,26,25,36,41,40,39,43,61,67;
                            ~(m + 1 = 0) /\
                            real_le (real_of_num 0) (vector_norm z) /\
                            real_lt (vector_norm z) (real_of_num 1) [69]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NORM_POS_LE]),4,14,22,26,25,36,41,40,39,43,61,67,68;
                            real_lt (real_pow (vector_norm z) (m + 1))
                            (real_of_num 1) [70]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_1_LT),4,14,22,26,25,36,41,40,39,43,61,67,69;
                            real_le (real_of_num 0)
                            (real_pow (vector_norm z) (SUC (n - 1))) /\
                            real_lt (real_pow (vector_norm z) (m + 1))
                            (real_of_num 1) [71]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_POW_LE; NORM_POS_LE]),4,14,22,26,25,36,41,40,39,43,61,67,70;
                            real_lt
                            (real_sub
                             (real_pow (vector_norm z) (m + 1))
                            (real_pow (vector_norm z) (SUC (n - 1))))
                            (real_of_num 1) [72]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= y /\\ x < &1 ==> x - y < &1"))),4,14,22,26,25,36,41,40,39,43,61,67,71;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_DIV2_EQ; REAL_SUB_LT]),4,14,22,26,25,36,41,40,39,43,61,67,72;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),4,14,22,26,25,36,41,40,39,43,61,62,66;
                        real_lt
                        (if n - 1 < m + 1
                         then (real_of_num 0)
                         else if vector_norm z = (real_of_num 1)
                              then (real_of_num ((n - 1 + 1) - (m + 1)))
                              else real_div
                                   (real_sub
                                    (real_pow (vector_norm z) (m + 1))
                                   (real_pow (vector_norm z)
                                   (SUC (n - 1))))
                                   (real_sub (real_of_num 1)
                                   (vector_norm z)))
                        (real_div (real_of_num 1)
                        (real_sub (real_of_num 1) (vector_norm z))) [73]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),4,14,22,26,25,36,41,40,39,43,58,60;
                        real_lt
                        (sum (m + 1..n - 1)
                        (\i. real_pow (vector_norm z) i))
                        (real_div (real_of_num 1)
                        (real_sub (real_of_num 1) (vector_norm z))) [74]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUM_GP]),4,14,22,26,25,36,41,40,39,43,73;
                        real_lt
                        (real_mul
                         (sum (m + 1..n - 1)
                         (\i. real_pow (vector_norm z) i))
                        (real_sub (real_of_num 1) (vector_norm z)))
                        (real_of_num 1) [75]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM REAL_LT_RDIV_EQ; REAL_SUB_LT]),4,14,22,26,25,36,41,40,39,43,74;
                        real_lt
                        (real_mul (real_div M M)
                        (real_mul
                         (sum (m + 1..n - 1)
                         (\i. real_pow (vector_norm z) i))
                        (real_sub (real_of_num 1) (vector_norm z))))
                        (real_of_num 1) [76]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_DIV_REFL; REAL_LT_IMP_NZ; REAL_MUL_LID]),4,14,22,26,25,36,41,40,39,43,75;
                        real_lt
                        (real_mul e
                        (real_mul (real_div M M)
                        (real_mul
                         (sum (m + 1..n - 1)
                         (\i. real_pow (vector_norm z) i))
                        (real_sub (real_of_num 1) (vector_norm z)))))
                        (real_mul e (real_of_num 1)) [77]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_LMUL_EQ]),4,14,22,26,25,36,41,40,39,43,76;
                        real_lt
                        (real_mul
                         (real_mul M
                         (real_sub (real_of_num 1) (vector_norm z)))
                        (real_mul
                         (real_div (real_div e (real_of_num 2)) M)
                        (sum (m + 1..n - 1)
                        (\i. real_pow (vector_norm z) i))))
                        (real_div e (real_of_num 2)) [78]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(M * z1) * e / &2 / M * s < e / &2 <=>\n            e * (M / M) * s * z1 < e * &1")]),4,14,22,26,25,36,41,40,39,43,77;
                        real_lt
                        (real_mul
                         (real_mul M
                         (real_sub (real_of_num 1) (vector_norm z)))
                        (sum (m + 1..n - 1)
                        (\i.
                             real_mul
                             (real_div (real_div e (real_of_num 2)) M)
                             (real_pow (vector_norm z) i))))
                        (real_div e (real_of_num 2)) [79]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUM_LMUL]),4,14,22,26,25,36,41,40,39,43,78;
                        real_le
                        (real_mul
                         (vector_norm
                         (vector_sub (Cx (real_of_num 1)) z))
                        (vector_norm
                        (vsum (m + 1..n - 1)
                        (\i.
                             complex_mul (vsum (m + 1..i) a)
                             (complex_pow z i)))))
                        (real_mul
                         (real_mul M
                         (real_sub (real_of_num 1) (vector_norm z)))
                        (sum (m + 1..n - 1)
                        (\i.
                             real_mul
                             (real_div (real_div e (real_of_num 2)) M)
                             (real_pow (vector_norm z) i)))) /\
                        real_lt
                        (real_mul
                         (real_mul M
                         (real_sub (real_of_num 1) (vector_norm z)))
                        (sum (m + 1..n - 1)
                        (\i.
                             real_mul
                             (real_div (real_div e (real_of_num 2)) M)
                             (real_pow (vector_norm z) i))))
                        (real_div e (real_of_num 2)) [80]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,14,22,26,25,36,41,40,39,43,57,79;
                        ?y.
                            real_le
                            (real_mul
                             (vector_norm
                             (vector_sub (Cx (real_of_num 1)) z))
                            (vector_norm
                            (vsum (m + 1..n - 1)
                            (\i.
                                 complex_mul (vsum (m + 1..i) a)
                                 (complex_pow z i)))))
                            y /\
                            real_lt y (real_div e (real_of_num 2)) [81]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(M * (&1 - norm(z:complex))) *\n                    sum (m+1..n-1) (\\i. e / &2 / M * norm(z) pow i)")),4,14,22,26,25,36,41,40,39,43,80;
                        real_lt
                        (real_mul
                         (vector_norm
                         (vector_sub (Cx (real_of_num 1)) z))
                        (vector_norm
                        (vsum (m + 1..n - 1)
                        (\i.
                             complex_mul (vsum (m + 1..i) a)
                             (complex_pow z i)))))
                        (real_div e (real_of_num 2)) [82]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),4,14,22,26,25,36,41,40,39,43,81;
                        N <= m /\ N <= n /\ m <= n [83]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,14,26,25,36,41,40,39,43;
                        real_lt (vector_norm (vsum (m + 1..n) a))
                        (real_div e (real_of_num 2)) /\
                        real_lt (vector_norm (vsum (m + 1..n) a))
                        (real_div (real_div e (real_of_num 2)) M) [84]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,14,22,26,25,36,41,40,39,43,83;
                        real_lt (vector_norm (vsum (m + 1..n) a))
                        (real_div e (real_of_num 2)) [85]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "x < e / &2 /\\ x < e / &2 / M ==> x < e / &2"))),4,14,22,26,25,36,41,40,39,43,84;
                        ~(n = 0) [86]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,14,22,26,25,36,41,40,39,43;
                        ~(n = 0) /\
                        real_le (real_of_num 0) (vector_norm z) /\
                        real_lt (vector_norm z) (real_of_num 1) [87]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NORM_POS_LE]),4,14,22,26,25,36,41,40,39,43,86;
                        real_lt (real_pow (vector_norm z) n)
                        (real_of_num 1) [88]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_1_LT),4,14,22,26,25,36,41,40,39,43,87;
                        real_lt (vector_norm (vsum (m + 1..n) a))
                        (real_div e (real_of_num 2)) /\
                        real_lt (real_pow (vector_norm z) n)
                        (real_of_num 1) [89]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,14,22,26,25,36,41,40,39,43,85,88;
                        real_le (real_of_num 0)
                        (vector_norm (vsum (m + 1..n) a)) /\
                        real_lt (vector_norm (vsum (m + 1..n) a))
                        (real_div e (real_of_num 2)) /\
                        real_le (real_of_num 0)
                        (real_pow (vector_norm z) n) /\
                        real_lt (real_pow (vector_norm z) n)
                        (real_of_num 1) [90]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [NORM_POS_LE; REAL_POW_LE]),4,14,22,26,25,36,41,40,39,43,89;
                        real_lt
                        (real_mul (vector_norm (vsum (m + 1..n) a))
                        (real_pow (vector_norm z) n))
                        (real_mul (real_div e (real_of_num 2))
                        (real_of_num 1)) [91]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL2),4,14,22,26,25,36,41,40,39,43,90;
                        real_lt
                        (real_mul (vector_norm (vsum (m + 1..n) a))
                        (real_pow (vector_norm z) n))
                        (real_div e (real_of_num 2)) [92]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID]),4,14,22,26,25,36,41,40,39,43,91;
                        real_lt
                        (real_mul
                         (vector_norm
                         (vector_sub (Cx (real_of_num 1)) z))
                        (vector_norm
                        (vsum (m + 1..n - 1)
                        (\i.
                             complex_mul (vsum (m + 1..i) a)
                             (complex_pow z i)))))
                        (real_div e (real_of_num 2)) /\
                        real_lt
                        (real_mul (vector_norm (vsum (m + 1..n) a))
                        (real_pow (vector_norm z) n))
                        (real_div e (real_of_num 2)) [93]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,14,22,26,25,36,41,40,39,43,82,92;
                        real_lt
                        (vector_norm
                        (complex_mul
                         (vector_sub (Cx (real_of_num 1)) z)
                        (vsum (m + 1..n - 1)
                        (\i.
                             complex_mul (vsum (m + 1..i) a)
                             (complex_pow z i)))))
                        (real_div e (real_of_num 2)) /\
                        real_lt
                        (vector_norm
                        (complex_mul (vsum (m + 1..n) a)
                        (complex_pow z n)))
                        (real_div e (real_of_num 2)) [94]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_MUL; COMPLEX_NORM_POW]),4,14,22,26,25,36,41,40,39,43,93;
                        real_lt
                        (vector_norm
                        (vector_add
                         (complex_mul
                          (vector_sub (Cx (real_of_num 1)) z)
                         (vsum (m + 1..n - 1)
                         (\i.
                              complex_mul (vsum (m + 1..i) a)
                              (complex_pow z i))))
                        (complex_mul (vsum (m + 1..n) a)
                        (complex_pow z n))))
                        e [95]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NORM_ARITH
     (parse_term "norm(a) < e / &2 /\\ norm(b) < e / &2 ==> norm(a + b) < e"))),4,14,22,26,25,36,41,40,39,43,94;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma1 =\n  prove\n    ((parse_term\n        \"!m n. m < n\\n           ==> vsum (m..n) (\\\\i. a i * z pow i) =\\n               (Cx(&1) - z) * vsum(m..n-1) (\\\\i. vsum (m..i) a * z pow i) +\\n               vsum(m..n) a * z pow n\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (thenl_\n                              (then_\n                                 (then_\n                                    (then_ (then_ GEN_TAC INDUCT_TAC)\n                                       (REWRITE_TAC [NOT_SUC; SUC_SUB1]))\n                                    (SIMP_TAC\n                                       [VSUM_CLAUSES_NUMSEG; LT; LT_IMP_LE]))\n                                 STRIP_TAC)\n                              [then_\n                                 (ASM_REWRITE_TAC\n                                    [VSUM_SING_NUMSEG; complex_pow])\n                                 (CONV_TAC COMPLEX_RING);\n                              then_\n                                (then_ (ASM_SIMP_TAC [])\n                                   (UNDISCH_TAC (parse_term \"m:num < n\")))\n                                (POP_ASSUM (K ALL_TAC))])\n                           (SPEC_TAC\n                              ((parse_term \"n:num\"), (parse_term \"n:num\"))))\n                        INDUCT_TAC) (REWRITE_TAC [CONJUNCT1 LT]))\n                  (POP_ASSUM (K ALL_TAC)))\n               (SIMP_TAC [SUC_SUB1; VSUM_CLAUSES_NUMSEG; LT_IMP_LE]))\n            (ASM_REWRITE_TAC [VSUM_SING_NUMSEG; complex_pow]))\n         (CONV_TAC COMPLEX_RING))) in\nASM_SIMP_TAC [lemma1]"),4,14,22,26,25,36,41,40,39,43,95;
                      ~(m + 1 < n)
                      ==> real_lt
                          (vector_norm
                          (vsum (m + 1..n)
                          (\i. complex_mul (a i) (complex_pow z i))))
                          e [96]
                      proof
                        assume ~(m + 1 < n) [97];
                        m + 1..n = {}
                        ==> real_lt
                            (vector_norm
                            (vsum (m + 1..n)
                            (\i. complex_mul (a i) (complex_pow z i))))
                            e [98]
                        proof
                          assume m + 1..n = {} [99];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [VSUM_CLAUSES; NORM_0]),4,14,22,26,25,36,41,40,39,97,99;
                        ~(m + 1..n = {})
                        ==> real_lt
                            (vector_norm
                            (vsum (m + 1..n)
                            (\i. complex_mul (a i) (complex_pow z i))))
                            e [100]
                        proof
                          assume ~(m + 1..n = {}) [101];
                          ~(n < m + 1)
                          ==> real_lt
                              (vector_norm
                              (vsum (m + 1..n)
                              (\i. complex_mul (a i) (complex_pow z i))))
                              e [102]
                          proof
                            assume ~(n < m + 1) [103];
                            m + 1 = n [104]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,14,22,26,25,36,41,40,39,97,103;
                            N <= m /\ N <= n /\ m <= n [105]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,14,26,25,36,41,40,39,97,103;
                            real_lt (vector_norm (a n))
                            (real_div e (real_of_num 2)) /\
                            real_lt (vector_norm (a n))
                            (real_div (real_div e (real_of_num 2)) M)
                            ==> real_lt (vector_norm (a n)) e [106]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),4,14,26,25,36,41,40,39,97,103;
                            real_lt (vector_norm (vsum (n..n) a))
                            (real_div e (real_of_num 2)) /\
                            real_lt (vector_norm (vsum (n..n) a))
                            (real_div (real_div e (real_of_num 2)) M)
                            ==> real_lt (vector_norm (a n)) e [107]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VSUM_SING_NUMSEG]),4,14,26,25,36,41,40,39,97,103,106;
                            (N <= m /\ N <= n /\ m <= n
                             ==> real_lt (vector_norm (vsum (n..n) a))
                                 (real_div e (real_of_num 2)) /\
                                 real_lt (vector_norm (vsum (n..n) a))
                                 (real_div (real_div e (real_of_num 2))
                                 M))
                            ==> real_lt (vector_norm (a n)) e [108]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,14,26,25,36,41,40,39,97,103,105,107;
                            (N <= m /\ N <= n /\ m <= n
                             ==> real_lt
                                 (vector_norm (vsum (m + 1..n) a))
                                 (real_div e (real_of_num 2)) /\
                                 real_lt
                                 (vector_norm (vsum (m + 1..n) a))
                                 (real_div (real_div e (real_of_num 2))
                                 M))
                            ==> real_lt (vector_norm (a n)) e [109]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "m + 1 = n") SUBST1_TAC),4,14,26,25,36,41,40,39,97,103,104,108;
                            real_lt (vector_norm (a n)) e [110]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "m:num"; parse_term "n:num"]))),4,14,22,26,25,36,41,40,39,97,103,109;
                            ~(n = 0) [111]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,14,22,26,25,36,41,40,39,97,103;
                            ~(n = 0) /\
                            real_le (real_of_num 0) (vector_norm z) /\
                            real_lt (vector_norm z) (real_of_num 1) [112]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NORM_POS_LE]),4,14,22,26,25,36,41,40,39,97,103,111;
                            real_lt (real_pow (vector_norm z) n)
                            (real_of_num 1) [113]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_1_LT),4,14,22,26,25,36,41,40,39,97,103,112;
                            real_lt (vector_norm (a n)) e /\
                            real_lt (real_pow (vector_norm z) n)
                            (real_of_num 1) [114]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,14,22,26,25,36,41,40,39,97,103,110,113;
                            real_le (real_of_num 0) (vector_norm (a n)) /\
                            real_lt (vector_norm (a n)) e /\
                            real_le (real_of_num 0)
                            (real_pow (vector_norm z) n) /\
                            real_lt (real_pow (vector_norm z) n)
                            (real_of_num 1) [115]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [NORM_POS_LE; REAL_POW_LE]),4,14,22,26,25,36,41,40,39,97,103,114;
                            real_lt
                            (real_mul (vector_norm (a n))
                            (real_pow (vector_norm z) n))
                            (real_mul e (real_of_num 1)) [116]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL2),4,14,22,26,25,36,41,40,39,97,103,115;
                            real_lt
                            (real_mul (vector_norm (a n))
                            (real_pow (vector_norm z) n))
                            e [117]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID]),4,14,22,26,25,36,41,40,39,97,103,116;
                            real_lt
                            (vector_norm
                            (complex_mul (a n) (complex_pow z n)))
                            e [118]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_MUL; COMPLEX_NORM_POW]),4,14,22,26,25,36,41,40,39,97,103,117;
                            real_lt
                            (vector_norm
                            (vsum (n..n)
                            (\i. complex_mul (a i) (complex_pow z i))))
                            e [119]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VSUM_SING_NUMSEG]),4,14,22,26,25,36,41,40,39,97,103,118;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "m + 1 = n") SUBST1_TAC),4,14,22,26,25,36,41,40,39,97,103,104,119;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [NUMSEG_EMPTY])),4,14,22,26,25,36,41,40,39,97,101,102;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(m+1)..n = {}")),4,14,22,26,25,36,41,40,39,97,98,100;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m + 1 < n")),4,14,22,26,25,36,41,40,39,42,96;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,14,22,26,25,36,38;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "m:num"; parse_term "n:num"]),4,14,22,26,25,36,37;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "norm(z:complex) < &1") ASSUME_TAC),4,14,22,26,25,34,35;
              ~(z = Cx (real_of_num 1)) /\
              real_le (vector_norm (vector_sub (Cx (real_of_num 1)) z))
              (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
              ==> (!m n.
                       N <= m /\ N <= n /\ m <= n
                       ==> real_lt
                           (vector_norm
                           (vsum (m + 1..n)
                           (\i. complex_mul (a i) (complex_pow z i))))
                           e) [120]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,14,22,24;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [dist]),4,14,22,120;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "z:complex")),4,14,22,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_LT_MIN]),4,14,21;
        (?N.
             !m n.
                 N <= m /\ N <= n /\ m <= n
                 ==> real_lt (vector_norm (vsum (m + 1..n) a))
                     (real_min (real_div e (real_of_num 2))
                     (real_div (real_div e (real_of_num 2)) M)))
        ==> (?N.
                 !z.
                     ~(z = Cx (real_of_num 1)) /\
                     real_le (distance (Cx (real_of_num 1),z))
                     (real_mul M
                     (real_sub (real_of_num 1) (vector_norm z)))
                     ==> (!m n.
                              N <= m /\ N <= n /\ m <= n
                              ==> real_lt
                                  (vector_norm
                                  (vsum (m + 1..n)
                                  (\i.
                                       complex_mul (a i)
                                       (complex_pow z i))))
                                  e)) [121]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,14,20;
        (?N.
             !m n.
                 N <= m /\ N <= n /\ m <= n
                 ==> real_lt (distance (vsum (0..m) a,vsum (0..n) a))
                     (real_min (real_div e (real_of_num 2))
                     (real_div (real_div e (real_of_num 2)) M)))
        ==> (?N.
                 !z.
                     ~(z = Cx (real_of_num 1)) /\
                     real_le (distance (Cx (real_of_num 1),z))
                     (real_mul M
                     (real_sub (real_of_num 1) (vector_norm z)))
                     ==> (!m n.
                              N <= m /\ N <= n /\ m <= n
                              ==> real_lt
                                  (distance
                                  (vsum (0..m)
                                   (\i.
                                        complex_mul (a i)
                                        (complex_pow z i)),
                                   vsum (0..n)
                                   (\i.
                                        complex_mul (a i)
                                        (complex_pow z i))))
                                  e)) [122] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!f:num->complex m n. m <= n\n              ==> dist(vsum (0..m) f,vsum (0..n) f) = norm(vsum (m+1..n) f)")
  (fun th -> SIMP_TAC [th])),4,14,19,121;
        (?N.
             !m n.
                 N <= m /\ N <= n
                 ==> real_lt (distance (vsum (0..m) a,vsum (0..n) a))
                     (real_min (real_div e (real_of_num 2))
                     (real_div (real_div e (real_of_num 2)) M)))
        ==> (?N.
                 !z.
                     ~(z = Cx (real_of_num 1)) /\
                     real_le (distance (Cx (real_of_num 1),z))
                     (real_mul M
                     (real_sub (real_of_num 1) (vector_norm z)))
                     ==> (!m n.
                              N <= m /\ N <= n
                              ==> real_lt
                                  (distance
                                  (vsum (0..m)
                                   (\i.
                                        complex_mul (a i)
                                        (complex_pow z i)),
                                   vsum (0..n)
                                   (\i.
                                        complex_mul (a i)
                                        (complex_pow z i))))
                                  e)) [123]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [SEQUENCE_CAUCHY_WLOG]),4,14,122;
        (?N.
             !m n.
                 N <= m /\ N <= n
                 ==> real_lt (distance (vsum (0..m) a,vsum (0..n) a))
                     (real_div e (real_of_num 2)) /\
                     real_lt (distance (vsum (0..m) a,vsum (0..n) a))
                     (real_div (real_div e (real_of_num 2)) M))
        ==> (?N.
                 !z.
                     ~(z = Cx (real_of_num 1)) /\
                     real_le (distance (Cx (real_of_num 1),z))
                     (real_mul M
                     (real_sub (real_of_num 1) (vector_norm z)))
                     ==> (!m n.
                              N <= m /\ N <= n
                              ==> real_lt
                                  (distance
                                  (vsum (0..m)
                                   (\i.
                                        complex_mul (a i)
                                        (complex_pow z i)),
                                   vsum (0..n)
                                   (\i.
                                        complex_mul (a i)
                                        (complex_pow z i))))
                                  e)) [124]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM REAL_LT_MIN]),4,14,123;
        (real_lt (real_of_num 0)
         (real_min (real_div e (real_of_num 2))
         (real_div (real_div e (real_of_num 2)) M))
         ==> (?N.
                  !m n.
                      m >= N /\ n >= N
                      ==> real_lt
                          (distance
                          (vsum ((:num) INTER (0..m)) a,
                           vsum ((:num) INTER (0..n)) a))
                          (real_min (real_div e (real_of_num 2))
                          (real_div (real_div e (real_of_num 2)) M))))
        ==> (?N.
                 !z.
                     ~(z = Cx (real_of_num 1)) /\
                     real_le (distance (Cx (real_of_num 1),z))
                     (real_mul M
                     (real_sub (real_of_num 1) (vector_norm z)))
                     ==> (!m n.
                              N <= m /\ N <= n
                              ==> real_lt
                                  (distance
                                  (vsum (0..m)
                                   (\i.
                                        complex_mul (a i)
                                        (complex_pow z i)),
                                   vsum (0..n)
                                   (\i.
                                        complex_mul (a i)
                                        (complex_pow z i))))
                                  e)) [125]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [REAL_LT_MIN; REAL_LT_DIV; REAL_HALF; GE; INTER_UNIV]),4,14,124;
        (!e.
             real_lt (real_of_num 0) e
             ==> (?N.
                      !m n.
                          m >= N /\ n >= N
                          ==> real_lt
                              (distance
                              (vsum ((:num) INTER (0..m)) a,
                               vsum ((:num) INTER (0..n)) a))
                              e))
        ==> (?N.
                 !z.
                     ~(z = Cx (real_of_num 1)) /\
                     real_le (distance (Cx (real_of_num 1),z))
                     (real_mul M
                     (real_sub (real_of_num 1) (vector_norm z)))
                     ==> (!m n.
                              N <= m /\ N <= n
                              ==> real_lt
                                  (distance
                                  (vsum (0..m)
                                   (\i.
                                        complex_mul (a i)
                                        (complex_pow z i)),
                                   vsum (0..n)
                                   (\i.
                                        complex_mul (a i)
                                        (complex_pow z i))))
                                  e)) [126]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "min (e / &2) (e / &2 / M)")))),4,14,125;
        cauchy (\n. vsum ((:num) INTER (0..n)) a)
        ==> (?N.
                 !z.
                     ~(z = Cx (real_of_num 1)) /\
                     real_le (distance (Cx (real_of_num 1),z))
                     (real_mul M
                     (real_sub (real_of_num 1) (vector_norm z)))
                     ==> (!m n.
                              N <= m /\ N <= n
                              ==> real_lt
                                  (distance
                                  (vsum (0..m)
                                   (\i.
                                        complex_mul (a i)
                                        (complex_pow z i)),
                                   vsum (0..n)
                                   (\i.
                                        complex_mul (a i)
                                        (complex_pow z i))))
                                  e)) [127]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [cauchy; GSYM dist]),4,14,126;
        ((\n. vsum ((:num) INTER (0..n)) a) --> infsum (:num) a)
        sequentially
        ==> (?N.
                 !z.
                     ~(z = Cx (real_of_num 1)) /\
                     real_le (distance (Cx (real_of_num 1),z))
                     (real_mul M
                     (real_sub (real_of_num 1) (vector_norm z)))
                     ==> (!m n.
                              N <= m /\ N <= n
                              ==> real_lt
                                  (distance
                                  (vsum (0..m)
                                   (\i.
                                        complex_mul (a i)
                                        (complex_pow z i)),
                                   vsum (0..n)
                                   (\i.
                                        complex_mul (a i)
                                        (complex_pow z i))))
                                  e)) [128]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP CONVERGENT_IMP_CAUCHY))),4,14,127;
        (a sums infsum (:num) a) (:num)
        ==> (?N.
                 !z.
                     ~(z = Cx (real_of_num 1)) /\
                     real_le (distance (Cx (real_of_num 1),z))
                     (real_mul M
                     (real_sub (real_of_num 1) (vector_norm z)))
                     ==> (!m n.
                              N <= m /\ N <= n
                              ==> real_lt
                                  (distance
                                  (vsum (0..m)
                                   (\i.
                                        complex_mul (a i)
                                        (complex_pow z i)),
                                   vsum (0..n)
                                   (\i.
                                        complex_mul (a i)
                                        (complex_pow z i))))
                                  e)) [129]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [sums]),4,14,128;
        ?N.
            !z.
                ~(z = Cx (real_of_num 1)) /\
                real_le (distance (Cx (real_of_num 1),z))
                (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
                ==> (!m n.
                         N <= m /\ N <= n
                         ==> real_lt
                             (distance
                             (vsum (0..m)
                              (\i. complex_mul (a i) (complex_pow z i)),
                              vsum (0..n)
                              (\i. complex_mul (a i) (complex_pow z i))))
                             e) [130]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM SUMS_INFSUM]))),5,4,14,129;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [MESON []
     (parse_term
        "(!m n z. P m /\\ P n /\\ Q z ==> R m n z) <=>\n                         (!z. Q z ==> !m n. P m /\\ P n ==> R m n z)")]),5,4,14,130;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),5,4,13;
    !z.
    ~(z = Cx (real_of_num 1)) /\
    real_le (distance (Cx (real_of_num 1),z))
    (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
    ==> ((\n. vsum (0..n) (\i. complex_mul (a i) (complex_pow z i))) -->
    infsum (:num) (\i. complex_mul (a i) (complex_pow z i)))
    sequentially [131]
    proof
      let z be real^2;
      real_le (vector_norm (vector_sub (Cx (real_of_num 1)) z))
      (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
      ==> ~(z = Cx (real_of_num 1))
      ==> ((\n. vsum (0..n) (\i. complex_mul (a i) (complex_pow z i))) -->
           infsum (:num) (\i. complex_mul (a i) (complex_pow z i)))
          sequentially [132]
      proof
        assume real_le
               (vector_norm (vector_sub (Cx (real_of_num 1)) z))
               (real_mul M (real_sub (real_of_num 1) (vector_norm z))) [133];
        assume ~(z = Cx (real_of_num 1)) [134];
        real_lt (vector_norm z) (real_of_num 1)
        ==> ((\n.
                  vsum (0..n) (\i. complex_mul (a i) (complex_pow z i))) -->
             infsum (:num) (\i. complex_mul (a i) (complex_pow z i)))
            sequentially [135]
        proof
          assume real_lt (vector_norm z) (real_of_num 1) [136];
          summable (:num) (\n. complex_mul (a n) (Cx (real_of_num 1))) /\
          real_lt (vector_norm z) (real_abs (real_of_num 1)) [137]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_ABS_NUM; COMPLEX_MUL_RID; ETA_AX]),5,4,134,133,136;
          summable (:num)
          (\n. complex_mul (a n) (complex_pow (Cx (real_of_num 1)) n)) /\
          real_lt (vector_norm z) (vector_norm (Cx (real_of_num 1))) [138]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_POW_ONE; COMPLEX_NORM_CX]),5,4,134,133,136,137;
          ?z'.
              summable (:num)
              (\n. complex_mul (a n) (complex_pow z' n)) /\
              real_lt (vector_norm z) (vector_norm z') [139]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "Cx(&1)")),5,4,134,133,136,138;
          summable (:num)
          (\n. Cx (vector_norm (complex_mul (a n) (complex_pow z n)))) [140]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC POWER_SERIES_CONV_IMP_ABSCONV),5,4,134,133,136,139;
          summable (:num)
          (\n.
               Cx
               (vector_norm
               ((\i. complex_mul (a i) (complex_pow z i)) n))) [141]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),5,4,134,133,136,140;
          summable (:num) (\i. complex_mul (a i) (complex_pow z i)) [142]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SERIES_ABSCONV_IMP_CONV),5,4,134,133,136,141;
          ((\i. complex_mul (a i) (complex_pow z i)) sums
           infsum (:num) (\i. complex_mul (a i) (complex_pow z i)))
          (:num)
          ==> ((\n.
                    vsum (0..n)
                    (\i. complex_mul (a i) (complex_pow z i))) -->
               infsum (:num) (\i. complex_mul (a i) (complex_pow z i)))
              sequentially [143]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [sums; INTER_UNIV]),5,4,134,133,136;
          summable (:num) (\i. complex_mul (a i) (complex_pow z i))
          ==> ((\n.
                    vsum (0..n)
                    (\i. complex_mul (a i) (complex_pow z i))) -->
               infsum (:num) (\i. complex_mul (a i) (complex_pow z i)))
              sequentially [144]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SUMS_INFSUM]),5,4,134,133,136,143;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "summable (:num) (\\i. a i * z pow i)") MP_TAC),5,4,134,133,136,142,144;
        (real_lt (real_of_num 0) M /\
         real_le (vector_norm (vector_sub (Cx (real_of_num 1)) z))
         (real_mul M
         (real_sub (vector_norm (Cx (real_of_num 1))) (vector_norm z))) /\
         ~(z = Cx (real_of_num 1))
         ==> real_lt (vector_norm z) (vector_norm (Cx (real_of_num 1))))
        ==> ((\n.
                  vsum (0..n) (\i. complex_mul (a i) (complex_pow z i))) -->
             infsum (:num) (\i. complex_mul (a i) (complex_pow z i)))
            sequentially [145]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COMPLEX_NORM_CX; REAL_ABS_NUM]),5,4,134,133,135;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!M w z. &0 < M /\\\\ norm(w - z) <= M * (norm w - norm z) /\\\\ ~(z = w)\\n             ==> norm(z) < norm(w)\"),\n      (thenl_\n         (then_ (then_ (REPEAT STRIP_TAC) (REWRITE_TAC [REAL_LT_LE]))\n            CONJ_TAC)\n         [ASM_MESON_TAC\n            [REAL_LE_MUL_EQ; REAL_SUB_LE; NORM_POS_LE; REAL_LE_TRANS];\n         then_ (DISCH_THEN SUBST_ALL_TAC)\n           (ASM_MESON_TAC\n              [REAL_SUB_REFL; REAL_MUL_RZERO; NORM_LE_0; VECTOR_SUB_EQ])])) in\nMP_TAC\n  (ISPECL [parse_term \"M:real\"; parse_term \"Cx(&1)\"; parse_term \"z:complex\"]\n     lemma)"),5,4,134,133,145;
      ~(z = Cx (real_of_num 1)) /\
      real_le (vector_norm (vector_sub (Cx (real_of_num 1)) z))
      (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
      ==> ((\n. vsum (0..n) (\i. complex_mul (a i) (complex_pow z i))) -->
           infsum (:num) (\i. complex_mul (a i) (complex_pow z i)))
          sequentially [146]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),5,4,132;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [dist]),5,4,146;
    (!e.
    real_lt (real_of_num 0) e
    ==> (?N.
        !m n z.
            N <= m /\
            N <= n /\
            ~(z = Cx (real_of_num 1)) /\
            real_le (distance (Cx (real_of_num 1),z))
            (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
            ==> real_lt
                (distance
                (vsum (0..m) (\i. complex_mul (a i) (complex_pow z i)),
                 vsum (0..n) (\i. complex_mul (a i) (complex_pow z i))))
                e)) /\
    (!z.
    ~(z = Cx (real_of_num 1)) /\
    real_le (distance (Cx (real_of_num 1),z))
    (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
    ==> ((\n. vsum (0..n) (\i. complex_mul (a i) (complex_pow z i))) -->
    infsum (:num) (\i. complex_mul (a i) (complex_pow z i)))
    sequentially) [147]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),5,4,12,131;
    (!e.
    real_lt (real_of_num 0) e
    ==> (?N.
        !m n z.
            N <= m /\
            N <= n /\
            ~(z = Cx (real_of_num 1)) /\
            real_le (distance (Cx (real_of_num 1),z))
            (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
            ==> real_lt
                (distance
                (vsum (0..m) (\i. complex_mul (a i) (complex_pow z i)),
                 vsum (0..n) (\i. complex_mul (a i) (complex_pow z i))))
                e)) /\
    (!z.
    ~(z = Cx (real_of_num 1)) /\
    real_le (distance (Cx (real_of_num 1),z))
    (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
    ==> (!e.
        real_lt (real_of_num 0) e
        ==> (?N.
                 !n.
                     N <= n
                     ==> real_lt
                         (distance
                         (vsum (0..n)
                          (\i. complex_mul (a i) (complex_pow z i)),
                          infsum (:num)
                          (\i. complex_mul (a i) (complex_pow z i))))
                         e))) [148]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM LIM_SEQUENTIALLY]),5,4,147;
    !e.
    real_lt (real_of_num 0) e
    ==> (?N.
       !n z.
           N <= n /\
           ~(z = Cx (real_of_num 1)) /\
           real_le (distance (Cx (real_of_num 1),z))
           (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
           ==> real_lt
               (distance
               (vsum (0..n) (\i. complex_mul (a i) (complex_pow z i)),
                infsum (:num) (\i. complex_mul (a i) (complex_pow z i))))
               e) [149]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC UNIFORMLY_CAUCHY_IMP_UNIFORMLY_CONVERGENT),5,4,148;
    real_lt (real_of_num 0) e
    ==> (?N.
    !n z.
       N <= n /\
       ~(z = Cx (real_of_num 1)) /\
       real_le (distance (Cx (real_of_num 1),z))
       (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
       ==> real_lt
           (distance
           (vsum (0..n) (\i. complex_mul (a i) (complex_pow z i)),
            infsum (:num) (\i. complex_mul (a i) (complex_pow z i))))
           e) [150]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "e:real"), (parse_term "e:real"))),5,4,149;
    ?N.
    !n z.
    N <= n /\
    ~(z = Cx (real_of_num 1)) /\
    real_le (distance (Cx (real_of_num 1),z))
    (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
    ==> real_lt
      (distance
      (vsum (0..n) (\i. complex_mul (a i) (complex_pow z i)),
       infsum (:num) (\i. complex_mul (a i) (complex_pow z i))))
      e [151]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "&0 < e")),5,4,3,150;
    ?N.
    !n.
    N <= n
    ==> (!z.
           ~(z = Cx (real_of_num 1)) /\
           real_le (vector_norm (vector_sub (Cx (real_of_num 1)) z))
           (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
           ==> real_lt
               (vector_norm
               (vector_sub
                (vsum (0..n) (\i. complex_mul (a i) (complex_pow z i)))
               (infsum (:num)
               (\i. complex_mul (a i) (complex_pow z i)))))
               e) [152]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [RIGHT_IMP_FORALL_THM; IMP_IMP; GSYM dist]),5,4,3,151;
    eventually
    (\n.
    !z.
    ~(z = Cx (real_of_num 1))
    ==> real_le (vector_norm (vector_sub (Cx (real_of_num 1)) z))
       (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
    ==> real_lt
       (vector_norm
       (vector_sub
        (vsum (0..n) (\i. complex_mul (a i) (complex_pow z i)))
       (infsum (:num) (\i. complex_mul (a i) (complex_pow z i)))))
       e)
    sequentially [153]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IMP_IMP; EVENTUALLY_SEQUENTIALLY]),5,4,3,152;
    eventually
    (\n.
    real_le
    (vector_norm (vector_sub (Cx (real_of_num 1)) (Cx (real_of_num 1))))
    (real_mul M
    (real_sub (real_of_num 1) (vector_norm (Cx (real_of_num 1)))))
    ==> real_lt
    (vector_norm
    (vector_sub
    (vsum (0..n)
    (\i. complex_mul (a i) (complex_pow (Cx (real_of_num 1)) i)))
    (infsum (:num)
    (\i. complex_mul (a i) (complex_pow (Cx (real_of_num 1)) i)))))
    e)
    sequentially /\
    eventually
    (\n.
    !z.
    ~(z = Cx (real_of_num 1))
    ==> real_le (vector_norm (vector_sub (Cx (real_of_num 1)) z))
       (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
    ==> real_lt
       (vector_norm
       (vector_sub
        (vsum (0..n) (\i. complex_mul (a i) (complex_pow z i)))
       (infsum (:num) (\i. complex_mul (a i) (complex_pow z i)))))
       e)
    sequentially [154]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,3,11,153;
    eventually
    (\n.
    (real_le
    (vector_norm (vector_sub (Cx (real_of_num 1)) (Cx (real_of_num 1))))
    (real_mul M
    (real_sub (real_of_num 1) (vector_norm (Cx (real_of_num 1)))))
    ==> real_lt
    (vector_norm
    (vector_sub
     (vsum (0..n)
     (\i. complex_mul (a i) (complex_pow (Cx (real_of_num 1)) i)))
    (infsum (:num)
    (\i. complex_mul (a i) (complex_pow (Cx (real_of_num 1)) i)))))
    e) /\
    (!z.
    ~(z = Cx (real_of_num 1))
    ==> real_le (vector_norm (vector_sub (Cx (real_of_num 1)) z))
        (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
    ==> real_lt
        (vector_norm
        (vector_sub
         (vsum (0..n) (\i. complex_mul (a i) (complex_pow z i)))
        (infsum (:num) (\i. complex_mul (a i) (complex_pow z i)))))
        e))
    sequentially [155]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EVENTUALLY_AND]),5,4,3,154;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC
  [MESON []
     (parse_term "(!z. P z) <=> P (Cx(&1)) /\\ (!z. ~(z = Cx(&1)) ==> P z)")]),5,4,3,155;
  !M a e.
      summable (:num) a /\
      real_lt (real_of_num 0) M /\
      real_lt (real_of_num 0) e
      ==> eventually
          (\n.
               !z.
                   real_le
                   (vector_norm (vector_sub (Cx (real_of_num 1)) z))
                   (real_mul M
                   (real_sub (real_of_num 1) (vector_norm z)))
                   ==> real_lt
                       (vector_norm
                       (vector_sub
                        (vsum (0..n)
                        (\i. complex_mul (a i) (complex_pow z i)))
                       (infsum (:num)
                       (\i. complex_mul (a i) (complex_pow z i)))))
                       e)
          sequentially [156]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  (!M a e.
       summable (:num) a /\
       real_lt (real_of_num 0) M /\
       real_lt (real_of_num 0) e
       ==> eventually
           (\n.
                !z.
                    real_le
                    (vector_norm (vector_sub (Cx (real_of_num 1)) z))
                    (real_mul M
                    (real_sub (real_of_num 1) (vector_norm z)))
                    ==> real_lt
                        (vector_norm
                        (vector_sub
                         (vsum (0..n)
                         (\i. complex_mul (a i) (complex_pow z i)))
                        (infsum (:num)
                        (\i. complex_mul (a i) (complex_pow z i)))))
                        e)
           sequentially)
  ==> (!M a s e.
           summable s a /\
           real_lt (real_of_num 0) M /\
           real_lt (real_of_num 0) e
           ==> eventually
               (\n.
                    !z.
                        real_le
                        (vector_norm
                        (vector_sub (Cx (real_of_num 1)) z))
                        (real_mul M
                        (real_sub (real_of_num 1) (vector_norm z)))
                        ==> real_lt
                            (vector_norm
                            (vector_sub
                             (vsum (s INTER (0..n))
                             (\i. complex_mul (a i) (complex_pow z i)))
                            (infsum s
                            (\i. complex_mul (a i) (complex_pow z i)))))
                            e)
               sequentially) [157]
  proof
    assume !M a e.
               summable (:num) a /\
               real_lt (real_of_num 0) M /\
               real_lt (real_of_num 0) e
               ==> eventually
                   (\n.
                        !z.
                            real_le
                            (vector_norm
                            (vector_sub (Cx (real_of_num 1)) z))
                            (real_mul M
                            (real_sub (real_of_num 1) (vector_norm z)))
                            ==> real_lt
                                (vector_norm
                                (vector_sub
                                 (vsum (0..n)
                                 (\i.
                                      complex_mul (a i)
                                      (complex_pow z i)))
                                (infsum (:num)
                                (\i.
                                     complex_mul (a i)
                                     (complex_pow z i)))))
                                e)
                   sequentially [158];
    !M e s a.
    real_lt (real_of_num 0) e
    ==> real_lt (real_of_num 0) M
    ==> summable s a
    ==> eventually
    (\n.
       !z.
           real_le (vector_norm (vector_sub (Cx (real_of_num 1)) z))
           (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
           ==> real_lt
               (vector_norm
               (vector_sub
                (vsum (s INTER (0..n))
                (\i. complex_mul (a i) (complex_pow z i)))
               (infsum s (\i. complex_mul (a i) (complex_pow z i)))))
               e)
    sequentially [159]
    proof
      let M e be real;
      let s be num->bool;
      let a be num->real^2;
      assume real_lt (real_of_num 0) e [160];
      assume real_lt (real_of_num 0) M [161];
      assume summable s a [162];
      eventually
      (\n.
           !z.
               real_le
               (vector_norm (vector_sub (Cx (real_of_num 1)) z))
               (real_mul M (real_sub (real_of_num 1) (vector_norm z)))
               ==> real_lt
                   (vector_norm
                   (vector_sub
                    (vsum {i | i IN 0..n /\ i IN s}
                    (\i. complex_mul (a i) (complex_pow z i)))
                   (infsum s (\i. complex_mul (a i) (complex_pow z i)))))
                   e)
      sequentially
      ==> eventually
          (\n.
               !z.
                   real_le
                   (vector_norm (vector_sub (Cx (real_of_num 1)) z))
                   (real_mul M
                   (real_sub (real_of_num 1) (vector_norm z)))
                   ==> real_lt
                       (vector_norm
                       (vector_sub
                        (vsum (s INTER (0..n))
                        (\i. complex_mul (a i) (complex_pow z i)))
                       (infsum s
                       (\i. complex_mul (a i) (complex_pow z i)))))
                       e)
          sequentially [163]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [SET_RULE (parse_term "{i | i IN t /\\ i IN s} = s INTER t")]),158,162,161,160;
      (summable (:num) (\i. if i IN s then a i else Cx (real_of_num 0)) /\
       real_lt (real_of_num 0) M /\
       real_lt (real_of_num 0) e
       ==> eventually
           (\n.
                !z.
                    real_le
                    (vector_norm (vector_sub (Cx (real_of_num 1)) z))
                    (real_mul M
                    (real_sub (real_of_num 1) (vector_norm z)))
                    ==> real_lt
                        (vector_norm
                        (vector_sub
                         (vsum (0..n)
                         (\i.
                              if i IN s
                              then complex_mul (a i) (complex_pow z i)
                              else Cx (real_of_num 0)))
                        (infsum (:num)
                        (\i.
                             if i IN s
                             then complex_mul (a i) (complex_pow z i)
                             else Cx (real_of_num 0)))))
                        e)
           sequentially)
      ==> eventually
          (\n.
               !z.
                   real_le
                   (vector_norm (vector_sub (Cx (real_of_num 1)) z))
                   (real_mul M
                   (real_sub (real_of_num 1) (vector_norm z)))
                   ==> real_lt
                       (vector_norm
                       (vector_sub
                        (vsum (s INTER (0..n))
                        (\i. complex_mul (a i) (complex_pow z i)))
                       (infsum s
                       (\i. complex_mul (a i) (complex_pow z i)))))
                       e)
          sequentially [164] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [GSYM COMPLEX_VEC_0;
  GSYM VSUM_RESTRICT_SET;
  INFSUM_RESTRICT;
  SUMMABLE_RESTRICT]),158,162,161,160,163;
      (summable (:num) (\i. if i IN s then a i else Cx (real_of_num 0)) /\
       real_lt (real_of_num 0) M /\
       real_lt (real_of_num 0) e
       ==> eventually
           (\n.
                !z.
                    real_le
                    (vector_norm (vector_sub (Cx (real_of_num 1)) z))
                    (real_mul M
                    (real_sub (real_of_num 1) (vector_norm z)))
                    ==> real_lt
                        (vector_norm
                        (vector_sub
                         (vsum (0..n)
                         (\i.
                              complex_mul
                              ((\i.
                                    if i IN s
                                    then a i
                                    else Cx (real_of_num 0))
                              i)
                              (complex_pow z i)))
                        (infsum (:num)
                        (\i.
                             complex_mul
                             ((\i.
                                   if i IN s
                                   then a i
                                   else Cx (real_of_num 0))
                             i)
                             (complex_pow z i)))))
                        e)
           sequentially)
      ==> eventually
          (\n.
               !z.
                   real_le
                   (vector_norm (vector_sub (Cx (real_of_num 1)) z))
                   (real_mul M
                   (real_sub (real_of_num 1) (vector_norm z)))
                   ==> real_lt
                       (vector_norm
                       (vector_sub
                        (vsum (s INTER (0..n))
                        (\i. complex_mul (a i) (complex_pow z i)))
                       (infsum s
                       (\i. complex_mul (a i) (complex_pow z i)))))
                       e)
          sequentially [165]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [COND_RAND; COND_RATOR; COMPLEX_MUL_LZERO])),158,162,161,160,164;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC
     (ISPECL
        [parse_term "M:real";
        parse_term "\\i:num. if i IN s then a i else Cx(&0)";
        parse_term "e:real"]))),158,162,161,160,165;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),158,159;
qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "!M a e.\n        summable (:num) a /\\ &0 < M /\\ &0 < e\n        ==> eventually\n             (\\n. !z. norm(Cx(&1) - z) <= M * (&1 - norm z)\n                      ==> norm(vsum (0..n) (\\i. a i * z pow i) -\n                               infsum (:num) (\\i. a i * z pow i)) < e)\n             sequentially")
  ASSUME_TAC),156,157;
|miz}));;

let POWER_SERIES_UNIFORM_CONVERGENCE_STOLZ = Miz3_inline.prove
 (`!M a w s e.
        summable s (\i. a i * w pow i) /\ &0 < M /\ &0 < e
        ==> eventually
             (\n. !z. norm(w - z) <= M * (norm w - norm z)
                      ==> norm(vsum (s INTER (0..n)) (\i. a i * z pow i) -
                               infsum s (\i. a i * z pow i)) < e)
             sequentially`,
  ("@binding:Multivariate/canal.ml:3617:4:POWER_SERIES_UNIFORM_CONVERGENCE_STOLZ:0", {miz|forall M a w s e.
    summable s (\i. a i * w pow i) /\ &0 < M /\ &0 < e
    ==> eventually
        (\n.
             forall z.
                 norm (w - z) <= M * (norm w - norm z)
                 ==> norm
                     (vsum (s INTER (0..n)) (\i. a i * z pow i) -
                      infsum s (\i. a i * z pow i)) <
                     e)
        sequentially
proof
  let M be real;
  let a be num->real^2;
  let w be real^2;
  let s be num->bool;
  let e be real;
  assume summable s (\i. a i * w pow i) /\ &0 < M /\ &0 < e [hyp];
  cases;
  suppose w = Cx (&0) [case_hyp];
    exists N.
        forall n.
            N <= n
            ==> norm
                (vsum (s INTER (0..n)) (\i. a i * vec 0 pow i) -
                 infsum s (\i. a i * vec 0 pow i)) <
                e [sufficient5]
    proof
      take 1;
      let n be num;
      assume 1 <= n [hyp2];
      exists N.
          forall n'.
              N <= n'
              ==> vsum (s INTER (0..n')) (\i. if i = 0 then a i else Cx (&0)) =
                  vsum (s INTER (0..n)) (\i. if i = 0 then a i else Cx (&0)) [sufficient13]
      proof
        take 1;
        now [sufficient14]
          let m be num;
          thus 1 <= m
          ==> vsum (s INTER (0..m)) (\i. if i = 0 then a i else Cx (&0)) =
              vsum (s INTER (0..n)) (\i. if i = 0 then a i else Cx (&0))
          proof
            assume 1 <= m [hyp3];
          qed by (SIMP_TAC [GSYM COMPLEX_VEC_0; VSUM_DELTA] THEN REWRITE_TAC [IN_INTER; LE_0; IN_NUMSEG]), hyp, case_hyp, hyp2, hyp3;
        end;
      qed by X_GEN_TAC `m:num`, hyp, case_hyp, hyp2, sufficient14;
      eventually
      (\x.
           (\n. vsum (s INTER (0..n)) (\i. if i = 0 then a i else Cx (&0))) x =
           vsum (s INTER (0..n)) (\i. if i = 0 then a i else Cx (&0)))
      sequentially [sufficient12] by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY], sufficient13;
      ((\n. vsum (s INTER (0..n)) (\i. if i = 0 then a i else Cx (&0))) -->
       vsum (s INTER (0..n)) (\i. if i = 0 then a i else Cx (&0)))
      sequentially [sufficient11] by MATCH_MP_TAC LIM_EVENTUALLY, sufficient12;
      ((\i. if i = 0 then a i else Cx (&0)) sums
       vsum (s INTER (0..n)) (\i. if i = 0 then a i else Cx (&0)))
      s [sufficient10] by REWRITE_TAC [sums], sufficient11;
      infsum s (\i. if i = 0 then a i else Cx (&0)) =
      vsum (s INTER (0..n)) (\i. if i = 0 then a i else Cx (&0)) [sufficient9] by MATCH_MP_TAC INFSUM_UNIQUE, sufficient10;
      infsum s (\i. if i = 0 then a i else Cx (&0)) =
      vsum (s INTER (0..n)) (\i. if i = 0 then a i else Cx (&0)) /\
      &0 < e [sufficient8] by ASM_REWRITE_TAC [], hyp, case_hyp, hyp2, sufficient9;
      norm
      (vsum (s INTER (0..n)) (\i. if i = 0 then a i else Cx (&0)) -
       infsum s (\i. if i = 0 then a i else Cx (&0))) <
      e [sufficient7] by MATCH_MP_TAC (NORM_ARITH `x = y /\ &0 < e ==> norm(y - x) < e`), sufficient8;
      norm
      (vsum (s INTER (0..n)) (\i. a i * (if i = 0 then Cx (&1) else Cx (&0))) -
       infsum s (\i. a i * (if i = 0 then Cx (&1) else Cx (&0)))) <
      e [sufficient6] by REWRITE_TAC [COND_RATOR; COND_RAND; COMPLEX_MUL_RZERO; COMPLEX_MUL_RID], sufficient7;
    qed by REWRITE_TAC [COMPLEX_VEC_0; COMPLEX_POW_ZERO], sufficient6;
    eventually
    (\n.
         forall z.
             z = vec 0
             ==> norm
                 (vsum (s INTER (0..n)) (\i. a i * z pow i) -
                  infsum s (\i. a i * z pow i)) <
                 e)
    sequentially [sufficient4] by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY; FORALL_UNWIND_THM2], sufficient5;
    eventually
    (\n.
         forall z.
             &0 <= --norm z
             ==> norm
                 (vsum (s INTER (0..n)) (\i. a i * z pow i) -
                  infsum s (\i. a i * z pow i)) <
                 e)
    sequentially [sufficient3] by REWRITE_TAC [NORM_ARITH `&0 <= --norm z <=> z = vec 0`], sufficient4;
    eventually
    (\n.
         forall z.
             &0 <= --norm z * (&1 + M)
             ==> norm
                 (vsum (s INTER (0..n)) (\i. a i * z pow i) -
                  infsum s (\i. a i * z pow i)) <
                 e)
    sequentially [sufficient2] by ASM_SIMP_TAC
      [REAL_LE_MUL_EQ; REAL_ARITH `&0 < M ==> &0 < &1 + M`], hyp, case_hyp, sufficient3;
    eventually
    (\n.
         forall z.
             norm (--z) <= M * --norm z
             ==> norm
                 (vsum (s INTER (0..n)) (\i. a i * z pow i) -
                  infsum s (\i. a i * z pow i)) <
                 e)
    sequentially [sufficient] by REWRITE_TAC
      [NORM_NEG; REAL_ARITH `n <= M * --n <=> &0 <= --n * (&1 + M)`], sufficient2;
  qed by ASM_REWRITE_TAC [COMPLEX_SUB_LZERO; REAL_SUB_LZERO; COMPLEX_NORM_0], hyp, case_hyp, sufficient;
  suppose ~(w = Cx (&0)) [case_hyp2];
    eventually
    (\n.
         forall z.
             norm (Cx (&1) - z) <= M * (&1 - norm z)
             ==> norm
                 (vsum (s INTER (0..n))
                  (\i. (\i. a i * w pow i) i * z pow i) -
                  infsum s (\i. (\i. a i * w pow i) i * z pow i)) <
                 e)
    sequentially [fact] by MATCH_MP POWER_SERIES_UNIFORM_CONVERGENCE_STOLZ_1, hyp;
    now [sufficient17]
      let n be num;
      thus (\n.
           forall z.
               norm (Cx (&1) - z) <= M * (&1 - norm z)
               ==> norm
                   (vsum (s INTER (0..n))
                    (\i. (\i. a i * w pow i) i * z pow i) -
                    infsum s (\i. (\i. a i * w pow i) i * z pow i)) <
                   e)
      n
      ==> (\n.
               forall z.
                   norm (w - z) <= M * (norm w - norm z)
                   ==> norm
                       (vsum (s INTER (0..n)) (\i. a i * z pow i) -
                        infsum s (\i. a i * z pow i)) <
                       e)
          n
      proof
        (forall z.
             norm (Cx (&1) - z) <= M * (&1 - norm z)
             ==> norm
                 (vsum (s INTER (0..n)) (\i. (a i * w pow i) * z pow i) -
                  infsum s (\i. (a i * w pow i) * z pow i)) <
                 e)
        ==> (forall z.
                 norm (w - z) <= M * (norm w - norm z)
                 ==> norm
                     (vsum (s INTER (0..n)) (\i. a i * z pow i) -
                      infsum s (\i. a i * z pow i)) <
                     e) [sufficient18]
        proof
          assume forall z.
              norm (Cx (&1) - z) <= M * (&1 - norm z)
              ==> norm
                  (vsum (s INTER (0..n)) (\i. (a i * w pow i) * z pow i) -
                   infsum s (\i. (a i * w pow i) * z pow i)) <
                  e [hyp4];
          let z be real^2;
          assume norm (w - z) <= M * (norm w - norm z) [hyp5];
          norm (Cx (&1) - z / w) <= M * (&1 - norm (z / w))
          ==> norm
              (vsum (s INTER (0..n)) (\i. (a i * w pow i) * (z / w) pow i) -
               infsum s (\i. (a i * w pow i) * (z / w) pow i)) <
              e [fact2] by SPEC `z / w:complex`, hyp4;
          exists z'.
              &0 < z' /\
              norm (Cx (&1) - z / w) * z' <= (M * (&1 - norm (z / w))) * z' [sufficient23]
          proof
            take norm w;
            norm (w - z) <= M * (&1 * norm w - norm (z / w) * norm w) [sufficient26] by (REWRITE_TAC [GSYM COMPLEX_NORM_MUL; REAL_MUL_LID] THEN ASM_SIMP_TAC [COMPLEX_DIV_RMUL]), hyp, case_hyp2, hyp5;
            norm (w - z) <= (M * (&1 - norm (z / w))) * norm w [sufficient25] by REWRITE_TAC [GSYM REAL_MUL_ASSOC; REAL_SUB_RDISTRIB], sufficient26;
            norm ((Cx (&1) - z / w) * w) <= (M * (&1 - norm (z / w))) * norm w [sufficient24] by ASM_SIMP_TAC
              [COMPLEX_FIELD
                 `~(w = Cx(&0)) ==> (Cx(&1) - z / w) * w = w - z`], hyp, case_hyp2, hyp5, sufficient25;
          qed by ASM_REWRITE_TAC [COMPLEX_NORM_NZ; GSYM COMPLEX_NORM_MUL], hyp, case_hyp2, hyp5, sufficient24;
          norm (Cx (&1) - z / w) <= M * (&1 - norm (z / w)) [sufficient22] by MATCH_MP_TAC REAL_LE_RCANCEL_IMP, sufficient23;
          (norm (Cx (&1) - z / w) <= M * (&1 - norm (z / w))
           ==> norm
               (vsum (s INTER (0..n)) (\x. a x * z pow x) -
                infsum s (\i. a i * z pow i)) <
               e)
          ==> norm
              (vsum (s INTER (0..n)) (\i. a i * z pow i) -
               infsum s (\i. a i * z pow i)) <
              e [sufficient21] by DISCH_THEN MATCH_MP_TAC, hyp, case_hyp2, hyp5, sufficient22;
          (norm (Cx (&1) - z / w) <= M * (&1 - norm (z / w))
           ==> norm
               (vsum (s INTER (0..n)) (\x. a x * (w * z / w) pow x) -
                infsum s (\i. a i * (w * z / w) pow i)) <
               e)
          ==> norm
              (vsum (s INTER (0..n)) (\i. a i * z pow i) -
               infsum s (\i. a i * z pow i)) <
              e [sufficient20] by ASM_SIMP_TAC [COMPLEX_DIV_LMUL], hyp, case_hyp2, hyp5, sufficient21;
          (norm (Cx (&1) - z / w) <= M * (&1 - norm (z / w))
           ==> norm
               (vsum (s INTER (0..n)) (\i. (a i * w pow i) * (z / w) pow i) -
                infsum s (\i. (a i * w pow i) * (z / w) pow i)) <
               e)
          ==> norm
              (vsum (s INTER (0..n)) (\i. a i * z pow i) -
               infsum s (\i. a i * z pow i)) <
              e [sufficient19] by ASM_SIMP_TAC [GSYM COMPLEX_MUL_ASSOC; GSYM COMPLEX_POW_MUL], hyp, case_hyp2, hyp5, sufficient20;
        qed by MATCH_MP_TAC, sufficient19, fact2;
      qed by REWRITE_TAC [], sufficient18;
    end;
    forall x.
        (\n.
             forall z.
                 norm (Cx (&1) - z) <= M * (&1 - norm z)
                 ==> norm
                     (vsum (s INTER (0..n))
                      (\i. (\i. a i * w pow i) i * z pow i) -
                      infsum s (\i. (\i. a i * w pow i) i * z pow i)) <
                     e)
        x
        ==> (\n.
                 forall z.
                     norm (w - z) <= M * (norm w - norm z)
                     ==> norm
                         (vsum (s INTER (0..n)) (\i. a i * z pow i) -
                          infsum s (\i. a i * z pow i)) <
                         e)
            x [sufficient16] by X_GEN_TAC `n:num`, hyp, case_hyp2, sufficient17;
    eventually
    (\n.
         forall z.
             norm (Cx (&1) - z) <= M * (&1 - norm z)
             ==> norm
                 (vsum (s INTER (0..n))
                  (\i. (\i. a i * w pow i) i * z pow i) -
                  infsum s (\i. (\i. a i * w pow i) i * z pow i)) <
                 e)
    sequentially
    ==> eventually
        (\n.
             forall z.
                 norm (w - z) <= M * (norm w - norm z)
                 ==> norm
                     (vsum (s INTER (0..n)) (\i. a i * z pow i) -
                      infsum s (\i. a i * z pow i)) <
                     e)
        sequentially [sufficient15] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] EVENTUALLY_MONO), sufficient16;
  qed by MATCH_MP_TAC, sufficient15, fact;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence continuity and the Abel limit theorem.                              *)
(* ------------------------------------------------------------------------- *)

let ABEL_POWER_SERIES_CONTINUOUS = Miz3_inline.prove
 (`!M s a w.
        summable s (\i. a i * w pow i) /\ &0 < M
        ==> (\z. infsum s (\i. a i * z pow i)) continuous_on
            {z | norm(w - z) <= M * (norm w - norm z)}`,
  ("@binding:Multivariate/canal.ml:3661:4:ABEL_POWER_SERIES_CONTINUOUS:0", {miz|forall M s a w.
    summable s (\i. a i * w pow i) /\ &0 < M
    ==> (\z. infsum s (\i. a i * z pow i)) continuous_on
        {z | norm (w - z) <= M * (norm w - norm z)}
proof
  let M be real;
  let s be num->bool;
  let a be num->real^2;
  let w be real^2;
  assume summable s (\i. a i * w pow i) /\ &0 < M [hyp];
  exists f.
      ~trivial_limit sequentially /\
      eventually
      (\n. f n continuous_on {z | norm (w - z) <= M * (norm w - norm z)})
      sequentially /\
      (forall e.
           &0 < e
           ==> eventually
               (\n.
                    forall x.
                        x IN {z | norm (w - z) <= M * (norm w - norm z)}
                        ==> norm
                            (f n x -
                             (\z. infsum s (\i. a i * z pow i)) x) <
                            e)
               sequentially) [sufficient]
  proof
    take \n z. vsum (s INTER (0..n)) (\i. a i * z pow i);
    now [sufficient4]
      let n be num;
      thus (\n.
           (\z. vsum (s INTER (0..n)) (\i. a i * z pow i)) continuous_on
           {z | norm (w - z) <= M * (norm w - norm z)})
      n
      proof
        FINITE (s INTER (0..n)) /\
        (forall i.
             i IN s INTER (0..n)
             ==> (\i z. a i * z pow i) i continuous_on
                 {z | norm (w - z) <= M * (norm w - norm z)}) [sufficient6] by SIMP_TAC
          [CONTINUOUS_ON_COMPLEX_MUL;
          CONTINUOUS_ON_COMPLEX_POW;
          CONTINUOUS_ON_ID;
          CONTINUOUS_ON_CONST;
          FINITE_INTER;
          FINITE_NUMSEG];
        (\z. vsum (s INTER (0..n)) (\i. a i * z pow i)) continuous_on
        {z | norm (w - z) <= M * (norm w - norm z)} [sufficient5] by MATCH_MP_TAC CONTINUOUS_ON_VSUM, sufficient6;
      qed by REWRITE_TAC [], sufficient5;
    end;
    forall x.
        (\n.
             (\z. vsum (s INTER (0..n)) (\i. a i * z pow i)) continuous_on
             {z | norm (w - z) <= M * (norm w - norm z)})
        x [sufficient3] by X_GEN_TAC `n:num`, hyp, sufficient4;
    eventually
    (\n.
         (\z. vsum (s INTER (0..n)) (\i. a i * z pow i)) continuous_on
         {z | norm (w - z) <= M * (norm w - norm z)})
    sequentially [sufficient2] by MATCH_MP_TAC ALWAYS_EVENTUALLY, sufficient3;
  qed by ASM_SIMP_TAC
    [POWER_SERIES_UNIFORM_CONVERGENCE_STOLZ;
    IN_ELIM_THM;
    TRIVIAL_LIMIT_SEQUENTIALLY], hyp, sufficient2;
qed by MATCH_MP_TAC (ISPEC `sequentially` CONTINUOUS_UNIFORM_LIMIT), sufficient;
|miz}));;

let ABEL_POWER_SERIES_CONTINUOUS_1 = Miz3_inline.prove
 (`!M s a.
        summable s a /\ &0 < M
        ==> (\z. infsum s (\i. a i * z pow i)) continuous_on
            {z | norm(Cx(&1) - z) <= M * (&1 - norm z)}`,
  ("@binding:Multivariate/canal.ml:3677:4:ABEL_POWER_SERIES_CONTINUOUS_1:0", {miz|forall M s a.
    summable s a /\ &0 < M
    ==> (\z. infsum s (\i. a i * z pow i)) continuous_on
        {z | norm (Cx (&1) - z) <= M * (&1 - norm z)}
proof
  now [sufficient2]
    let s be num->bool;
    let a be num->real^2;
    let M be real;
    thus (forall w.
         summable s (\i. a i * w pow i) /\ &0 < M
         ==> (\z. infsum s (\i. a i * z pow i)) continuous_on
             {z | norm (w - z) <= M * (norm w - norm z)})
    ==> summable s a /\ &0 < M
    ==> (\z. infsum s (\i. a i * z pow i)) continuous_on
        {z | norm (Cx (&1) - z) <= M * (&1 - norm z)}
    proof
      (summable s (\i. a i * Cx (&1) pow i) /\ &0 < M
       ==> (\z. infsum s (\i. a i * z pow i)) continuous_on
           {z | norm (Cx (&1) - z) <= M * (norm (Cx (&1)) - norm z)})
      ==> summable s a /\ &0 < M
      ==> (\z. infsum s (\i. a i * z pow i)) continuous_on
          {z | norm (Cx (&1) - z) <= M * (&1 - norm z)} [sufficient3] by REWRITE_TAC [COMPLEX_NORM_CX; REAL_ABS_NUM; COMPLEX_POW_ONE; COMPLEX_MUL_RID; ETA_AX];
    qed by DISCH_THEN ((o) MP_TAC (SPEC `Cx(&1)`)), sufficient3;
  end;
  (forall M s a w.
       summable s (\i. a i * w pow i) /\ &0 < M
       ==> (\z. infsum s (\i. a i * z pow i)) continuous_on
           {z | norm (w - z) <= M * (norm w - norm z)})
  ==> (forall M s a.
           summable s a /\ &0 < M
           ==> (\z. infsum s (\i. a i * z pow i)) continuous_on
               {z | norm (Cx (&1) - z) <= M * (&1 - norm z)}) [sufficient] by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient2;
qed by MP_TAC ABEL_POWER_SERIES_CONTINUOUS, sufficient;
|miz}));;

let ABEL_LIMIT_THEOREM = Miz3_inline.prove
 (`!M s a w.
        summable s (\i. a i * w pow i) /\ &0 < M
        ==> (!z. norm(z) < norm(w) ==> summable s (\i. a i * z pow i)) /\
            ((\z. infsum s (\i. a i * z pow i)) -->
             infsum s  (\i. a i * w pow i))
            (at w within {z | norm(w - z) <= M * (norm w - norm z)})`,
  ("@binding:Multivariate/canal.ml:3688:4:ABEL_LIMIT_THEOREM:0", {miz|forall M s a w.
    summable s (\i. a i * w pow i) /\ &0 < M
    ==> (forall z. norm z < norm w ==> summable s (\i. a i * z pow i)) /\
        ((\z. infsum s (\i. a i * z pow i)) -->
         infsum s (\i. a i * w pow i))
        (at w within {z | norm (w - z) <= M * (norm w - norm z)})
proof
  now [sufficient2]
    let s be num->bool;
    let a be num->real^2;
    let M be real;
    let w be real^2;
    thus (summable s (\i. a i * w pow i) /\ &0 < M
     ==> (\z. infsum s (\i. a i * z pow i)) continuous_on
         {z | norm (w - z) <= M * (norm w - norm z)})
    ==> summable s (\i. a i * w pow i) /\ &0 < M
    ==> (forall z. norm z < norm w ==> summable s (\i. a i * z pow i)) /\
        ((\z. infsum s (\i. a i * z pow i)) -->
         infsum s (\i. a i * w pow i))
        (at w within {z | norm (w - z) <= M * (norm w - norm z)})
    proof
      now [sufficient3]
        assume summable s (\i. a i * w pow i) [hyp];
        assume &0 < M [hyp2];
        thus (summable s (\i. a i * w pow i) /\ &0 < M
         ==> (\z. infsum s (\i. a i * z pow i)) continuous_on
             {z | norm (w - z) <= M * (norm w - norm z)})
        ==> (forall z. norm z < norm w ==> summable s (\i. a i * z pow i)) /\
            ((\z. infsum s (\i. a i * z pow i)) -->
             infsum s (\i. a i * w pow i))
            (at w within {z | norm (w - z) <= M * (norm w - norm z)})
        proof
          now [first]
            let z be real^2;
            assume (\z. infsum s (\i. a i * z pow i)) continuous_on
            {z | norm (w - z) <= M * (norm w - norm z)} [hyp3];
            assume norm z < norm w [hyp4];
            thus summable s (\i. a i * z pow i) by ASM_MESON_TAC [POWER_SERIES_RADIUS_OF_CONVERGENCE], hyp, hyp2, hyp3, hyp4;
          end;
          now [second]
            assume (\z. infsum s (\i. a i * z pow i)) continuous_on
            {z | norm (w - z) <= M * (norm w - norm z)} [hyp5];
            thus ((\z. infsum s (\i. a i * z pow i)) --> infsum s (\i. a i * w pow i))
            (at w within {z | norm (w - z) <= M * (norm w - norm z)})
            proof
              norm (Cx (&0)) <= M * &0 [sufficient6] by (REWRITE_TAC [COMPLEX_NORM_CX] THEN REAL_ARITH_TAC), hyp, hyp2;
              w IN {z | norm (w - z) <= M * (norm w - norm z)} [sufficient5] by REWRITE_TAC [IN_ELIM_THM; COMPLEX_SUB_REFL; REAL_SUB_REFL], sufficient6;
            qed by FIRST_X_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [CONTINUOUS_ON])), hyp, hyp2, hyp5, sufficient5;
          end;
          (\z. infsum s (\i. a i * z pow i)) continuous_on
          {z | norm (w - z) <= M * (norm w - norm z)}
          ==> (forall z. norm z < norm w ==> summable s (\i. a i * z pow i)) /\
              ((\z. infsum s (\i. a i * z pow i)) -->
               infsum s (\i. a i * w pow i))
              (at w within {z | norm (w - z) <= M * (norm w - norm z)}) [sufficient4] by REPEAT STRIP_TAC, hyp, hyp2, first, second;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient4;
      end;
    qed by DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th)), sufficient3;
  end;
  (forall M s a w.
       summable s (\i. a i * w pow i) /\ &0 < M
       ==> (\z. infsum s (\i. a i * z pow i)) continuous_on
           {z | norm (w - z) <= M * (norm w - norm z)})
  ==> (forall M s a w.
           summable s (\i. a i * w pow i) /\ &0 < M
           ==> (forall z.
                    norm z < norm w ==> summable s (\i. a i * z pow i)) /\
               ((\z. infsum s (\i. a i * z pow i)) -->
                infsum s (\i. a i * w pow i))
               (at w within {z | norm (w - z) <= M * (norm w - norm z)})) [sufficient] by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient2;
qed by MP_TAC ABEL_POWER_SERIES_CONTINUOUS, sufficient;
|miz}));;

let ABEL_LIMIT_THEOREM_1 = Miz3_inline.prove
 (`!M s a.
        summable s a /\ &0 < M
        ==> (!z. norm(z) < &1 ==> summable s (\i. a i * z pow i)) /\
            ((\z. infsum s (\i. a i * z pow i)) --> infsum s a)
            (at (Cx(&1)) within {z | norm(Cx(&1) - z) <= M * (&1 - norm z)})`,
  ("@binding:Multivariate/canal.ml:3704:4:ABEL_LIMIT_THEOREM_1:0", {miz|forall M s a.
    summable s a /\ &0 < M
    ==> (forall z. norm z < &1 ==> summable s (\i. a i * z pow i)) /\
        ((\z. infsum s (\i. a i * z pow i)) --> infsum s a)
        (at (Cx (&1)) within
         {z | norm (Cx (&1) - z) <= M * (&1 - norm z)})
proof
  now [sufficient2]
    let s be num->bool;
    let a be num->real^2;
    let M be real;
    thus (forall w.
         summable s (\i. a i * w pow i) /\ &0 < M
         ==> (forall z. norm z < norm w ==> summable s (\i. a i * z pow i)) /\
             ((\z. infsum s (\i. a i * z pow i)) -->
              infsum s (\i. a i * w pow i))
             (at w within {z | norm (w - z) <= M * (norm w - norm z)}))
    ==> summable s a /\ &0 < M
    ==> (forall z. norm z < &1 ==> summable s (\i. a i * z pow i)) /\
        ((\z. infsum s (\i. a i * z pow i)) --> infsum s a)
        (at (Cx (&1)) within {z | norm (Cx (&1) - z) <= M * (&1 - norm z)})
    proof
      (summable s (\i. a i * Cx (&1) pow i) /\ &0 < M
       ==> (forall z.
                norm z < norm (Cx (&1)) ==> summable s (\i. a i * z pow i)) /\
           ((\z. infsum s (\i. a i * z pow i)) -->
            infsum s (\i. a i * Cx (&1) pow i))
           (at (Cx (&1)) within
            {z | norm (Cx (&1) - z) <= M * (norm (Cx (&1)) - norm z)}))
      ==> summable s a /\ &0 < M
      ==> (forall z. norm z < &1 ==> summable s (\i. a i * z pow i)) /\
          ((\z. infsum s (\i. a i * z pow i)) --> infsum s a)
          (at (Cx (&1)) within {z | norm (Cx (&1) - z) <= M * (&1 - norm z)}) [sufficient3] by REWRITE_TAC [COMPLEX_NORM_CX; REAL_ABS_NUM; COMPLEX_POW_ONE; COMPLEX_MUL_RID; ETA_AX];
    qed by DISCH_THEN ((o) MP_TAC (SPEC `Cx(&1)`)), sufficient3;
  end;
  (forall M s a w.
       summable s (\i. a i * w pow i) /\ &0 < M
       ==> (forall z. norm z < norm w ==> summable s (\i. a i * z pow i)) /\
           ((\z. infsum s (\i. a i * z pow i)) -->
            infsum s (\i. a i * w pow i))
           (at w within {z | norm (w - z) <= M * (norm w - norm z)}))
  ==> (forall M s a.
           summable s a /\ &0 < M
           ==> (forall z. norm z < &1 ==> summable s (\i. a i * z pow i)) /\
               ((\z. infsum s (\i. a i * z pow i)) --> infsum s a)
               (at (Cx (&1)) within
                {z | norm (Cx (&1) - z) <= M * (&1 - norm z)})) [sufficient] by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient2;
qed by MP_TAC ABEL_LIMIT_THEOREM, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Continuity and uniqueness of power series. These would drop easily out    *)
(* of later developments, but it seems nice to prove them without all the    *)
(* machinery of Cauchy's theorem etc.                                        *)
(* ------------------------------------------------------------------------- *)

let POWER_SERIES_CONTINUOUS = Miz3_inline.prove
 (`!a k f z r.
        (!w. w IN ball(z,r) ==> ((\n. a n * (w - z) pow n) sums f w) k)
        ==> f continuous_on ball(z,r)`,
  ("@binding:Multivariate/canal.ml:3722:4:POWER_SERIES_CONTINUOUS:0", {miz|!a k f z r.
    (!w.
         w IN ball (z,r)
         ==> ((\n. complex_mul (a n) (complex_pow (vector_sub w z) n)) sums
              f w)
             k)
    ==> f continuous_on ball (z,r) [1]
proof
  !a k f z r.
      (!w.
           real_lt (distance (z,w)) r
           ==> ((\n.
                     complex_mul (a n) (complex_pow (vector_sub w z) n)) sums
                f w)
               k)
      ==> f continuous_on ball (z,r) [2]
  proof
    let a be num->real^2;
    let k be num->bool;
    let f be real^2->real^2;
    let z be real^2;
    let r be real;
    assume !w.
               real_lt (distance (z,w)) r
               ==> ((\n.
                         complex_mul (a n)
                         (complex_pow (vector_sub w z) n)) sums
                    f w)
                   k [3];
    !w. w IN ball (z,r) ==> f continuous at w [4]
    proof
      let w be real^2;
      real_lt (distance (z,w)) r ==> f continuous at w [5]
      proof
        assume real_lt (distance (z,w)) r [6];
        !R.
            real_div (real_add r (distance (z,w))) (real_of_num 2) = R
            ==> f continuous at w [7]
        proof
          let R be real;
          assume real_div (real_add r (distance (z,w))) (real_of_num 2) =
                 R [8];
          !n.
              1 <= n
              ==> (\w.
                       vsum (k INTER (0..n))
                       (\i.
                            complex_mul (a i)
                            (complex_pow (vector_sub w z) i))) continuous_on
                  cball (z,R) [9]
          proof
            let n be num;
            assume 1 <= n [10];
            !i.
                i IN k /\ 0 <= i /\ i <= n
                ==> (\w.
                         complex_mul (a i)
                         (complex_pow (vector_sub w z) i)) continuous_on
                    cball (z,R) [11]
            proof
              let i be num;
              i <= n
              ==> 0 <= i
              ==> i IN k
              ==> (\w.
                       complex_mul (a i)
                       (complex_pow (vector_sub w z) i)) continuous_on
                  cball (z,R) [12]
              proof
                assume i <= n [13];
                assume 0 <= i [14];
                assume i IN k [15];
                (\w. w) continuous_on cball (z,R) /\
                (\w. z) continuous_on cball (z,R) [16]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID]),3,6,8,10,15,14,13;
                (\w. vector_sub w z) continuous_on cball (z,R) [17]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONTINUOUS_ON_SUB),3,6,8,10,15,14,13,16;
                (\w. complex_pow (vector_sub w z) i) continuous_on
                cball (z,R) [18]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW),3,6,8,10,15,14,13,17;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL),3,6,8,10,15,14,13,18;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),3,6,8,10,12;
            FINITE (k INTER (0..n)) /\
            (!i.
                 i IN k INTER (0..n)
                 ==> (\i w.
                          complex_mul (a i)
                          (complex_pow (vector_sub w z) i))
                     i continuous_on
                     cball (z,R)) [19]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [FINITE_INTER; FINITE_NUMSEG; IN_INTER; IN_NUMSEG])),3,6,8,10,11;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CONTINUOUS_ON_VSUM),3,6,8,10,19;
          ?N.
              !n.
                  N <= n
                  ==> (\w.
                           vsum (k INTER (0..n))
                           (\i.
                                complex_mul (a i)
                                (complex_pow (vector_sub w z) i))) continuous_on
                      cball (z,R) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "1")),3,6,8,9;
          eventually
          (\n.
               (\w.
                    vsum (k INTER (0..n))
                    (\i.
                         complex_mul (a i)
                         (complex_pow (vector_sub w z) i))) continuous_on
               cball (z,R))
          sequentially [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EVENTUALLY_SEQUENTIALLY]),3,6,8,20;
          real_lt (distance (z,w)) r
          ==> real_lt
              (real_abs
              (real_div
               (real_add r
               (real_div (real_add r (distance (z,w))) (real_of_num 2)))
              (real_of_num 2)))
              r [22] by MIZ3_HOL_CONTEXT [""] (CONV_TAC NORM_ARITH),8;
          real_lt
          (real_abs
          (real_div
           (real_add r
           (real_div (real_add r (distance (z,w))) (real_of_num 2)))
          (real_of_num 2)))
          r [23]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "dist(z:complex,w) < r")),6,8,22;
          real_lt (real_abs (real_div (real_add r R) (real_of_num 2)))
          r [24] by MIZ3_HOL_BRANCHES [""; ""] 1 (EXPAND_TAC "R"),6,8,23;
          real_lt
          (vector_norm (Cx (real_div (real_add r R) (real_of_num 2))))
          r [25]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_CX]),6,8,24;
          real_lt
          (distance
          (z,
           vector_add z (Cx (real_div (real_add r R) (real_of_num 2)))))
          r [26]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NORM_ARITH (parse_term "dist(z,z + r) = norm r")]),6,8,25;
          ((\n.
                complex_mul (a n)
                (complex_pow
                 (Cx (real_div (real_add r R) (real_of_num 2)))
                n)) sums
           f
           (vector_add z
           (Cx (real_div (real_add r R) (real_of_num 2)))))
          k
          ==> (?l.
                   ((\n.
                         complex_mul (a n)
                         (complex_pow
                          (Cx
                          (real_div (real_add r R) (real_of_num 2)))
                         n)) sums
                    l)
                   k) [27]
            by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),6,8;
          ((\n.
                complex_mul (a n)
                (complex_pow
                 (vector_sub
                  (vector_add z
                  (Cx (real_div (real_add r R) (real_of_num 2))))
                 z)
                n)) sums
           f
           (vector_add z
           (Cx (real_div (real_add r R) (real_of_num 2)))))
          k
          ==> summable k
              (\n.
                   complex_mul (a n)
                   (complex_pow
                    (Cx (real_div (real_add r R) (real_of_num 2)))
                   n)) [28]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [summable; COMPLEX_RING (parse_term "(z + r) - z:complex = r")]),6,8,27;
          (real_lt
           (distance
           (z,
            vector_add z (Cx (real_div (real_add r R) (real_of_num 2)))))
           r
           ==> ((\n.
                     complex_mul (a n)
                     (complex_pow
                      (vector_sub
                       (vector_add z
                       (Cx (real_div (real_add r R) (real_of_num 2))))
                      z)
                     n)) sums
                f
                (vector_add z
                (Cx (real_div (real_add r R) (real_of_num 2)))))
               k)
          ==> summable k
              (\n.
                   complex_mul (a n)
                   (complex_pow
                    (Cx (real_div (real_add r R) (real_of_num 2)))
                   n)) [29]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),6,8,26,28;
          summable k
          (\n.
               complex_mul (a n)
               (complex_pow
                (Cx (real_div (real_add r R) (real_of_num 2)))
               n)) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "z + Cx((r + R) / &2)")))),3,6,8,29;
          real_lt (distance (z,w)) r
          ==> real_lt
              (real_abs
              (real_div (real_add r (distance (z,w))) (real_of_num 2)))
              (real_abs
              (real_div
               (real_add r
               (real_div (real_add r (distance (z,w))) (real_of_num 2)))
              (real_of_num 2))) [31]
            by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC NORM_ARITH),3,8;
          real_lt
          (real_abs
          (real_div (real_add r (distance (z,w))) (real_of_num 2)))
          (real_abs
          (real_div
           (real_add r
           (real_div (real_add r (distance (z,w))) (real_of_num 2)))
          (real_of_num 2))) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "dist(z:complex,w) < r")),3,6,8,31;
          real_lt (real_abs R)
          (real_abs (real_div (real_add r R) (real_of_num 2))) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXPAND_TAC "R"),3,6,8,32;
          real_lt (vector_norm (Cx R))
          (vector_norm (Cx (real_div (real_add r R) (real_of_num 2)))) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_CX]),3,6,8,33;
          summable k
          (\n.
               complex_mul (a n)
               (complex_pow
                (Cx (real_div (real_add r R) (real_of_num 2)))
               n)) /\
          real_lt (vector_norm (Cx R))
          (vector_norm (Cx (real_div (real_add r R) (real_of_num 2)))) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,6,8,30,34;
          ?z.
              summable k (\n. complex_mul (a n) (complex_pow z n)) /\
              real_lt (vector_norm (Cx R)) (vector_norm z) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "Cx((r + R) / &2)")),3,6,8,35;
          summable k
          (\n.
               Cx
               (vector_norm (complex_mul (a n) (complex_pow (Cx R) n)))) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC POWER_SERIES_CONV_IMP_ABSCONV),3,6,8,36;
          !x n.
              real_le (vector_norm (vector_sub z x)) R
              ==> n IN k
              ==> 1 <= n
              ==> real_le
                  (vector_norm
                  (complex_mul (a n) (complex_pow (vector_sub x z) n)))
                  (vector_norm
                  (Cx
                  (vector_norm
                  (complex_mul (a n) (complex_pow (Cx R) n))))) [38]
          proof
            let x be real^2;
            let n be num;
            assume real_le (vector_norm (vector_sub z x)) R [39];
            assume n IN k [40];
            assume 1 <= n [41];
            real_le (vector_norm (vector_sub z x)) R
            ==> real_le (vector_norm (vector_sub x z)) (real_abs R) [42]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (CONV_TAC NORM_ARITH),3,6,8,41,40;
            real_le (vector_norm (vector_sub x z)) (real_abs R) [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "norm(z - x:complex) <= R")),3,6,8,41,40,39,42;
            real_le (real_of_num 0) (vector_norm (vector_sub x z)) /\
            real_le (vector_norm (vector_sub x z)) (vector_norm (Cx R)) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_POS_LE; COMPLEX_NORM_CX]),3,6,8,41,40,39,43;
            real_le (real_pow (vector_norm (vector_sub x z)) n)
            (real_pow (vector_norm (Cx R)) n) [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LE2),3,6,8,41,40,39,44;
            real_le (vector_norm (complex_pow (vector_sub x z) n))
            (vector_norm (complex_pow (Cx R) n)) [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_POW]),3,6,8,41,40,39,45;
            real_le (real_of_num 0) (vector_norm (a n)) /\
            real_le (vector_norm (complex_pow (vector_sub x z) n))
            (vector_norm (complex_pow (Cx R) n)) [47]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_POS_LE]),3,6,8,41,40,39,46;
            real_le
            (real_mul (vector_norm (a n))
            (vector_norm (complex_pow (vector_sub x z) n)))
            (real_mul (vector_norm (a n))
            (vector_norm (complex_pow (Cx R) n))) [48]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),3,6,8,41,40,39,47;
            real_le
            (real_mul (vector_norm (a n))
            (vector_norm (complex_pow (vector_sub x z) n)))
            (vector_norm
            (Cx
            (real_mul (vector_norm (a n))
            (vector_norm (complex_pow (Cx R) n))))) [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_CX; REAL_ABS_MUL; REAL_ABS_NORM]),3,6,8,41,40,39,48;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_MUL]),3,6,8,41,40,39,49;
          !n x.
              1 <= n /\
              n IN k /\
              real_le (vector_norm (vector_sub z x)) R
              ==> real_le
                  (vector_norm
                  (complex_mul (a n) (complex_pow (vector_sub x z) n)))
                  (vector_norm
                  (Cx
                  (vector_norm
                  (complex_mul (a n) (complex_pow (Cx R) n))))) [50]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),3,6,8,38;
          !n x.
              1 <= n /\ n IN k /\ x IN cball (z,R)
              ==> real_le
                  (vector_norm
                  (complex_mul (a n) (complex_pow (vector_sub x z) n)))
                  (vector_norm
                  (Cx
                  (vector_norm
                  (complex_mul (a n) (complex_pow (Cx R) n))))) [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_CBALL; dist]),3,6,8,50;
          ?N.
              !n x.
                  N <= n /\ n IN k /\ x IN cball (z,R)
                  ==> real_le
                      (vector_norm
                      (complex_mul (a n)
                      (complex_pow (vector_sub x z) n)))
                      (vector_norm
                      (Cx
                      (vector_norm
                      (complex_mul (a n) (complex_pow (Cx R) n))))) [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "1")),3,6,8,51;
          summable k
          (\n.
               Cx
               (vector_norm (complex_mul (a n) (complex_pow (Cx R) n)))) /\
          (?N.
               !n x.
                   N <= n /\ n IN k /\ x IN cball (z,R)
                   ==> real_le
                       (vector_norm
                       (complex_mul (a n)
                       (complex_pow (vector_sub x z) n)))
                       (vector_norm
                       (Cx
                       (vector_norm
                       (complex_mul (a n) (complex_pow (Cx R) n)))))) [53]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,6,8,37,52;
          summable k
          (\n.
               Cx
               (vector_norm (complex_mul (a n) (complex_pow (Cx R) n)))) /\
          (!n.
               n IN k
               ==> real
                   (Cx
                   (vector_norm
                   (complex_mul (a n) (complex_pow (Cx R) n)))) /\
                   real_le (real_of_num 0)
                   (Re
                   (Cx
                   (vector_norm
                   (complex_mul (a n) (complex_pow (Cx R) n)))))) /\
          (?N.
               !n x.
                   N <= n /\ n IN k /\ x IN cball (z,R)
                   ==> real_le
                       (vector_norm
                       (complex_mul (a n)
                       (complex_pow (vector_sub x z) n)))
                       (vector_norm
                       (Cx
                       (vector_norm
                       (complex_mul (a n) (complex_pow (Cx R) n)))))) [54]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [RE_CX; NORM_POS_LE; REAL_CX]),3,6,8,53;
          !g.
              (!e.
                   real_lt (real_of_num 0) e
                   ==> (?N.
                            !n x.
                                N <= n /\ x IN cball (z,R)
                                ==> real_lt
                                    (vector_norm
                                    (vector_sub
                                     (vsum (k INTER (0..n))
                                     (\n.
                                          complex_mul (a n)
                                          (complex_pow (vector_sub x z)
                                          n)))
                                    (g x)))
                                    e))
              ==> (!e.
                       real_lt (real_of_num 0) e
                       ==> (?N.
                                !n.
                                    N <= n
                                    ==> (!x.
                                             x IN cball (z,R)
                                             ==> real_lt
                                                 (vector_norm
                                                 (vector_sub
                                                  (vsum
                                                   (k INTER (0..n))
                                                  (\i.
                                                       complex_mul
                                                       (a i)
                                                       (complex_pow
                                                        (vector_sub x
                                                        z)
                                                       i)))
                                                 (f x)))
                                                 e))) [55]
          proof
            let g be real^2->real^2;
            assume !e.
                       real_lt (real_of_num 0) e
                       ==> (?N.
                                !n x.
                                    N <= n /\ x IN cball (z,R)
                                    ==> real_lt
                                        (vector_norm
                                        (vector_sub
                                         (vsum (k INTER (0..n))
                                         (\n.
                                              complex_mul (a n)
                                              (complex_pow
                                               (vector_sub x z)
                                              n)))
                                        (g x)))
                                        e) [56];
            !y. y IN cball (z,R) ==> f y = g y [57]
            proof
              let y be real^2;
              real_le (distance (z,y)) R ==> f y = g y [58]
              proof
                assume real_le (distance (z,y)) R [59];
                real_lt (distance (z,w)) r
                ==> real_div (real_add r (distance (z,w)))
                    (real_of_num 2) =
                    R
                ==> real_le (distance (z,y)) R
                ==> real_lt (distance (z,y)) r [60]
                  from CONV_TAC NORM_ARITH;
                real_lt (distance (z,y)) r [61]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),6,8,59,60;
                ((\n.
                      complex_mul (a n)
                      (complex_pow (vector_sub y z) n)) sums
                 f y)
                k [62]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),3,6,8,56,59,61;
                real_le (distance (z,y)) R
                ==> (!e.
                         real_lt (real_of_num 0) e
                         ==> (?N.
                                  !n x.
                                      N <= n /\
                                      real_le (distance (z,x)) R
                                      ==> real_lt
                                          (vector_norm
                                          (vector_sub
                                           (vsum (k INTER (0..n))
                                           (\n.
                                                complex_mul (a n)
                                                (complex_pow
                                                 (vector_sub x z)
                                                n)))
                                          (g x)))
                                          e))
                ==> (!e.
                         real_lt (real_of_num 0) e
                         ==> (?N.
                                  !n.
                                      N <= n
                                      ==> real_lt
                                          (vector_norm
                                          (vector_sub
                                           (vsum (k INTER (0..n))
                                           (\n.
                                                complex_mul (a n)
                                                (complex_pow
                                                 (vector_sub y z)
                                                n)))
                                          (g y)))
                                          e)) [63]
                proof
                  assume real_le (distance (z,y)) R [64];
                  assume !e.
                             real_lt (real_of_num 0) e
                             ==> (?N.
                                      !n x.
                                          N <= n /\
                                          real_le (distance (z,x)) R
                                          ==> real_lt
                                              (vector_norm
                                              (vector_sub
                                               (vsum (k INTER (0..n))
                                               (\n.
                                                    complex_mul (a n)
                                                    (complex_pow
                                                     (vector_sub x z)
                                                    n)))
                                              (g x)))
                                              e) [65];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,6,8,65,64;
                !e.
                    real_lt (real_of_num 0) e
                    ==> (?N.
                             !n.
                                 N <= n
                                 ==> real_lt
                                     (vector_norm
                                     (vector_sub
                                      (vsum (k INTER (0..n))
                                      (\n.
                                           complex_mul (a n)
                                           (complex_pow
                                            (vector_sub y z)
                                           n)))
                                     (g y)))
                                     e) [66]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_CBALL])),3,6,8,56,59,63;
                ((\n.
                      complex_mul (a n)
                      (complex_pow (vector_sub y z) n)) sums
                 g y)
                k [67]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [sums; LIM_SEQUENTIALLY; dist]),3,6,8,56,59,66;
                ((\n.
                      complex_mul (a n)
                      (complex_pow (vector_sub y z) n)) sums
                 f y)
                k /\
                ((\n.
                      complex_mul (a n)
                      (complex_pow (vector_sub y z) n)) sums
                 g y)
                k [68]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),3,6,8,56,59,62,67;
                ?s.
                    ((\n.
                          complex_mul (a n)
                          (complex_pow (vector_sub y z) n)) sums
                     f y)
                    s /\
                    ((\n.
                          complex_mul (a n)
                          (complex_pow (vector_sub y z) n)) sums
                     g y)
                    s [69]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k:num->bool")),3,6,8,56,59,68;
                ?f' s. (f' sums f y) s /\ (f' sums g y) s [70]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n. (a:num->complex) n * (y - z) pow n")),3,6,8,56,59,69;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SERIES_UNIQUE),3,6,8,56,59,70;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_CBALL]),3,6,8,56,58;
            !x. x IN cball (z,R) ==> f x = g x [71]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:complex")),3,6,8,56,57;
            (!x. x IN cball (z,R) ==> f x = g x)
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n.
                                  N <= n
                                  ==> (!x.
                                           x IN cball (z,R)
                                           ==> real_lt
                                               (vector_norm
                                               (vector_sub
                                                (vsum (k INTER (0..n))
                                                (\i.
                                                     complex_mul (a i)
                                                     (complex_pow
                                                      (vector_sub x z)
                                                     i)))
                                               (f x)))
                                               e))) [72]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),3,6,8,56;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!x. x IN cball(z,R) ==> (f:complex->complex) x = g x") MP_TAC),3,6,8,56,71,72;
          (?l.
               !e.
                   real_lt (real_of_num 0) e
                   ==> (?N.
                            !n x.
                                N <= n /\ x IN cball (z,R)
                                ==> real_lt
                                    (vector_norm
                                    (vector_sub
                                     (vsum (k INTER (0..n))
                                     (\n.
                                          complex_mul (a n)
                                          (complex_pow (vector_sub x z)
                                          n)))
                                    (l x)))
                                    e))
          ==> (!e.
                   real_lt (real_of_num 0) e
                   ==> (?N.
                            !n.
                                N <= n
                                ==> (!x.
                                         x IN cball (z,R)
                                         ==> real_lt
                                             (vector_norm
                                             (vector_sub
                                              (vsum (k INTER (0..n))
                                              (\i.
                                                   complex_mul (a i)
                                                   (complex_pow
                                                    (vector_sub x z)
                                                   i)))
                                             (f x)))
                                             e))) [73]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "g:complex->complex"))),3,6,8,55;
          (summable k
           (\n.
                Cx
                (vector_norm
                (complex_mul (a n) (complex_pow (Cx R) n)))) /\
           (!n.
                n IN k
                ==> real
                    (Cx
                    (vector_norm
                    (complex_mul (a n) (complex_pow (Cx R) n)))) /\
                    real_le (real_of_num 0)
                    (Re
                    (Cx
                    (vector_norm
                    (complex_mul (a n) (complex_pow (Cx R) n)))))) /\
           (?N.
                !n x.
                    N <= n /\ n IN k /\ x IN cball (z,R)
                    ==> real_le
                        (vector_norm
                        (complex_mul (a n)
                        (complex_pow (vector_sub x z) n)))
                        (vector_norm
                        (Cx
                        (vector_norm
                        (complex_mul (a n) (complex_pow (Cx R) n))))))
           ==> (?l.
                    !e.
                        real_lt (real_of_num 0) e
                        ==> (?N.
                                 !n x.
                                     N <= n /\ x IN cball (z,R)
                                     ==> real_lt
                                         (vector_norm
                                         (vector_sub
                                          (vsum (k INTER (0..n))
                                          (\n.
                                               complex_mul (a n)
                                               (complex_pow
                                                (vector_sub x z)
                                               n)))
                                         (l x)))
                                         e)))
          ==> (!e.
                   real_lt (real_of_num 0) e
                   ==> (?N.
                            !n.
                                N <= n
                                ==> (!x.
                                         x IN cball (z,R)
                                         ==> real_lt
                                             (vector_norm
                                             (vector_sub
                                              (vsum (k INTER (0..n))
                                              (\i.
                                                   complex_mul (a i)
                                                   (complex_pow
                                                    (vector_sub x z)
                                                   i)))
                                             (f x)))
                                             e))) [74]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),3,6,8,54,73;
          (summable k
           (\n.
                Cx
                (vector_norm
                (complex_mul (a n) (complex_pow (Cx R) n)))) /\
           (!n.
                n IN k
                ==> real
                    ((\n.
                          Cx
                          (vector_norm
                          (complex_mul (a n) (complex_pow (Cx R) n))))
                    n) /\
                    real_le (real_of_num 0)
                    (Re
                    ((\n.
                          Cx
                          (vector_norm
                          (complex_mul (a n) (complex_pow (Cx R) n))))
                    n))) /\
           (?N.
                !n x.
                    N <= n /\ n IN k /\ (\x. x IN cball (z,R)) x
                    ==> real_le
                        (vector_norm
                        ((\w n.
                              complex_mul (a n)
                              (complex_pow (vector_sub w z) n))
                         x
                        n))
                        (vector_norm
                        ((\n.
                              Cx
                              (vector_norm
                              (complex_mul (a n)
                              (complex_pow (Cx R) n))))
                        n)))
           ==> (?l.
                    !e.
                        real_lt (real_of_num 0) e
                        ==> (?N.
                                 !n x.
                                     N <= n /\ (\x. x IN cball (z,R)) x
                                     ==> real_lt
                                         (distance
                                         (vsum (k INTER (0..n))
                                          ((\w n.
                                                complex_mul (a n)
                                                (complex_pow
                                                 (vector_sub w z)
                                                n))
                                          x),
                                          l x))
                                         e)))
          ==> (!e.
                   real_lt (real_of_num 0) e
                   ==> eventually
                       (\n.
                            !x.
                                x IN cball (z,R)
                                ==> real_lt
                                    (vector_norm
                                    (vector_sub
                                     (vsum (k INTER (0..n))
                                     (\i.
                                          complex_mul (a i)
                                          (complex_pow (vector_sub x z)
                                          i)))
                                    (f x)))
                                    e)
                       sequentially) [75]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EVENTUALLY_SEQUENTIALLY; dist])),3,6,8,74;
          !e.
              real_lt (real_of_num 0) e
              ==> eventually
                  (\n.
                       !x.
                           x IN cball (z,R)
                           ==> real_lt
                               (vector_norm
                               (vector_sub
                                (vsum (k INTER (0..n))
                                (\i.
                                     complex_mul (a i)
                                     (complex_pow (vector_sub x z) i)))
                               (f x)))
                               e)
                  sequentially [76]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\w n. (a:num->complex) n * (w - z) pow n";
     parse_term "\\n. Cx (norm (a n * Cx R pow n))";
     parse_term "\\x:complex. x IN cball(z,R)";
     parse_term "k:num->bool"] SERIES_COMPARISON_UNIFORM_COMPLEX)),3,6,8,75;
          eventually
          (\n.
               (\w.
                    vsum (k INTER (0..n))
                    (\i.
                         complex_mul (a i)
                         (complex_pow (vector_sub w z) i))) continuous_on
               cball (z,R))
          sequentially /\
          (!e.
               real_lt (real_of_num 0) e
               ==> eventually
                   (\n.
                        !x.
                            x IN cball (z,R)
                            ==> real_lt
                                (vector_norm
                                (vector_sub
                                 (vsum (k INTER (0..n))
                                 (\i.
                                      complex_mul (a i)
                                      (complex_pow (vector_sub x z) i)))
                                (f x)))
                                e)
                   sequentially) [77]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,6,8,21,76;
          ~trivial_limit sequentially /\
          eventually
          (\n.
               (\n w.
                    vsum (k INTER (0..n))
                    (\i.
                         complex_mul (a i)
                         (complex_pow (vector_sub w z) i)))
               n continuous_on
               cball (z,R))
          sequentially /\
          (!e.
               real_lt (real_of_num 0) e
               ==> eventually
                   (\n.
                        !x.
                            x IN cball (z,R)
                            ==> real_lt
                                (vector_norm
                                (vector_sub
                                 ((\n w.
                                       vsum (k INTER (0..n))
                                       (\i.
                                            complex_mul (a i)
                                            (complex_pow
                                             (vector_sub w z)
                                            i)))
                                  n
                                 x)
                                (f x)))
                                e)
                   sequentially) [78]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY])),3,6,8,77;
          ?f'.
              ~trivial_limit sequentially /\
              eventually (\n. f' n continuous_on cball (z,R))
              sequentially /\
              (!e.
                   real_lt (real_of_num 0) e
                   ==> eventually
                       (\n.
                            !x.
                                x IN cball (z,R)
                                ==> real_lt
                                    (vector_norm
                                    (vector_sub (f' n x) (f x)))
                                    e)
                       sequentially) [79]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\n w. vsum(k INTER (0..n)) (\\i. (a:num->complex) i * (w - z) pow i)")),3,6,8,78;
          f continuous_on cball (z,R) [80]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (ISPEC (parse_term "sequentially") CONTINUOUS_UNIFORM_LIMIT)),3,6,8,79;
          real_lt (distance (z,w)) r
          ==> real_lt (distance (z,w))
              (real_div (real_add r (distance (z,w))) (real_of_num 2)) [81]
            by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC NORM_ARITH),3,8;
          real_lt (distance (z,w))
          (real_div (real_add r (distance (z,w))) (real_of_num 2)) [82]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "dist(z:complex,w) < r")),3,6,8,81;
          real_lt (distance (z,w)) R [83]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXPAND_TAC "R"),3,6,8,82;
          f continuous_on cball (z,R) /\ real_lt (distance (z,w)) R [84]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,6,8,80,83;
          f continuous_on cball (z,R) /\ w IN interior (cball (z,R)) [85]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INTERIOR_CBALL; IN_BALL]),3,6,8,84;
          ?s. f continuous_on s /\ w IN interior s [86]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "cball(z:complex,R)")),3,6,8,85;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CONTINUOUS_ON_INTERIOR),3,6,8,86;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ABBREV_TAC (parse_term "R = (r + dist(z,w:complex)) / &2")),3,6,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_BALL]),3,5;
    !x. x IN ball (z,r) ==> f continuous at x [87]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "w:complex")),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_BALL]),3,87;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_BALL]),2;
|miz}));;

let POWER_SERIES_LIMIT_POINT_OF_ZEROS = Miz3_inline.prove
 (`!f c z k r s.
        &0 < r /\
        (!w. dist(w,z) < r ==> ((\i. c i * (w - z) pow i) sums f(w)) k) /\
        (!w. w IN s ==> f(w) = Cx(&0)) /\ z limit_point_of s
        ==> !i. i IN k ==> c(i) = Cx(&0)`,
  ("@binding:Multivariate/canal.ml:3787:4:POWER_SERIES_LIMIT_POINT_OF_ZEROS:0", {miz|forall f c z k r s.
    &0 < r /\
    (forall w.
         dist (w,z) < r ==> ((\i. c i * (w - z) pow i) sums f w) k) /\
    (forall w. w IN s ==> f w = Cx (&0)) /\
    z limit_point_of s
    ==> (forall i. i IN k ==> c i = Cx (&0))
proof
  let f be real^2->real^2;
  let c be num->real^2;
  let z be real^2;
  let k be num->bool;
  let r be real;
  let s be real^2->bool;
  assume &0 < r /\
  (forall w. dist (w,z) < r ==> ((\i. c i * (w - z) pow i) sums f w) k) /\
  (forall w. w IN s ==> f w = Cx (&0)) /\
  z limit_point_of s [hyp];
  now [sufficient4]
    let m be num;
    assume m IN k [hyp2];
    assume ~(c m = Cx (&0)) [hyp3];
    assume forall m'. m' IN k /\ m' < m ==> c m' = Cx (&0) [hyp4];
    thus false
    proof
      forall w.
          w IN ball (z,r) /\ ~(w = z)
          ==> ((\i. c (m + i) * (w - z) pow i) sums f w / (w - z) pow m)
              {i | m + i IN k} [fact]
      proof
        let w be real^2;
        assume w IN ball (z,r) /\ ~(w = z) [hyp9];
        exists f'.
            (forall x.
                 x IN {i | m + i IN k}
                 ==> f' x = (\i. c (m + i) * (w - z) pow i) x) /\
            (f' sums f w / (w - z) pow m) {i | m + i IN k} [sufficient37]
        proof
          take \i. (c (m + i) * (w - z) pow (m + i)) / (w - z) pow m;
          (forall x.
               m + x IN k
               ==> (c (m + x) * (w - z) pow (m + x)) / (w - z) pow m =
                   c (m + x) * (w - z) pow x) /\
          ((\i. (c (m + i) * (w - z) pow (m + i)) / (w - z) pow m) sums
           f w / (w - z) pow m)
          {i | m + i IN k} [sufficient38]
          proof
            thus forall x.
                m + x IN k
                ==> (c (m + x) * (w - z) pow (m + x)) / (w - z) pow m =
                    c (m + x) * (w - z) pow x
            proof
              let x be num;
              assume m + x IN k [hyp10];
              (w - z) pow ((m + x) - m) = (w - z) pow x [sufficient54] by (AP_TERM_TAC THEN ARITH_TAC), hyp, hyp2, hyp3, hyp4, hyp9, hyp10;
              (w - z) pow (m + x) / (w - z) pow m = (w - z) pow x [sufficient53] by ASM_SIMP_TAC [COMPLEX_DIV_POW2; COMPLEX_SUB_0; LE_ADD], hyp, hyp2, hyp3, hyp4, hyp9, hyp10, sufficient54;
              (w - z) pow (m + x) * inv ((w - z) pow m) = (w - z) pow x [sufficient52] by REWRITE_TAC [GSYM complex_div], sufficient53;
              c (m + x) * (w - z) pow (m + x) * inv ((w - z) pow m) =
              c (m + x) * (w - z) pow x [sufficient51] by AP_TERM_TAC, sufficient52;
            qed by REWRITE_TAC [complex_div; GSYM COMPLEX_MUL_ASSOC], sufficient51;
            thus ((\i. (c (m + i) * (w - z) pow (m + i)) / (w - z) pow m) sums
             f w / (w - z) pow m)
            {i | m + i IN k}
            proof
              ((\i. c i * (w - z) pow i) sums f w) k [first4] by ASM_MESON_TAC [IN_BALL; DIST_SYM], hyp, hyp2, hyp3, hyp4, hyp9;
              ((\i. c i * (w - z) pow i) sums f w) k
              ==> ((\i. c i * (w - z) pow i) sums f w)
                  {y | exists x. m + x IN k /\ y = m + x} [second4]
              proof
                now [sufficient47]
                  let i be num;
                  thus i IN (:num)
                  ==> (\n. if n IN k then (\i. c i * (w - z) pow i) n else vec 0) i =
                      (\n.
                           if n IN {y | exists x. m + x IN k /\ y = m + x}
                           then (\i. c i * (w - z) pow i) n
                           else vec 0)
                      i
                  proof
                    (if i IN k then c i * (w - z) pow i else vec 0) =
                    (if i IN k /\ m <= i then c i * (w - z) pow i else vec 0) [sufficient49]
                    proof
                      cases;
                      suppose i IN k [case_hyp3];
                        c i * (w - z) pow i = (if m <= i then c i * (w - z) pow i else vec 0) [sufficient50]
                        proof
                          cases;
                          suppose m <= i [case_hyp4];
                          qed by REWRITE_TAC, case_hyp4;
                          suppose ~(m <= i) [case_hyp5];
                            c i * (w - z) pow i = vec 0 [reduced] by (ASM_REWRITE_TAC [COMPLEX_VEC_0; COMPLEX_ENTIRE] THEN ASM_MESON_TAC [NOT_LE]), hyp, hyp2, hyp3, hyp4, hyp9, case_hyp3, case_hyp5;
                          qed by REWRITE_TAC, case_hyp5, reduced;
                        end;
                      qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp9, case_hyp3, sufficient50;
                      suppose ~(i IN k) [case_hyp6];
                      qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp9, case_hyp6;
                    end;
                    (if i IN k then c i * (w - z) pow i else vec 0) =
                    (if exists x. m + x IN k /\ i = m + x
                     then c i * (w - z) pow i
                     else vec 0) [sufficient48] by REWRITE_TAC
                      [GSYM LE_EXISTS;
                      MESON []
                        `(?x. f x IN k /\ y = f x) <=> y IN k /\ (?x. y = f x)`], sufficient49;
                  qed by REWRITE_TAC [IN_UNIV; IN_ELIM_THM], sufficient48;
                end;
                forall x.
                    x IN (:num)
                    ==> (\n. if n IN k then (\i. c i * (w - z) pow i) n else vec 0) x =
                        (\n.
                             if n IN {y | exists x. m + x IN k /\ y = m + x}
                             then (\i. c i * (w - z) pow i) n
                             else vec 0)
                        x [sufficient46] by X_GEN_TAC `i:num`, hyp, hyp2, hyp3, hyp4, hyp9, sufficient47;
                ((\n. if n IN k then (\i. c i * (w - z) pow i) n else vec 0) sums f w)
                (:num)
                ==> ((\n.
                          if n IN {y | exists x. m + x IN k /\ y = m + x}
                          then (\i. c i * (w - z) pow i) n
                          else vec 0) sums
                     f w)
                    (:num) [sufficient45] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] SUMS_EQ), sufficient46;
              qed by ONCE_REWRITE_TAC [GSYM SERIES_RESTRICT], sufficient45;
              ((\i. c i * (w - z) pow i) sums f w)
              {y | exists x. m + x IN k /\ y = m + x} [sufficient44] by SUBGOAL_THEN
                `((\i. c i * (w - z) pow i) sums (f:complex->complex) w) k`
                MP_TAC, hyp, hyp2, hyp3, hyp4, hyp9, first4, second4;
              ((\i. c i * (w - z) pow i) sums f w)
              (IMAGE (\i. m + i) {i | m + i IN k}) [sufficient43] by REWRITE_TAC [IMAGE; IN_ELIM_THM], sufficient44;
              (((\x. c (m + x) * (w - z) pow (m + x)) sums f w) {i | m + i IN k} <=>
               ((\i. c i * (w - z) pow i) sums f w)
               (IMAGE (\i. m + i) {i | m + i IN k}))
              ==> ((\i. c (m + i) * (w - z) pow (m + i)) sums f w) {i | m + i IN k} [sufficient42] by DISCH_THEN SUBST1_TAC, hyp, hyp2, hyp3, hyp4, hyp9, sufficient43;
              (((\x. (\i. c i * (w - z) pow i) (m + x)) sums f w) {i | m + i IN k} <=>
               ((\i. c i * (w - z) pow i) sums f w)
               (IMAGE (\i. m + i) {i | m + i IN k}))
              ==> ((\i. c (m + i) * (w - z) pow (m + i)) sums f w) {i | m + i IN k} [sufficient41] by REWRITE_TAC [], sufficient42;
              ((\i. c (m + i) * (w - z) pow (m + i)) sums f w) {i | m + i IN k} [sufficient40] by MP_TAC
                (ISPECL
                   [`m:num`;
                   `\i. (c:num->complex) i * (w - z) pow i`;
                   `(f:complex->complex) w`;
                   `{i:num | m + i IN k}`]
                   (ONCE_REWRITE_RULE [ADD_SYM] SUMS_REINDEX_GEN)), hyp, hyp2, hyp3, hyp4, hyp9, sufficient41;
              ((\i. (c (m + i) * (w - z) pow (m + i)) * inv ((w - z) pow m)) sums
               f w * inv ((w - z) pow m))
              {i | m + i IN k} [sufficient39] by MATCH_MP_TAC SERIES_COMPLEX_RMUL, sufficient40;
            qed by REWRITE_TAC [complex_div], sufficient39;
          end;
        qed by REWRITE_TAC [IN_ELIM_THM], sufficient38;
      qed by MATCH_MP_TAC SUMS_EQ, sufficient37;
      ((\i. c (m + i) * (z - z) pow i) sums
       vsum {0} (\i. c (m + i) * (z - z) pow i))
      {i | m + i IN k} [first]
      proof
        exists s.
            FINITE s /\
            s SUBSET {i | m + i IN k} /\
            (forall x. ~(x IN s) ==> (\i. c (m + i) * (z - z) pow i) x = vec 0) /\
            vsum s (\i. c (m + i) * (z - z) pow i) =
            vsum {0} (\i. c (m + i) * (z - z) pow i) [sufficient5]
        proof
          take {0};
          m + 0 IN k /\
          (forall x. ~(x = 0) ==> c (m + x) * (z - z) pow x = vec 0) [sufficient6] by (ASM_REWRITE_TAC [ADD_CLAUSES; COMPLEX_VEC_0; COMPLEX_ENTIRE] THEN SIMP_TAC [COMPLEX_SUB_REFL; COMPLEX_POW_EQ_0]), hyp, hyp2, hyp3, hyp4, fact;
        qed by REWRITE_TAC [FINITE_SING; SING_SUBSET; IN_ELIM_THM; IN_SING], sufficient6;
      qed by MATCH_MP_TAC SERIES_VSUM, sufficient5;
      ((\i. c (m + i) * (z - z) pow i) sums
       vsum {0} (\i. c (m + i) * (z - z) pow i))
      {i | m + i IN k}
      ==> false [second]
      proof
        now [sufficient8]
          assume ((\i. c (m + i) * (z - z) pow i) sums c m) {i | m + i IN k} [hyp5];
          thus false
          proof
            forall w.
                w IN ball (z,r)
                ==> summable {i | m + i IN k} (\i. c (m + i) * (w - z) pow i) [first2]
            proof
              let w be real^2;
              assume w IN ball (z,r) [hyp6];
              exists l. ((\i. c (m + i) * (w - z) pow i) sums l) {i | m + i IN k} [sufficient9]
              proof
                cases;
                suppose w = z [case_hyp];
                qed by ASM_MESON_TAC [], hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp6, case_hyp;
                suppose ~(w = z) [case_hyp2];
                qed by ASM_MESON_TAC [], hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp6, case_hyp2;
              end;
            qed by REWRITE_TAC [summable], sufficient9;
            (forall w.
                 w IN ball (z,r)
                 ==> summable {i | m + i IN k} (\i. c (m + i) * (w - z) pow i))
            ==> false [second2]
            proof
              now [sufficient11]
                let g be real^2->real^2;
                assume forall w.
                    w IN ball (z,r)
                    ==> ((\i. c (m + i) * (w - z) pow i) sums g w) {i | m + i IN k} [hyp7];
                thus false
                proof
                  g continuous_on ball (z,r) [fact2]
                  proof
                    exists a k.
                        forall w.
                            w IN ball (z,r) ==> ((\n. a n * (w - z) pow n) sums g w) k [sufficient36] by ASM_MESON_TAC [], hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp7;
                  qed by MATCH_MP_TAC POWER_SERIES_CONTINUOUS, sufficient36;
                  forall x.
                      x IN closure ((s INTER cball (z,r / &2)) DELETE z)
                      ==> g x IN {Cx (&0)} [first3]
                  proof
                    g continuous_on closure ((s INTER cball (z,r / &2)) DELETE z) /\
                    (forall x. x IN (s INTER cball (z,r / &2)) DELETE z ==> g x = Cx (&0)) [sufficient13]
                    proof
                      thus g continuous_on closure ((s INTER cball (z,r / &2)) DELETE z)
                      proof
                        closure (cball (z,r / &2)) SUBSET ball (z,r) [sufficient25] by (SIMP_TAC [CLOSURE_CLOSED; CLOSED_CBALL; SUBSET_BALLS; DIST_REFL] THEN ASM_REAL_ARITH_TAC), hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp7;
                        closure ((s INTER cball (z,r / &2)) DELETE z) SUBSET
                        closure (cball (z,r / &2)) /\
                        closure (cball (z,r / &2)) SUBSET ball (z,r) [sufficient24] by SIMP_TAC
                          [SUBSET_CLOSURE;
                          INTER_SUBSET;
                          SET_RULE `s SUBSET t ==> (s DELETE z) SUBSET t`], hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp7, sufficient25;
                        closure ((s INTER cball (z,r / &2)) DELETE z) SUBSET ball (z,r) [sufficient23] by TRANS_TAC SUBSET_TRANS `closure(cball(z:complex,r / &2))`, hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp7, sufficient24;
                      qed by FIRST_X_ASSUM
                        ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] CONTINUOUS_ON_SUBSET))), hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp7, fact2, sufficient23;
                      thus forall x. x IN (s INTER cball (z,r / &2)) DELETE z ==> g x = Cx (&0)
                      proof
                        now [sufficient14]
                          let w be real^2;
                          thus w IN (s INTER cball (z,r / &2)) DELETE z ==> g w = Cx (&0)
                          proof
                            (w IN s /\ w IN cball (z,r / &2)) /\ ~(w = z) ==> g w = Cx (&0) [sufficient15]
                            proof
                              assume (w IN s /\ w IN cball (z,r / &2)) /\ ~(w = z) [hyp8];
                              exists f' s. (f' sums g w) s /\ (f' sums f w / (w - z) pow m) s [sufficient17]
                              proof
                                take \i. c (m + i) * (w - z) pow i;
                                take {i | m + i IN k};
                                thus ((\i. c (m + i) * (w - z) pow i) sums g w) {i | m + i IN k}
                                proof
                                  w IN cball (z,r / &2) ==> w IN ball (z,r) [sufficient22] by (REWRITE_TAC [IN_CBALL; IN_BALL] THEN ASM_REAL_ARITH_TAC), hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp7, fact2, hyp8;
                                  w IN ball (z,r) [sufficient21] by MATCH_MP_TAC, sufficient22, hyp8;
                                qed by FIRST_ASSUM MATCH_MP_TAC, hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp7, fact2, hyp8, sufficient21;
                                thus ((\i. c (m + i) * (w - z) pow i) sums f w / (w - z) pow m)
                                {i | m + i IN k}
                                proof
                                  w IN cball (z,r / &2) ==> w IN ball (z,r) [sufficient20] by (REWRITE_TAC [IN_CBALL; IN_BALL] THEN ASM_REAL_ARITH_TAC), hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp7, fact2, hyp8;
                                  w IN ball (z,r) [sufficient19] by MATCH_MP_TAC, sufficient20, hyp8;
                                  w IN ball (z,r) /\ ~(w = z) [sufficient18] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp7, fact2, hyp8, sufficient19;
                                qed by FIRST_ASSUM MATCH_MP_TAC, hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp7, fact2, hyp8, sufficient18;
                              end;
                              g w = f w / (w - z) pow m [sufficient16] by MATCH_MP_TAC SERIES_UNIQUE, sufficient17;
                            qed by SUBGOAL_THEN `(g:complex->complex) w = f w / (w - z) pow m`
                              (fun th -> ASM_SIMP_TAC [COMPLEX_DIV_EQ_0; th]), hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp7, fact2, hyp8, sufficient16;
                          qed by REWRITE_TAC [IN_INTER; IN_DELETE], sufficient15;
                        end;
                      qed by X_GEN_TAC `w:complex`, hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp7, fact2, sufficient14;
                    end;
                    closed {Cx (&0)} /\
                    g continuous_on closure ((s INTER cball (z,r / &2)) DELETE z) /\
                    (forall x.
                         x IN (s INTER cball (z,r / &2)) DELETE z ==> g x IN {Cx (&0)}) [sufficient12] by REWRITE_TAC [CLOSED_SING; IN_SING], sufficient13;
                  qed by MATCH_MP_TAC FORALL_IN_CLOSURE, sufficient12;
                  (forall x.
                       x IN closure ((s INTER cball (z,r / &2)) DELETE z)
                       ==> g x IN {Cx (&0)})
                  ==> false [second3]
                  proof
                    z limit_point_of s INTER cball (z,r / &2) /\ ~(g z = Cx (&0)) [sufficient27]
                    proof
                      thus z limit_point_of s INTER cball (z,r / &2)
                      proof
                        now [sufficient35]
                          let e be real;
                          thus (&0 < min (r / &2) e ==> INFINITE (s INTER cball (z,min (r / &2) e)))
                          ==> &0 < e
                          ==> INFINITE (s INTER cball (z,min (r / &2) e)) by ASM_REWRITE_TAC [REAL_HALF; REAL_LT_MIN], hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp7, fact2;
                        end;
                        (forall e. &0 < e ==> INFINITE (s INTER cball (z,e)))
                        ==> (forall e. &0 < e ==> INFINITE (s INTER cball (z,min (r / &2) e))) [sufficient34] by DISCH_THEN
                          (fun th ->
                             then_ (X_GEN_TAC `e:real`)
                               (MP_TAC (SPEC `min (r / &2) e` th))), hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp7, fact2, sufficient35;
                        (forall e. &0 < e ==> INFINITE (s INTER cball (z,e)))
                        ==> (forall e.
                                 &0 < e
                                 ==> INFINITE (s INTER cball (z,r / &2) INTER cball (z,e))) [sufficient33] by REWRITE_TAC [GSYM CBALL_MIN_INTER], sufficient34;
                        z limit_point_of s ==> z limit_point_of s INTER cball (z,r / &2) [sufficient32] by REWRITE_TAC [LIMPT_INFINITE_CBALL; INTER_ASSOC], sufficient33;
                      qed by MATCH_MP_TAC, sufficient32, hyp;
                      thus ~(g z = Cx (&0))
                      proof
                        exists f s. (f sums g z) s /\ (f sums c m) s [sufficient29]
                        proof
                          take \i. c (m + i) * (z - z) pow i;
                          take {i | m + i IN k};
                          z IN ball (z,r) [sufficient31] by ASM_REWRITE_TAC [CENTRE_IN_BALL], hyp, hyp2, hyp3, hyp4, fact, hyp5, fact2;
                          ((\i. c (m + i) * (z - z) pow i) sums g z) {i | m + i IN k} [sufficient30] by FIRST_X_ASSUM MATCH_MP_TAC, hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp7, fact2, sufficient31;
                        qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp7, fact2, sufficient30;
                        g z = c m [sufficient28] by MATCH_MP_TAC SERIES_UNIQUE, sufficient29;
                      qed by SUBGOAL_THEN `(g:complex->complex) z = c(m:num)`
                        (fun th -> ASM_REWRITE_TAC [th]), hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp7, fact2, sufficient28;
                    end;
                    (z IN closure ((s INTER cball (z,r / &2)) DELETE z)
                     ==> g z IN {Cx (&0)})
                    ==> false [sufficient26] by REWRITE_TAC [IN_CLOSURE_DELETE; NOT_IMP; IN_SING], sufficient27;
                  qed by DISCH_THEN ((o) MP_TAC (SPEC `z:complex`)), hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp7, fact2, sufficient26;
                qed by SUBGOAL_THEN
                  `!x. x IN closure((s INTER cball(z,r / &2)) DELETE z)
                        ==> (g:complex->complex) x IN {Cx(&0)}`
                  MP_TAC, hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp7, fact2, first3, second3;
              end;
              ~(exists l.
                    forall w.
                        w IN ball (z,r)
                        ==> ((\i. c (m + i) * (w - z) pow i) sums l w)
                            {i | m + i IN k}) [sufficient10] by DISCH_THEN (X_CHOOSE_TAC `g:complex->complex`), hyp, hyp2, hyp3, hyp4, fact, hyp5, sufficient11;
            qed by REWRITE_TAC [summable; RIGHT_IMP_EXISTS_THM; SKOLEM_THM], sufficient10;
          qed by SUBGOAL_THEN
            `!w. w IN ball(z,r)
                  ==> summable {i | m + i IN k} (\i. c(m + i) * (w - z) pow i)`
            MP_TAC, hyp, hyp2, hyp3, hyp4, fact, hyp5, first2, second2;
        end;
        ~((\i. c (m + i) * (z - z) pow i) sums c m) {i | m + i IN k} [sufficient7] by DISCH_TAC, hyp, hyp2, hyp3, hyp4, fact, sufficient8;
      qed by REWRITE_TAC [VSUM_SING; complex_pow; ADD_CLAUSES; COMPLEX_MUL_RID], sufficient7;
    qed by SUBGOAL_THEN
      `((\i. c(m + i) * (z - z) pow i) sums
         vsum {0} (\i. c(m + i) * (z - z) pow i))
        {i | m + i IN k}`
      MP_TAC, hyp, hyp2, hyp3, hyp4, fact, first, second;
  end;
  ~(exists i.
        (i IN k /\ ~(c i = Cx (&0))) /\
        (forall m. m IN k /\ m < i ==> c m = Cx (&0))) [sufficient3] by DISCH_THEN (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC), hyp, sufficient4;
  ~(exists i.
        (i IN k /\ ~(c i = Cx (&0))) /\
        (forall m. m < i ==> ~(m IN k /\ ~(c m = Cx (&0))))) [sufficient2] by REWRITE_TAC [TAUT `(p ==> ~(q /\ ~r)) <=> q /\ p ==> r`], sufficient3;
  ~(exists i. i IN k /\ ~(c i = Cx (&0))) [sufficient] by GEN_REWRITE_TAC RAND_CONV [num_WOP], hyp, sufficient2;
qed by ONCE_REWRITE_TAC
  [MESON [] `(!x. P x ==> Q x) <=> ~(?x. P x /\ ~Q x)`], sufficient;
|miz}));;

let POWER_SERIES_UNIQUE = Miz3_inline.prove
 (`!f g c d k r s t z.
        &0 < r /\ &0 < s /\
        (!w. w IN ball(z,r) ==> ((\i. c i * (w - z) pow i) sums f w) k) /\
        (!w. w IN ball(z,s) ==> ((\i. d i * (w - z) pow i) sums g w) k) /\
        (!w. w IN t ==> f w = g w) /\
        z limit_point_of t
        ==> (!i. i IN k ==> c i = d i)`,
  ("@binding:Multivariate/canal.ml:3891:4:POWER_SERIES_UNIQUE:0", {miz|forall f g c d k r s t z.
    &0 < r /\
    &0 < s /\
    (forall w.
         w IN ball (z,r) ==> ((\i. c i * (w - z) pow i) sums f w) k) /\
    (forall w.
         w IN ball (z,s) ==> ((\i. d i * (w - z) pow i) sums g w) k) /\
    (forall w. w IN t ==> f w = g w) /\
    z limit_point_of t
    ==> (forall i. i IN k ==> c i = d i)
proof
  let f g be real^2->real^2;
  let c d be num->real^2;
  let k be num->bool;
  let r s be real;
  let t be real^2->bool;
  let z be real^2;
  assume &0 < r /\
  &0 < s /\
  (forall w. w IN ball (z,r) ==> ((\i. c i * (w - z) pow i) sums f w) k) /\
  (forall w. w IN ball (z,s) ==> ((\i. d i * (w - z) pow i) sums g w) k) /\
  (forall w. w IN t ==> f w = g w) /\
  z limit_point_of t [hyp];
  forall w.
      w IN ball (z,r) /\ w IN ball (z,s)
      ==> ((\i. (c i - d i) * (w - z) pow i) sums f w - g w) k [sufficient6] by (REWRITE_TAC [COMPLEX_SUB_RDISTRIB] THEN ASM_SIMP_TAC [SERIES_SUB]), hyp;
  &0 < min r s /\
  (forall w.
       w IN ball (z,r) /\ w IN ball (z,s)
       ==> ((\i. (c i - d i) * (w - z) pow i) sums f w - g w) k) /\
  (forall w. w IN t ==> f w - g w = Cx (&0)) [sufficient5] by ASM_REWRITE_TAC [REAL_LT_MIN; COMPLEX_SUB_0], hyp, sufficient6;
  &0 < min r s /\
  (forall w.
       dist (z,w) < min r s
       ==> ((\i. (c i - d i) * (w - z) pow i) sums f w - g w) k) /\
  (forall w. w IN t ==> f w - g w = Cx (&0)) /\
  z limit_point_of t [sufficient4] by ASM_REWRITE_TAC [GSYM IN_BALL; BALL_MIN_INTER; IN_INTER], hyp, sufficient5;
  &0 < min r s /\
  (forall w.
       dist (w,z) < min r s
       ==> ((\i. (c i - d i) * (w - z) pow i) sums (\z. f z - g z) w) k) /\
  (forall w. w IN t ==> (\z. f z - g z) w = Cx (&0)) /\
  z limit_point_of t [sufficient3] by ONCE_REWRITE_TAC [DIST_SYM], sufficient4;
  exists f z r s.
      &0 < r /\
      (forall w.
           dist (w,z) < r
           ==> ((\i. (c i - d i) * (w - z) pow i) sums f w) k) /\
      (forall w. w IN s ==> f w = Cx (&0)) /\
      z limit_point_of s [sufficient2] by MAP_EVERY EXISTS_TAC
    [`\z. (f:complex->complex) z - g z`;
    `z:complex`;
    `min r s:real`;
    `t:complex->bool`], hyp, sufficient3;
  forall i. i IN k ==> c i - d i = Cx (&0) [sufficient] by MATCH_MP_TAC POWER_SERIES_LIMIT_POINT_OF_ZEROS, sufficient2;
qed by ONCE_REWRITE_TAC [GSYM COMPLEX_SUB_0], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The only endomorphisms of C that are measurable or map R into R are the   *)
(* obvious ones. Hence such an automorphism is the identity or conjugation.  *)
(* ------------------------------------------------------------------------- *)

let MEASURABLE_COMPLEX_ENDOMORPHISM = Miz3_inline.prove
 (`!f:complex->complex.
        f measurable_on (:complex) /\
        (!x y. f(x + y) = f x + f y) /\
        (!x y. f(x * y) = f x * f y) <=>
        f = (\x. Cx(&0)) \/ f = I \/ f = cnj`,
  ("@binding:Multivariate/canal.ml:3915:4:MEASURABLE_COMPLEX_ENDOMORPHISM:0", {miz|!f.
    (f measurable_on (:real^2) /\
     (!x y. f (vector_add x y) = vector_add (f x) (f y)) /\
     (!x y. f (complex_mul x y) = complex_mul (f x) (f y))) =
    (f = (\x. Cx (real_of_num 0)) \/ f = I \/ f = cnj) [1]
proof
  let f be real^2->real^2;
  (!x y. f (complex_mul x y) = complex_mul (f x) (f y))
  ==> (!x y. f (vector_add x y) = vector_add (f x) (f y))
  ==> f measurable_on (:real^2)
  ==> f = (\x. Cx (real_of_num 0)) \/ f = I \/ f = cnj [2]
  proof
    assume !x y. f (complex_mul x y) = complex_mul (f x) (f y) [3];
    assume !x y. f (vector_add x y) = vector_add (f x) (f y) [4];
    assume f measurable_on (:real^2) [5];
    linear f [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [MEASURABLE_ADDITIVE_IMP_LINEAR]),5,4,3;
    linear f ==> f = (\x. Cx (real_of_num 0)) \/ f = I \/ f = cnj [7]
    proof
      assume linear f [8];
      ~(f = (\x. Cx (real_of_num 0))) ==> f = I \/ f = cnj [9]
      proof
        assume ~(f = (\x. Cx (real_of_num 0))) [10];
        !z. ~(f z = Cx (real_of_num 0)) ==> (!x. real x ==> f x = x) [11]
        proof
          let z be real^2;
          ~(f z = Cx (real_of_num 0)) ==> (!x. real x ==> f x = x) [12]
          proof
            assume ~(f z = Cx (real_of_num 0)) [13];
            !x. real x ==> f x = x [14]
            proof
              let x be real^2;
              real x ==> f x = x [15]
              proof
                assume real x [16];
                Cx (Re x) = x
                ==> f (complex_mul (Cx (Re x)) z) =
                    complex_mul (Cx (Re x)) (f z)
                ==> f x = x [17]
                proof
                  assume Cx (Re x) = x [18];
                  ~(f z = Cx (real_of_num 0))
                  ==> complex_mul (f x) (f z) = complex_mul x (f z)
                  ==> f x = x [19]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (CONV_TAC COMPLEX_RING),5,4,3,18;
                  complex_mul (f x) (f z) = complex_mul x (f z)
                  ==> f x = x [20]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(f(z:complex) = Cx(&0))")),5,4,3,13,18,19;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,13,18,20;
                f (complex_mul (Cx (Re x)) z) =
                complex_mul (Cx (Re x)) (f z)
                ==> f x = x [21]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [REAL])),5,4,3,13,16,17;
                (!c x.
                     f (complex_mul (Cx c) x) =
                     complex_mul (Cx c) (f x))
                ==> f x = x [22]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "Re x"; parse_term "z:complex"]))),5,4,3,13,16,21;
                (!c x. f (c % x) = c % f x) ==> f x = x [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_CMUL]),5,4,3,13,16,22;
                (!x y. f (vector_add x y) = vector_add (f x) (f y)) /\
                (!c x. f (c % x) = c % f x)
                ==> f x = x [24]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT2)),5,4,3,13,16,23;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [linear]))),5,4,3,8,13,16,24;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,8,13,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "x:complex")),5,4,3,8,13,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,8,12;
        !x. ~(f x = Cx (real_of_num 0)) ==> (!x. real x ==> f x = x) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:complex")),5,4,3,8,11;
        ~(!x. f x = (\x. Cx (real_of_num 0)) x)
        ==> (!x. real x ==> f x = x) [26]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; LEFT_IMP_EXISTS_THM])),5,4,3,8,25;
        !x. real x ==> f x = x [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [FUN_EQ_THM]))),5,4,3,8,10,26;
        (!x. real x ==> f x = x) ==> f = I \/ f = cnj [28]
        proof
          assume !x. real x ==> f x = x [29];
          complex_mul (f ii) (f ii) = vector_neg (Cx (real_of_num 1)) [30]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [REAL_NEG; REAL_CX; COMPLEX_RING (parse_term "ii * ii = --Cx(&1)")]),5,4,3,8,10,29;
          f ii = ii \/ f ii = vector_neg ii [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [COMPLEX_RING (parse_term "z = ii \\/ z = --ii <=> z * z = --Cx(&1)")]),5,4,3,8,10,29,30;
          f ii = ii ==> f = I [32]
          proof
            assume f ii = ii [33];
            !z. f z = I z [34]
            proof
              let z be real^2;
              vector_add (f (Cx (Re z)))
              (complex_mul ii (f (Cx (Im z)))) =
              vector_add (Cx (Re z)) (complex_mul ii (Cx (Im z))) [35]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_CX]),5,4,3,8,10,29,33;
              f (vector_add (Cx (Re z)) (complex_mul ii (Cx (Im z)))) =
              I (vector_add (Cx (Re z)) (complex_mul ii (Cx (Im z)))) [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [I_THM; CNJ_ADD; CNJ_MUL; CNJ_CX; CNJ_II]),5,4,3,8,10,29,33,35;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (SPEC (parse_term "z:complex") COMPLEX_EXPAND)),5,4,3,8,10,29,33,36;
            !x. f x = I x [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:complex")),5,4,3,8,10,29,33,34;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),5,4,3,8,10,29,33,37;
          f ii = vector_neg ii ==> f = cnj [38]
          proof
            assume f ii = vector_neg ii [39];
            !z. f z = cnj z [40]
            proof
              let z be real^2;
              vector_add (f (Cx (Re z)))
              (complex_mul (vector_neg ii) (f (Cx (Im z)))) =
              vector_add (Cx (Re z))
              (complex_mul (vector_neg ii) (Cx (Im z))) [41]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_CX]),5,4,3,8,10,29,39;
              f (vector_add (Cx (Re z)) (complex_mul ii (Cx (Im z)))) =
              cnj (vector_add (Cx (Re z)) (complex_mul ii (Cx (Im z)))) [42]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [I_THM; CNJ_ADD; CNJ_MUL; CNJ_CX; CNJ_II]),5,4,3,8,10,29,39,41;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (SPEC (parse_term "z:complex") COMPLEX_EXPAND)),5,4,3,8,10,29,39,42;
            !x. f x = cnj x [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:complex")),5,4,3,8,10,29,39,40;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),5,4,3,8,10,29,39,43;
          (f ii = ii ==> f = I) /\ (f ii = vector_neg ii ==> f = cnj) [44]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),5,4,3,8,10,29,32,38;
          f ii = ii \/ f ii = vector_neg ii ==> f = I \/ f = cnj [45]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_OR),5,4,3,8,10,29,44;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "f(ii) = ii \\/ f(ii) = --ii") MP_TAC),5,4,3,8,10,29,31,45;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x. real x ==> f x = x") ASSUME_TAC),5,4,3,8,10,27,28;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "p \\/ q <=> ~p ==> q")]),5,4,3,8,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "linear(f:complex->complex)") ASSUME_TAC),5,4,3,6,7;
  f measurable_on (:real^2) /\
  (!x y. f (vector_add x y) = vector_add (f x) (f y)) /\
  (!x y. f (complex_mul x y) = complex_mul (f x) (f y))
  ==> f = (\x. Cx (real_of_num 0)) \/ f = I \/ f = cnj [46]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  f = (\x. Cx (real_of_num 0))
  ==> f measurable_on (:real^2) /\
      (!x y. f (vector_add x y) = vector_add (f x) (f y)) /\
      (!x y. f (complex_mul x y) = complex_mul (f x) (f y)) [47]
  proof
    assume f = (\x. Cx (real_of_num 0)) [48];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [MEASURABLE_ON_CONST;
  COMPLEX_MUL_LZERO;
  COMPLEX_ADD_LID;
  I_THM;
  CNJ_ADD;
  CNJ_MUL]),48;
  f = I
  ==> f measurable_on (:real^2) /\
      (!x y. f (vector_add x y) = vector_add (f x) (f y)) /\
      (!x y. f (complex_mul x y) = complex_mul (f x) (f y)) [49]
  proof
    assume f = I [50];
    (linear :(real^2->real^2)->bool) I [51]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LINEAR_CNJ; LINEAR_I]),50;
    I continuous_on (:real^2) [52]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC LINEAR_CONTINUOUS_ON),50,51;
    I measurable_on (:real^2) [53]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON),50,52;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [MEASURABLE_ON_CONST;
  COMPLEX_MUL_LZERO;
  COMPLEX_ADD_LID;
  I_THM;
  CNJ_ADD;
  CNJ_MUL]),50,53;
  f = cnj
  ==> f measurable_on (:real^2) /\
      (!x y. f (vector_add x y) = vector_add (f x) (f y)) /\
      (!x y. f (complex_mul x y) = complex_mul (f x) (f y)) [54]
  proof
    assume f = cnj [55];
    linear cnj [56]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LINEAR_CNJ; LINEAR_I]),55;
    cnj continuous_on (:real^2) [57]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC LINEAR_CONTINUOUS_ON),55,56;
    cnj measurable_on (:real^2) [58]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON),55,57;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [MEASURABLE_ON_CONST;
  COMPLEX_MUL_LZERO;
  COMPLEX_ADD_LID;
  I_THM;
  CNJ_ADD;
  CNJ_MUL]),55,58;
  f = (\x. Cx (real_of_num 0)) \/ f = I \/ f = cnj
  ==> f measurable_on (:real^2) /\
      (!x y. f (vector_add x y) = vector_add (f x) (f y)) /\
      (!x y. f (complex_mul x y) = complex_mul (f x) (f y)) [59]
    by MIZ3_HOL_BRANCHES [] 3 (STRIP_TAC),47,49,54;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),46,59;
|miz}));;

let REAL_COMPLEX_ENDOMORPHISM = Miz3_inline.prove
 (`!f:complex->complex.
        IMAGE f real SUBSET real /\
        (!x y. f(x + y) = f x + f y) /\
        (!x y. f(x * y) = f x * f y) <=>
        f = (\x. Cx(&0)) \/ f = I \/ f = cnj`,
  ("@binding:Multivariate/canal.ml:3954:4:REAL_COMPLEX_ENDOMORPHISM:0", {miz|!f.
    (IMAGE f real SUBSET real /\
     (!x y. f (vector_add x y) = vector_add (f x) (f y)) /\
     (!x y. f (complex_mul x y) = complex_mul (f x) (f y))) =
    (f = (\x. Cx (real_of_num 0)) \/ f = I \/ f = cnj) [1]
proof
  let f be real^2->real^2;
  (!x y. f (complex_mul x y) = complex_mul (f x) (f y))
  ==> (!x y. f (vector_add x y) = vector_add (f x) (f y))
  ==> IMAGE f real SUBSET real
  ==> f = (\x. Cx (real_of_num 0)) \/ f = I \/ f = cnj [2]
  proof
    assume !x y. f (complex_mul x y) = complex_mul (f x) (f y) [3];
    assume !x y. f (vector_add x y) = vector_add (f x) (f y) [4];
    assume IMAGE f real SUBSET real [5];
    ~(f = (\x. Cx (real_of_num 0))) ==> f = I \/ f = cnj [6]
    proof
      assume ~(f = (\x. Cx (real_of_num 0))) [7];
      f (Cx (real_of_num 0)) = Cx (real_of_num 0) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [COMPLEX_RING (parse_term "z = Cx(&0) <=> z + w = w")]),5,4,3,7;
      !n.
          f (Cx (real_of_num n)) = Cx (real_of_num n)
          ==> f (Cx (real_of_num (SUC n))) = Cx (real_of_num (SUC n)) [9]
      proof
        let n be num;
        assume f (Cx (real_of_num n)) = Cx (real_of_num n) [10];
        !z.
            ~(f z = Cx (real_of_num 0))
            ==> vector_add (Cx (real_of_num n))
                (f (Cx (real_of_num 1))) =
                vector_add (Cx (real_of_num n)) (Cx (real_of_num 1)) [11]
        proof
          let z be real^2;
          ~(f z = Cx (real_of_num 0))
          ==> vector_add (Cx (real_of_num n)) (f (Cx (real_of_num 1))) =
              vector_add (Cx (real_of_num n)) (Cx (real_of_num 1)) [12]
          proof
            assume ~(f z = Cx (real_of_num 0)) [13];
            f (Cx (real_of_num 1)) = Cx (real_of_num 1) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC
  [COMPLEX_RING (parse_term "w * z = w <=> w = Cx(&0) \\/ z = Cx(&1)")]),5,4,3,10,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,10,13,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,10,12;
        !x.
            ~(f x = Cx (real_of_num 0))
            ==> vector_add (Cx (real_of_num n))
                (f (Cx (real_of_num 1))) =
                vector_add (Cx (real_of_num n)) (Cx (real_of_num 1)) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:complex")),5,4,3,10,11;
        ~(!x. f x = (\x. Cx (real_of_num 0)) x)
        ==> vector_add (Cx (real_of_num n)) (f (Cx (real_of_num 1))) =
            vector_add (Cx (real_of_num n)) (Cx (real_of_num 1)) [16]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; LEFT_IMP_EXISTS_THM])),5,4,3,10,15;
        vector_add (Cx (real_of_num n)) (f (Cx (real_of_num 1))) =
        vector_add (Cx (real_of_num n)) (Cx (real_of_num 1)) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [FUN_EQ_THM]))),5,4,3,7,10,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_OF_NUM_SUC; CX_ADD]),5,4,3,7,10,17;
      !n. f (Cx (real_of_num n)) = Cx (real_of_num n) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (INDUCT_TAC),5,4,3,7,8,9;
      (!n. f (Cx (real_of_num n)) = Cx (real_of_num n))
      ==> (!x. real x ==> f x = x) [19]
      proof
        assume !n. f (Cx (real_of_num n)) = Cx (real_of_num n) [20];
        !z. f (vector_neg z) = vector_neg (f z) [21]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [COMPLEX_RING (parse_term "w = --z <=> w + z = Cx(&0)")]),5,4,3,7,20;
        (!z. f (vector_neg z) = vector_neg (f z))
        ==> (!x. real x ==> f x = x) [22]
        proof
          assume !z. f (vector_neg z) = vector_neg (f z) [23];
          !z.
              ~(z = Cx (real_of_num 0))
              ==> f (complex_inv z) = complex_inv (f z) [24]
          proof
            let z be real^2;
            assume ~(z = Cx (real_of_num 0)) [25];
            complex_mul (f (complex_inv z)) (f z) = Cx (real_of_num 1) [26]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [COMPLEX_MUL_LINV]),5,4,3,7,20,23,25;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (COMPLEX_FIELD (parse_term "z * w = Cx(&1) ==> z = inv w"))),5,4,3,7,20,23,25,26;
          (!z.
               ~(z = Cx (real_of_num 0))
               ==> f (complex_inv z) = complex_inv (f z))
          ==> (!x. real x ==> f x = x) [27]
          proof
            assume !z.
                       ~(z = Cx (real_of_num 0))
                       ==> f (complex_inv z) = complex_inv (f z) [28];
            !m n q.
                integer m /\
                integer n /\
                ~(n = (real_of_num 0)) /\
                q = real_div m n
                ==> f (Cx q) = Cx q [29]
            proof
              let m n q be real;
              q = real_div m n
              ==> ~(n = (real_of_num 0))
              ==> integer n
              ==> integer m
              ==> f (Cx q) = Cx q [30]
              proof
                assume q = real_div m n [31];
                assume ~(n = (real_of_num 0)) [32];
                assume integer n [33];
                assume integer m [34];
                (!n. f (Cx (real_of_num n)) = Cx (real_of_num n)) /\
                (!y.
                     f (Cx y) = Cx y
                     ==> f (Cx (real_neg y)) = Cx (real_neg y)) [35]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [CX_NEG]),5,4,3,7,20,23,28,33,32,31;
                !y. integer y ==> f (Cx y) = Cx y [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORALL_INTEGER),5,4,3,7,20,23,28,33,32,31,35;
                integer m ==> f (Cx m) = Cx m [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "m:real"), (parse_term "y:real"))),5,4,3,7,20,23,28,33,32,31,36;
                f (Cx m) = Cx m [38]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "integer m")),5,4,3,7,20,23,28,34,33,32,31,37;
                integer n ==> f (Cx n) = Cx n [39]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "n:real"), (parse_term "y:real"))),5,4,3,7,20,23,28,34,32,31,36;
                f (Cx n) = Cx n [40]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "integer n")),5,4,3,7,20,23,28,34,33,32,31,39;
                complex_inv (f (Cx n)) = complex_inv (Cx n) [41]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,7,20,23,28,34,33,32,31,40;
                complex_mul (f (Cx m)) (complex_inv (f (Cx n))) =
                complex_mul (Cx m) (complex_inv (Cx n)) [42]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (BINOP_TAC),5,4,3,7,20,23,28,34,33,32,31,38,41;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [real_div; CX_MUL; CX_INV; CX_INJ]),5,4,3,7,20,23,28,34,33,32,31,42;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,7,20,23,28,30;
            !q m n.
                integer m /\
                integer n /\
                ~(n = (real_of_num 0)) /\
                q = real_div m n
                ==> f (Cx q) = Cx q [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "q:real"; parse_term "m:real"; parse_term "n:real"]),5,4,3,7,20,23,28,29;
            !q. rational q ==> f (Cx q) = Cx q [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [rational; LEFT_IMP_EXISTS_THM]),5,4,3,7,20,23,28,43;
            (!q. rational q ==> f (Cx q) = Cx q)
            ==> (!x. real x ==> f x = x) [45]
            proof
              assume !q. rational q ==> f (Cx q) = Cx q [46];
              !x y.
                  real_le x y
                  ==> real_le (Re (f (Cx x))) (Re (f (Cx y))) [47]
              proof
                let x y be real;
                !z.
                    real_pow z 2 = real_sub y x
                    ==> real_le (Re (f (Cx x))) (Re (f (Cx y))) [48]
                proof
                  let z be real;
                  real_le (real_of_num 0)
                  (real_mul (Re (f (Cx z))) (Re (f (Cx z)))) [49]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [REAL_LE_SQUARE]),4,3,7,20,23,28,46;
                  real_le (real_of_num 0)
                  (Re
                  (complex_mul (Cx (Re (f (Cx z))))
                  (Cx (Re (f (Cx z)))))) [50]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RE_MUL_CX; RE_CX]),4,3,7,20,23,28,46,49;
                  Cx (Re (f (Cx z))) = f (Cx z)
                  ==> real_le (real_of_num 0)
                      (Re (complex_mul (f (Cx z)) (f (Cx z)))) [51]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),4,3,7,20,23,28,46,50;
                  real (f (Cx z))
                  ==> real_le (real_of_num 0)
                      (Re (complex_mul (f (Cx z)) (f (Cx z)))) [52]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL]),4,3,7,20,23,28,46,51;
                  (Cx z IN real ==> f (Cx z) IN real)
                  ==> real_le (real_of_num 0)
                      (Re (complex_mul (f (Cx z)) (f (Cx z)))) [53]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN; REAL_CX]),4,3,7,20,23,28,46,52;
                  (!x. x IN real ==> f x IN real)
                  ==> real_le (real_of_num 0)
                      (Re (complex_mul (f (Cx z)) (f (Cx z)))) [54]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "Cx z")))),4,3,7,20,23,28,46,53;
                  (!x. x IN IMAGE f real ==> x IN real)
                  ==> real_le (real_of_num 0)
                      (Re (complex_mul (f (Cx z)) (f (Cx z)))) [55]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_IMAGE]),4,3,7,20,23,28,46,54;
                  real_le (real_of_num 0)
                  (Re (complex_mul (f (Cx z)) (f (Cx z)))) [56]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [SUBSET]))),5,4,3,7,20,23,28,46,55;
                  real_le (Re (f (Cx x)))
                  (Re (f (Cx (real_add x (real_mul z z))))) [57]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [CX_ADD; CX_MUL; RE_ADD; REAL_LE_ADDR]),5,4,3,7,20,23,28,46,56;
                  y = real_add x (real_mul z z)
                  ==> real_le (Re (f (Cx x))) (Re (f (Cx y))) [58]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),5,4,3,7,20,23,28,46,57;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_RING (parse_term "z pow 2 = y - x <=> y:real = x + z * z")]),5,4,3,7,20,23,28,46,58;
                !y'.
                    real_pow y' 2 = real_sub y x
                    ==> real_le (Re (f (Cx x))) (Re (f (Cx y))) [59]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:real")),5,4,3,7,20,23,28,46,48;
                real_le (real_of_num 0) (real_sub y x)
                ==> real_le (Re (f (Cx x))) (Re (f (Cx y))) [60]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POS_EQ_SQUARE; LEFT_IMP_EXISTS_THM]),5,4,3,7,20,23,28,46,59;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_SUB_LE]),5,4,3,7,20,23,28,46,60;
              (!x y.
                   real_le x y
                   ==> real_le (Re (f (Cx x))) (Re (f (Cx y))))
              ==> (!x. f (Cx x) = Cx x) [61]
              proof
                assume !x y.
                           real_le x y
                           ==> real_le (Re (f (Cx x))) (Re (f (Cx y))) [62];
                !x. f (Cx x) = Cx x [63]
                proof
                  let x be real;
                  Im (f (Cx x)) = (real_of_num 0) ==> Re (f (Cx x)) = x [64]
                  proof
                    assume Im (f (Cx x)) = (real_of_num 0) [65];
                    real_lt (Re (f (Cx x))) x ==> F [66]
                    proof
                      assume real_lt (Re (f (Cx x))) x [67];
                      !q.
                          real_lt q x
                          ==> real_lt (Re (f (Cx x))) q
                          ==> rational q
                          ==> F [68]
                      proof
                        let q be real;
                        assume real_lt q x [69];
                        assume real_lt (Re (f (Cx x))) q [70];
                        assume rational q [71];
                        ~real_le q (Re (f (Cx x))) [72]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),4,3,7,20,23,28,46,65,67,71,70,69;
                        (real_le q x
                         ==> real_le (Re (f (Cx q))) (Re (f (Cx x))))
                        ==> F [73]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_IMP_LE; RE_CX]),4,3,7,20,23,28,46,65,67,71,70,69,72;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "q:real"; parse_term "x:real"]))),4,3,7,20,23,28,46,62,65,67,71,70,69,73;
                      (?q.
                           rational q /\
                           real_lt (Re (f (Cx x))) q /\
                           real_lt q x)
                      ==> F [74]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:real") STRIP_ASSUME_TAC)),4,3,7,20,23,28,46,62,65,67,68;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP RATIONAL_BETWEEN))),4,3,7,20,23,28,46,62,65,67,74;
                    real_lt x (Re (f (Cx x))) ==> F [75]
                    proof
                      assume real_lt x (Re (f (Cx x))) [76];
                      !q.
                          real_lt q (Re (f (Cx x)))
                          ==> real_lt x q
                          ==> rational q
                          ==> F [77]
                      proof
                        let q be real;
                        assume real_lt q (Re (f (Cx x))) [78];
                        assume real_lt x q [79];
                        assume rational q [80];
                        ~real_le (Re (f (Cx x))) q [81]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),4,3,7,20,23,28,46,65,76,80,79,78;
                        (real_le x q
                         ==> real_le (Re (f (Cx x))) (Re (f (Cx q))))
                        ==> F [82]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_IMP_LE; RE_CX]),4,3,7,20,23,28,46,65,76,80,79,78,81;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "x:real"; parse_term "q:real"]))),4,3,7,20,23,28,46,62,65,76,80,79,78,82;
                      (?q.
                           rational q /\
                           real_lt x q /\
                           real_lt q (Re (f (Cx x))))
                      ==> F [83]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:real") STRIP_ASSUME_TAC)),4,3,7,20,23,28,46,62,65,76,77;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP RATIONAL_BETWEEN))),4,3,7,20,23,28,46,62,65,76,83;
                    ~real_lt (Re (f (Cx x))) x /\
                    ~real_lt x (Re (f (Cx x))) [84]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),4,3,7,20,23,28,46,62,65,66,75;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "~(x < y) /\\ ~(y < x) ==> x:real = y"))),4,3,7,20,23,28,46,62,65,84;
                  real (f (Cx x))
                  ==> Re (f (Cx x)) = x /\
                      Im (f (Cx x)) = (real_of_num 0) [85]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [real]),4,3,7,20,23,28,46,62,64;
                  (Cx x IN real ==> f (Cx x) IN real)
                  ==> Re (f (Cx x)) = x /\
                      Im (f (Cx x)) = (real_of_num 0) [86]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN; REAL_CX]),4,3,7,20,23,28,46,62,85;
                  (!x. x IN real ==> f x IN real)
                  ==> Re (f (Cx x)) = x /\
                      Im (f (Cx x)) = (real_of_num 0) [87]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "Cx x")))),4,3,7,20,23,28,46,62,86;
                  (!x. x IN IMAGE f real ==> x IN real)
                  ==> Re (f (Cx x)) = x /\
                      Im (f (Cx x)) = (real_of_num 0) [88]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_IMAGE]),4,3,7,20,23,28,46,62,87;
                  Re (f (Cx x)) = x /\ Im (f (Cx x)) = (real_of_num 0) [89]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [SUBSET]))),5,4,3,7,20,23,28,46,62,88;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_EQ; RE_CX; IM_CX]),5,4,3,7,20,23,28,46,62,89;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "x:real")),5,4,3,7,20,23,28,46,62,63;
              !x. f (Cx x) = Cx x [90] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x y. x <= y ==> Re(f(Cx x)) <= Re(f(Cx y))")
  ASSUME_TAC),5,4,3,7,20,23,28,46,47,61;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [REAL] (parse_term "(!x. P(Cx x)) ==> (!x. real x ==> P x)"))),5,4,3,7,20,23,28,46,90;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!q. rational q ==> f(Cx q) = Cx q") ASSUME_TAC),5,4,3,7,20,23,28,44,45;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!z. ~(z = Cx(&0)) ==> (f:complex->complex) (inv z) = inv(f z)")
  ASSUME_TAC),5,4,3,7,20,23,24,27;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!z. (f:complex->complex) (--z) = --(f z)")
  ASSUME_TAC),5,4,3,7,20,21,22;
      !x. real x ==> f x = x [91]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n. f(Cx(&n)) = Cx(&n)") ASSUME_TAC),5,4,3,7,18,19;
      (!x. real x ==> f x = x) ==> f = I \/ f = cnj [92]
      proof
        assume !x. real x ==> f x = x [93];
        complex_mul (f ii) (f ii) = vector_neg (Cx (real_of_num 1)) [94]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC
  [REAL_NEG; REAL_CX; COMPLEX_RING (parse_term "ii * ii = --Cx(&1)")]),5,4,3,7,93;
        f ii = ii \/ f ii = vector_neg ii [95]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [COMPLEX_RING (parse_term "z = ii \\/ z = --ii <=> z * z = --Cx(&1)")]),5,4,3,7,93,94;
        f ii = ii ==> f = I [96]
        proof
          assume f ii = ii [97];
          !z. f z = I z [98]
          proof
            let z be real^2;
            vector_add (f (Cx (Re z))) (complex_mul ii (f (Cx (Im z)))) =
            vector_add (Cx (Re z)) (complex_mul ii (Cx (Im z))) [99]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_CX]),5,4,3,7,93,97;
            f (vector_add (Cx (Re z)) (complex_mul ii (Cx (Im z)))) =
            I (vector_add (Cx (Re z)) (complex_mul ii (Cx (Im z)))) [100]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [I_THM; CNJ_ADD; CNJ_MUL; CNJ_CX; CNJ_II]),5,4,3,7,93,97,99;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (SPEC (parse_term "z:complex") COMPLEX_EXPAND)),5,4,3,7,93,97,100;
          !x. f x = I x [101]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:complex")),5,4,3,7,93,97,98;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),5,4,3,7,93,97,101;
        f ii = vector_neg ii ==> f = cnj [102]
        proof
          assume f ii = vector_neg ii [103];
          !z. f z = cnj z [104]
          proof
            let z be real^2;
            vector_add (f (Cx (Re z)))
            (complex_mul (vector_neg ii) (f (Cx (Im z)))) =
            vector_add (Cx (Re z))
            (complex_mul (vector_neg ii) (Cx (Im z))) [105]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_CX]),5,4,3,7,93,103;
            f (vector_add (Cx (Re z)) (complex_mul ii (Cx (Im z)))) =
            cnj (vector_add (Cx (Re z)) (complex_mul ii (Cx (Im z)))) [106]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [I_THM; CNJ_ADD; CNJ_MUL; CNJ_CX; CNJ_II]),5,4,3,7,93,103,105;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (SPEC (parse_term "z:complex") COMPLEX_EXPAND)),5,4,3,7,93,103,106;
          !x. f x = cnj x [107]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:complex")),5,4,3,7,93,103,104;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),5,4,3,7,93,103,107;
        (f ii = ii ==> f = I) /\ (f ii = vector_neg ii ==> f = cnj) [108]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),5,4,3,7,93,96,102;
        f ii = ii \/ f ii = vector_neg ii ==> f = I \/ f = cnj [109]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_OR),5,4,3,7,93,108;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "f(ii) = ii \\/ f(ii) = --ii") MP_TAC),5,4,3,7,93,95,109;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x. real x ==> f x = x") ASSUME_TAC),5,4,3,7,91,92;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "p \\/ q <=> ~p ==> q")]),5,4,3,6;
  IMAGE f real SUBSET real /\
  (!x y. f (vector_add x y) = vector_add (f x) (f y)) /\
  (!x y. f (complex_mul x y) = complex_mul (f x) (f y))
  ==> f = (\x. Cx (real_of_num 0)) \/ f = I \/ f = cnj [110]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  f = (\x. Cx (real_of_num 0))
  ==> IMAGE f real SUBSET real /\
      (!x y. f (vector_add x y) = vector_add (f x) (f y)) /\
      (!x y. f (complex_mul x y) = complex_mul (f x) (f y)) [111]
  proof
    assume f = (\x. Cx (real_of_num 0)) [112];
    !x. x IN real ==> Cx (real_of_num 0) IN real [113]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [IN; CNJ_CNJ; REAL_CX; REAL_CNJ; EQ_SYM_EQ]),112;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [SUBSET;
  FORALL_IN_IMAGE;
  COMPLEX_MUL_LZERO;
  COMPLEX_ADD_LID;
  I_THM;
  CNJ_ADD;
  CNJ_MUL]),112,113;
  f = I
  ==> IMAGE f real SUBSET real /\
      (!x y. f (vector_add x y) = vector_add (f x) (f y)) /\
      (!x y. f (complex_mul x y) = complex_mul (f x) (f y)) [114]
  proof
    assume f = I [115];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [SUBSET;
  FORALL_IN_IMAGE;
  COMPLEX_MUL_LZERO;
  COMPLEX_ADD_LID;
  I_THM;
  CNJ_ADD;
  CNJ_MUL]),115;
  f = cnj
  ==> IMAGE f real SUBSET real /\
      (!x y. f (vector_add x y) = vector_add (f x) (f y)) /\
      (!x y. f (complex_mul x y) = complex_mul (f x) (f y)) [116]
  proof
    assume f = cnj [117];
    !x. x IN real ==> cnj x IN real [118]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [IN; CNJ_CNJ; REAL_CX; REAL_CNJ; EQ_SYM_EQ]),117;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [SUBSET;
  FORALL_IN_IMAGE;
  COMPLEX_MUL_LZERO;
  COMPLEX_ADD_LID;
  I_THM;
  CNJ_ADD;
  CNJ_MUL]),117,118;
  f = (\x. Cx (real_of_num 0)) \/ f = I \/ f = cnj
  ==> IMAGE f real SUBSET real /\
      (!x y. f (vector_add x y) = vector_add (f x) (f y)) /\
      (!x y. f (complex_mul x y) = complex_mul (f x) (f y)) [119]
    by MIZ3_HOL_BRANCHES [] 3 (STRIP_TAC),111,114,116;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),110,119;
|miz}));;

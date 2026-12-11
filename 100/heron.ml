(* ========================================================================= *)
(* Heron's formula for the area of a triangle.                               *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Eliminate square roots from formula by the usual method.                  *)
(* ------------------------------------------------------------------------- *)

let SQRT_ELIM_TAC =
  let sqrt_tm = `sqrt:real->real` in
  let is_sqrt tm = is_comb tm && rator tm = sqrt_tm in
  fun (asl,w) ->
    let stms = setify(find_terms is_sqrt w) in
    let gvs = map (genvar o type_of) stms in
    (MAP_EVERY (MP_TAC o C SPEC SQRT_POW_2 o rand) stms THEN
     EVERY (map2 (fun s v -> SPEC_TAC(s,v)) stms gvs)) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Main result.                                                              *)
(* ------------------------------------------------------------------------- *)

let HERON = Miz3_inline.prove
 (`!A B C:real^2.
        let a = dist(C,B)
        and b = dist(A,C)
        and c = dist(B,A) in
        let s = (a + b + c) / &2 in
        measure(convex hull {A,B,C}) = sqrt(s * (s - a) * (s - b) * (s - c))`,
  ("@binding:100/heron.ml:26:4:HERON:0", {miz|!(A:real^2) B C. (let a = dist (C,B)
and b = dist (A,C)
and c = dist (B,A) in
let s = (a + b + c) / &2 in
measure (convex hull {A, B, C}) =
sqrt (s * (s - a) * (s - b) * (s - c)))
proof
  let A B C be real^2;
  forall _3626064 _3626063 _3626062.
      (&0 <= (C$1 - B$1) * (C$1 - B$1) + (C$2 - B$2) * (C$2 - B$2)
       ==> _3626064 pow 2 =
           (C$1 - B$1) * (C$1 - B$1) + (C$2 - B$2) * (C$2 - B$2))
      ==> (&0 <= (B$1 - A$1) * (B$1 - A$1) + (B$2 - A$2) * (B$2 - A$2)
           ==> _3626063 pow 2 =
               (B$1 - A$1) * (B$1 - A$1) + (B$2 - A$2) * (B$2 - A$2))
      ==> (&0 <= (A$1 - C$1) * (A$1 - C$1) + (A$2 - C$2) * (A$2 - C$2)
           ==> _3626062 pow 2 =
               (A$1 - C$1) * (A$1 - C$1) + (A$2 - C$2) * (A$2 - C$2))
      ==> ((B$1 - A$1) * (C$2 - A$2) - (B$2 - A$2) * (C$1 - A$1)) pow 2 /
          &2 pow 2 =
          (_3626064 + _3626062 + _3626063) / &2 *
          ((_3626064 + _3626062 + _3626063) / &2 - _3626064) *
          ((_3626064 + _3626062 + _3626063) / &2 - _3626062) *
          ((_3626064 + _3626062 + _3626063) / &2 - _3626063) [sufficient10] by (SIMP_TAC [REAL_LE_SQUARE; REAL_LE_ADD] THEN CONV_TAC REAL_RING);
  ((B$1 - A$1) * (C$2 - A$2) - (B$2 - A$2) * (C$1 - A$1)) pow 2 /
  &2 pow 2 =
  (sqrt ((C$1 - B$1) * (C$1 - B$1) + (C$2 - B$2) * (C$2 - B$2)) +
   sqrt ((A$1 - C$1) * (A$1 - C$1) + (A$2 - C$2) * (A$2 - C$2)) +
   sqrt ((B$1 - A$1) * (B$1 - A$1) + (B$2 - A$2) * (B$2 - A$2))) /
  &2 *
  ((sqrt ((C$1 - B$1) * (C$1 - B$1) + (C$2 - B$2) * (C$2 - B$2)) +
    sqrt ((A$1 - C$1) * (A$1 - C$1) + (A$2 - C$2) * (A$2 - C$2)) +
    sqrt ((B$1 - A$1) * (B$1 - A$1) + (B$2 - A$2) * (B$2 - A$2))) /
   &2 -
   sqrt ((C$1 - B$1) * (C$1 - B$1) + (C$2 - B$2) * (C$2 - B$2))) *
  ((sqrt ((C$1 - B$1) * (C$1 - B$1) + (C$2 - B$2) * (C$2 - B$2)) +
    sqrt ((A$1 - C$1) * (A$1 - C$1) + (A$2 - C$2) * (A$2 - C$2)) +
    sqrt ((B$1 - A$1) * (B$1 - A$1) + (B$2 - A$2) * (B$2 - A$2))) /
   &2 -
   sqrt ((A$1 - C$1) * (A$1 - C$1) + (A$2 - C$2) * (A$2 - C$2))) *
  ((sqrt ((C$1 - B$1) * (C$1 - B$1) + (C$2 - B$2) * (C$2 - B$2)) +
    sqrt ((A$1 - C$1) * (A$1 - C$1) + (A$2 - C$2) * (A$2 - C$2)) +
    sqrt ((B$1 - A$1) * (B$1 - A$1) + (B$2 - A$2) * (B$2 - A$2))) /
   &2 -
   sqrt ((B$1 - A$1) * (B$1 - A$1) + (B$2 - A$2) * (B$2 - A$2))) [sufficient9] by SQRT_ELIM_TAC, sufficient10;
  ((B$1 - A$1) * (C$2 - A$2) - (B$2 - A$2) * (C$1 - A$1)) pow 2 /
  &2 pow 2 =
  (sqrt ((C - B)$1 * (C - B)$1 + (C - B)$2 * (C - B)$2) +
   sqrt ((A - C)$1 * (A - C)$1 + (A - C)$2 * (A - C)$2) +
   sqrt ((B - A)$1 * (B - A)$1 + (B - A)$2 * (B - A)$2)) /
  &2 *
  ((sqrt ((C - B)$1 * (C - B)$1 + (C - B)$2 * (C - B)$2) +
    sqrt ((A - C)$1 * (A - C)$1 + (A - C)$2 * (A - C)$2) +
    sqrt ((B - A)$1 * (B - A)$1 + (B - A)$2 * (B - A)$2)) /
   &2 -
   sqrt ((C - B)$1 * (C - B)$1 + (C - B)$2 * (C - B)$2)) *
  ((sqrt ((C - B)$1 * (C - B)$1 + (C - B)$2 * (C - B)$2) +
    sqrt ((A - C)$1 * (A - C)$1 + (A - C)$2 * (A - C)$2) +
    sqrt ((B - A)$1 * (B - A)$1 + (B - A)$2 * (B - A)$2)) /
   &2 -
   sqrt ((A - C)$1 * (A - C)$1 + (A - C)$2 * (A - C)$2)) *
  ((sqrt ((C - B)$1 * (C - B)$1 + (C - B)$2 * (C - B)$2) +
    sqrt ((A - C)$1 * (A - C)$1 + (A - C)$2 * (A - C)$2) +
    sqrt ((B - A)$1 * (B - A)$1 + (B - A)$2 * (B - A)$2)) /
   &2 -
   sqrt ((B - A)$1 * (B - A)$1 + (B - A)$2 * (B - A)$2)) [sufficient8] by SIMP_TAC [VECTOR_SUB_COMPONENT; ARITH; DIMINDEX_2], sufficient9;
  ((B$1 - A$1) * (C$2 - A$2) - (B$2 - A$2) * (C$1 - A$1)) pow 2 /
  &2 pow 2 =
  (sqrt ((C - B) dot (C - B)) +
   sqrt ((A - C) dot (A - C)) +
   sqrt ((B - A) dot (B - A))) /
  &2 *
  ((sqrt ((C - B) dot (C - B)) +
    sqrt ((A - C) dot (A - C)) +
    sqrt ((B - A) dot (B - A))) /
   &2 -
   sqrt ((C - B) dot (C - B))) *
  ((sqrt ((C - B) dot (C - B)) +
    sqrt ((A - C) dot (A - C)) +
    sqrt ((B - A) dot (B - A))) /
   &2 -
   sqrt ((A - C) dot (A - C))) *
  ((sqrt ((C - B) dot (C - B)) +
    sqrt ((A - C) dot (A - C)) +
    sqrt ((B - A) dot (B - A))) /
   &2 -
   sqrt ((B - A) dot (B - A))) [sufficient7] by REWRITE_TAC [dot; SUM_2; DIMINDEX_2], sufficient8;
  ((B$1 - A$1) * (C$2 - A$2) - (B$2 - A$2) * (C$1 - A$1)) pow 2 /
  &2 pow 2 =
  (dist (C,B) + dist (A,C) + dist (B,A)) / &2 *
  ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 - dist (C,B)) *
  ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 - dist (A,C)) *
  ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 - dist (B,A)) [sufficient6] by REWRITE_TAC [dist; vector_norm], sufficient7;
  (abs ((B$1 - A$1) * (C$2 - A$2) - (B$2 - A$2) * (C$1 - A$1)) / &2) pow
  2 =
  (dist (C,B) + dist (A,C) + dist (B,A)) / &2 *
  ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 - dist (C,B)) *
  ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 - dist (A,C)) *
  ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 - dist (B,A)) [sufficient5] by REWRITE_TAC [REAL_POW_DIV; REAL_POW2_ABS], sufficient6;
  &0 <= abs ((B$1 - A$1) * (C$2 - A$2) - (B$2 - A$2) * (C$1 - A$1)) / &2 /\
  (abs ((B$1 - A$1) * (C$2 - A$2) - (B$2 - A$2) * (C$1 - A$1)) / &2) pow
  2 =
  (dist (C,B) + dist (A,C) + dist (B,A)) / &2 *
  ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 - dist (C,B)) *
  ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 - dist (A,C)) *
  ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 - dist (B,A)) [sufficient4] by SIMP_TAC [REAL_LE_DIV; REAL_ABS_POS; REAL_POS], sufficient5;
  sqrt
  ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 *
   ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 - dist (C,B)) *
   ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 - dist (A,C)) *
   ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 - dist (B,A))) =
  abs ((B$1 - A$1) * (C$2 - A$2) - (B$2 - A$2) * (C$1 - A$1)) / &2 [sufficient3] by MATCH_MP_TAC SQRT_UNIQUE, sufficient4;
  abs ((B$1 - A$1) * (C$2 - A$2) - (B$2 - A$2) * (C$1 - A$1)) / &2 =
  sqrt
  ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 *
   ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 - dist (C,B)) *
   ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 - dist (A,C)) *
   ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 - dist (B,A))) [sufficient2] by CONV_TAC SYM_CONV, sufficient3;
  measure (convex hull {A, B, C}) =
  sqrt
  ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 *
   ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 - dist (C,B)) *
   ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 - dist (A,C)) *
   ((dist (C,B) + dist (A,C) + dist (B,A)) / &2 - dist (B,A))) [sufficient] by REWRITE_TAC [MEASURE_TRIANGLE], sufficient2;
qed by REWRITE_TAC [LET_DEF; LET_END_DEF], sufficient;
|miz}));;

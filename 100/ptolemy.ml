(* ========================================================================= *)
(* Ptolemy's theorem.                                                        *)
(* ========================================================================= *)

needs "Multivariate/transcendentals.ml";;

(* ------------------------------------------------------------------------- *)
(* Some 2-vector special cases.                                              *)
(* ------------------------------------------------------------------------- *)

let DOT_VECTOR = Miz3_inline.prove_block
 (`(vector [x1;y1] :real^2) dot (vector [x2;y2]) = x1 * x2 + y1 * y2`,
  ("@binding:100/ptolemy.ml:11:4:DOT_VECTOR:0", {miz|by REWRITE_TAC [dot; DIMINDEX_2; SUM_2; VECTOR_2];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemma about distance between points with polar coordinates.               *)
(* ------------------------------------------------------------------------- *)

let DIST_SEGMENT_LEMMA = Miz3_inline.prove_block
 (`!a1 a2. &0 <= a1 /\ a1 <= a2 /\ a2 <= &2 * pi /\ &0 <= radius
           ==> dist(centre + radius % vector [cos(a1);sin(a1)] :real^2,
                    centre + radius % vector [cos(a2);sin(a2)]) =
               &2 * radius *  sin((a2 - a1) / &2)`,
  ("@binding:100/ptolemy.ml:19:4:DIST_SEGMENT_LEMMA:0", {miz|proof
  let a1 a2 be real;
  assume &0 <= a1 /\ a1 <= a2 /\ a2 <= &2 * pi /\ &0 <= radius [hyp];
  &0 <= &2 * radius * sin ((a2 - a1) / &2) /\
  (&2 * radius * sin ((a2 - a1) / &2)) pow 2 =
  ((centre + radius % vector [cos a1; sin a1]) -
   (centre + radius % vector [cos a2; sin a2])) dot
  ((centre + radius % vector [cos a1; sin a1]) -
   (centre + radius % vector [cos a2; sin a2])) [sufficient2]
  proof
    thus &0 <= &2 * radius * sin ((a2 - a1) / &2)
    proof
      &0 <= (a2 - a1) / &2 /\ (a2 - a1) / &2 <= pi [sufficient15] by ASM_REAL_ARITH_TAC, hyp;
      &0 <= sin ((a2 - a1) / &2) [sufficient14] by MATCH_MP_TAC SIN_POS_PI_LE, sufficient15;
      &0 <= radius /\ &0 <= sin ((a2 - a1) / &2) [sufficient13] by ASM_REWRITE_TAC [], hyp, sufficient14;
      &0 <= radius * sin ((a2 - a1) / &2) [sufficient12] by MATCH_MP_TAC REAL_LE_MUL, sufficient13;
      &0 <= &2 /\ &0 <= radius * sin ((a2 - a1) / &2) [sufficient11] by REWRITE_TAC [REAL_POS], sufficient12;
    qed by MATCH_MP_TAC REAL_LE_MUL, sufficient11;
    thus (&2 * radius * sin ((a2 - a1) / &2)) pow 2 =
    ((centre + radius % vector [cos a1; sin a1]) -
     (centre + radius % vector [cos a2; sin a2])) dot
    ((centre + radius % vector [cos a1; sin a1]) -
     (centre + radius % vector [cos a2; sin a2]))
    proof
      sin (a1 / &2) pow 2 + cos (a1 / &2) pow 2 = &1
      ==> (&2 *
           radius *
           (sin (a2 / &2) * cos (a1 / &2) - cos (a2 / &2) * sin (a1 / &2))) pow
          2 =
          radius pow 2 *
          (((cos (a1 / &2) pow 2 - sin (a1 / &2) pow 2) *
            (cos (a1 / &2) pow 2 - sin (a1 / &2) pow 2) +
            (&2 * sin (a1 / &2) * cos (a1 / &2)) *
            &2 *
            sin (a1 / &2) *
            cos (a1 / &2)) -
           ((cos (a1 / &2) pow 2 - sin (a1 / &2) pow 2) *
            (cos (a2 / &2) pow 2 - sin (a2 / &2) pow 2) +
            (&2 * sin (a1 / &2) * cos (a1 / &2)) *
            &2 *
            sin (a2 / &2) *
            cos (a2 / &2)) -
           (((cos (a2 / &2) pow 2 - sin (a2 / &2) pow 2) *
             (cos (a1 / &2) pow 2 - sin (a1 / &2) pow 2) +
             (&2 * sin (a2 / &2) * cos (a2 / &2)) *
             &2 *
             sin (a1 / &2) *
             cos (a1 / &2)) -
            ((cos (a2 / &2) pow 2 - sin (a2 / &2) pow 2) *
             (cos (a2 / &2) pow 2 - sin (a2 / &2) pow 2) +
             (&2 * sin (a2 / &2) * cos (a2 / &2)) *
             &2 *
             sin (a2 / &2) *
             cos (a2 / &2)))) [sufficient10] by (MP_TAC (SPEC `a2 / &2` SIN_CIRCLE) THEN CONV_TAC REAL_RING), hyp;
      (&2 *
       radius *
       (sin (a2 / &2) * cos (a1 / &2) - cos (a2 / &2) * sin (a1 / &2))) pow
      2 =
      radius pow 2 *
      (((cos (a1 / &2) pow 2 - sin (a1 / &2) pow 2) *
        (cos (a1 / &2) pow 2 - sin (a1 / &2) pow 2) +
        (&2 * sin (a1 / &2) * cos (a1 / &2)) *
        &2 *
        sin (a1 / &2) *
        cos (a1 / &2)) -
       ((cos (a1 / &2) pow 2 - sin (a1 / &2) pow 2) *
        (cos (a2 / &2) pow 2 - sin (a2 / &2) pow 2) +
        (&2 * sin (a1 / &2) * cos (a1 / &2)) *
        &2 *
        sin (a2 / &2) *
        cos (a2 / &2)) -
       (((cos (a2 / &2) pow 2 - sin (a2 / &2) pow 2) *
         (cos (a1 / &2) pow 2 - sin (a1 / &2) pow 2) +
         (&2 * sin (a2 / &2) * cos (a2 / &2)) *
         &2 *
         sin (a1 / &2) *
         cos (a1 / &2)) -
        ((cos (a2 / &2) pow 2 - sin (a2 / &2) pow 2) *
         (cos (a2 / &2) pow 2 - sin (a2 / &2) pow 2) +
         (&2 * sin (a2 / &2) * cos (a2 / &2)) *
         &2 *
         sin (a2 / &2) *
         cos (a2 / &2)))) [sufficient9] by MP_TAC (SPEC `a1 / &2` SIN_CIRCLE), hyp, sufficient10;
      (&2 * radius * sin (a2 / &2 - a1 / &2)) pow 2 =
      radius pow 2 *
      ((cos (&2 * a1 / &2) * cos (&2 * a1 / &2) +
        sin (&2 * a1 / &2) * sin (&2 * a1 / &2)) -
       (cos (&2 * a1 / &2) * cos (&2 * a2 / &2) +
        sin (&2 * a1 / &2) * sin (&2 * a2 / &2)) -
       ((cos (&2 * a2 / &2) * cos (&2 * a1 / &2) +
         sin (&2 * a2 / &2) * sin (&2 * a1 / &2)) -
        (cos (&2 * a2 / &2) * cos (&2 * a2 / &2) +
         sin (&2 * a2 / &2) * sin (&2 * a2 / &2)))) [sufficient8] by REWRITE_TAC [SIN_SUB; SIN_DOUBLE; COS_DOUBLE], sufficient9;
      (&2 * radius * sin ((&2 * a2 / &2 - &2 * a1 / &2) / &2)) pow 2 =
      radius pow 2 *
      ((cos (&2 * a1 / &2) * cos (&2 * a1 / &2) +
        sin (&2 * a1 / &2) * sin (&2 * a1 / &2)) -
       (cos (&2 * a1 / &2) * cos (&2 * a2 / &2) +
        sin (&2 * a1 / &2) * sin (&2 * a2 / &2)) -
       ((cos (&2 * a2 / &2) * cos (&2 * a1 / &2) +
         sin (&2 * a2 / &2) * sin (&2 * a1 / &2)) -
        (cos (&2 * a2 / &2) * cos (&2 * a2 / &2) +
         sin (&2 * a2 / &2) * sin (&2 * a2 / &2)))) [sufficient7] by REWRITE_TAC [REAL_ARITH `(&2 * x - &2 * y) / &2 = x - y`], sufficient8;
      (&2 * radius * sin ((a2 - &2 * a1 / &2) / &2)) pow 2 =
      radius pow 2 *
      ((cos (&2 * a1 / &2) * cos (&2 * a1 / &2) +
        sin (&2 * a1 / &2) * sin (&2 * a1 / &2)) -
       (cos (&2 * a1 / &2) * cos a2 + sin (&2 * a1 / &2) * sin a2) -
       ((cos a2 * cos (&2 * a1 / &2) + sin a2 * sin (&2 * a1 / &2)) -
        (cos a2 * cos a2 + sin a2 * sin a2))) [sufficient6] by SUBST1_TAC (REAL_ARITH `a2 = &2 * a2 / &2`), hyp, sufficient7;
      (&2 * radius * sin ((a2 - a1) / &2)) pow 2 =
      radius pow 2 *
      ((cos a1 * cos a1 + sin a1 * sin a1) -
       (cos a1 * cos a2 + sin a1 * sin a2) -
       ((cos a2 * cos a1 + sin a2 * sin a1) -
        (cos a2 * cos a2 + sin a2 * sin a2))) [sufficient5] by SUBST1_TAC (REAL_ARITH `a1 = &2 * a1 / &2`), hyp, sufficient6;
      (&2 * radius * sin ((a2 - a1) / &2)) pow 2 =
      radius pow 2 *
      ((vector [cos a1; sin a1] - vector [cos a2; sin a2]) dot
       (vector [cos a1; sin a1] - vector [cos a2; sin a2])) [sufficient4] by REWRITE_TAC [DOT_LSUB; DOT_RSUB; DOT_VECTOR], sufficient5;
      (&2 * radius * sin ((a2 - a1) / &2)) pow 2 =
      radius % (vector [cos a1; sin a1] - vector [cos a2; sin a2]) dot
      radius % (vector [cos a1; sin a1] - vector [cos a2; sin a2]) [sufficient3] by REWRITE_TAC
        [VECTOR_ARITH `(r % x) dot (r % x) = (r pow 2) * (x dot x)`], sufficient4;
    qed by REWRITE_TAC
      [VECTOR_ARITH `(c + r % x) - (c + r % y) = r % (x - y)`], sufficient3;
  end;
  sqrt
  (((centre + radius % vector [cos a1; sin a1]) -
    (centre + radius % vector [cos a2; sin a2])) dot
   ((centre + radius % vector [cos a1; sin a1]) -
    (centre + radius % vector [cos a2; sin a2]))) =
  &2 * radius * sin ((a2 - a1) / &2) [sufficient] by MATCH_MP_TAC SQRT_UNIQUE, sufficient2;
qed by REWRITE_TAC [dist; vector_norm], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the overall theorem.                                                *)
(* ------------------------------------------------------------------------- *)

let PTOLEMY = Miz3_inline.prove_block
 (`!A B C D:real^2 a b c d centre radius.
        A = centre + radius % vector [cos(a);sin(a)] /\
        B = centre + radius % vector [cos(b);sin(b)] /\
        C = centre + radius % vector [cos(c);sin(c)] /\
        D = centre + radius % vector [cos(d);sin(d)] /\
        &0 <= radius /\
        &0 <= a /\ a <= b /\ b <= c /\ c <= d /\ d <= &2 * pi
        ==> dist(A,C) * dist(B,D) =
            dist(A,B) * dist(C,D) + dist(A,D) * dist(B,C)`,
  ("@binding:100/ptolemy.ml:45:4:PTOLEMY:0", {miz|proof
  let A B C D be real^2;
  let a b c d be real;
  let centre be real^2;
  let radius be real;
  assume A = centre + radius % vector [cos a; sin a] /\
  B = centre + radius % vector [cos b; sin b] /\
  C = centre + radius % vector [cos c; sin c] /\
  D = centre + radius % vector [cos d; sin d] /\
  &0 <= radius /\
  &0 <= a /\
  a <= b /\
  b <= c /\
  c <= d /\
  d <= &2 * pi [hyp];
  sin (d / &2) pow 2 + cos (d / &2) pow 2 = &1
  ==> sin (c / &2) pow 2 + cos (c / &2) pow 2 = &1
  ==> sin (b / &2) pow 2 + cos (b / &2) pow 2 = &1
  ==> sin (a / &2) pow 2 + cos (a / &2) pow 2 = &1
  ==> (&2 * radius * sin (c / &2 - a / &2)) *
      &2 *
      radius *
      sin (d / &2 - b / &2) =
      (&2 * radius * sin (b / &2 - a / &2)) *
      &2 *
      radius *
      sin (d / &2 - c / &2) +
      (&2 * radius * sin (d / &2 - a / &2)) *
      &2 *
      radius *
      sin (c / &2 - b / &2) [sufficient4] by (REWRITE_TAC [SIN_SUB; SIN_ADD; COS_ADD; SIN_PI; COS_PI] THEN CONV_TAC REAL_RING), hyp;
  (&2 * radius * sin (c / &2 - a / &2)) *
  &2 *
  radius *
  sin (d / &2 - b / &2) =
  (&2 * radius * sin (b / &2 - a / &2)) *
  &2 *
  radius *
  sin (d / &2 - c / &2) +
  (&2 * radius * sin (d / &2 - a / &2)) *
  &2 *
  radius *
  sin (c / &2 - b / &2) [sufficient3] by MAP_EVERY (fun t -> MP_TAC (SPEC t SIN_CIRCLE))
    [`a / &2`;
    `b / &2`;
    `c / &2`;
    `d / &2`], hyp, sufficient4;
  (&2 * radius * sin ((c - a) / &2)) * &2 * radius * sin ((d - b) / &2) =
  (&2 * radius * sin ((b - a) / &2)) * &2 * radius * sin ((d - c) / &2) +
  (&2 * radius * sin ((d - a) / &2)) * &2 * radius * sin ((c - b) / &2) [sufficient2] by REWRITE_TAC [REAL_ARITH `(x - y) / &2 = x / &2 - y / &2`], sufficient3;
  dist
  (centre + radius % vector [cos a; sin a],
   centre + radius % vector [cos c; sin c]) *
  dist
  (centre + radius % vector [cos b; sin b],
   centre + radius % vector [cos d; sin d]) =
  dist
  (centre + radius % vector [cos a; sin a],
   centre + radius % vector [cos b; sin b]) *
  dist
  (centre + radius % vector [cos c; sin c],
   centre + radius % vector [cos d; sin d]) +
  dist
  (centre + radius % vector [cos a; sin a],
   centre + radius % vector [cos d; sin d]) *
  dist
  (centre + radius % vector [cos b; sin b],
   centre + radius % vector [cos c; sin c]) [sufficient] by exec_tactic "REPEAT\n  (W\n     (fun (asl, w) ->\n        let t =\n          find_term\n            (fun t -> can (PART_MATCH ((o) lhs rand) DIST_SEGMENT_LEMMA) t) w in\n        thenl_\n          (then_ (MP_TAC (PART_MATCH ((o) lhs rand) DIST_SEGMENT_LEMMA t))\n             ANTS_TAC) [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC]))", hyp, sufficient2;
qed by REPEAT (FIRST_X_ASSUM ((o) SUBST1_TAC (check ((o) ((o) is_var lhs) concl)))), hyp, sufficient;
|miz}));;

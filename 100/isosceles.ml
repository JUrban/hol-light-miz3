(* ========================================================================= *)
(* Isosceles triangle theorem.                                               *)
(* ========================================================================= *)

needs "Multivariate/geom.ml";;

(* ------------------------------------------------------------------------- *)
(* The theorem, according to Wikipedia.                                      *)
(* ------------------------------------------------------------------------- *)

let ISOSCELES_TRIANGLE_THEOREM = Miz3_inline.prove
 (`!A B C:real^N. dist(A,C) = dist(B,C) ==> angle(C,A,B) = angle(A,B,C)`,
  ("@binding:100/isosceles.ml:11:4:ISOSCELES_TRIANGLE_THEOREM:0", {miz|!(A:real^N) B C. (dist (A,C) = dist (B,C) ==> angle (C,A,B) = angle (A,B,C)) by (MP_TAC
  (INST_TYPE [((parse_type "N"), (parse_type "M"))] CONGRUENT_TRIANGLES_SSS) THEN MESON_TAC [DIST_SYM; ANGLE_SYM]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The obvious converse.                                                     *)
(* ------------------------------------------------------------------------- *)

let ISOSCELES_TRIANGLE_CONVERSE = Miz3_inline.prove
 (`!A B C:real^N. angle(C,A,B) = angle(A,B,C) /\ ~(collinear {A,B,C})
                  ==> dist(A,C) = dist(B,C)`,
  ("@binding:100/isosceles.ml:20:4:ISOSCELES_TRIANGLE_CONVERSE:0", {miz|!(A:real^N) B C. (angle (C,A,B) = angle (A,B,C) /\ ~collinear {A, B, C}
==> dist (A,C) = dist (B,C)) by (MP_TAC
  (INST_TYPE [((parse_type "N"), (parse_type "M"))]
     CONGRUENT_TRIANGLES_ASA_FULL) THEN MESON_TAC [DIST_SYM; ANGLE_SYM]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some other equivalents sometimes called the ITT (see the Web page         *)
(* http://www.sonoma.edu/users/w/wilsonst/Courses/Math_150/Theorems/itt.html *)
(* ------------------------------------------------------------------------- *)

let lemma = Miz3_inline.prove
 (`!A B C D:real^N.
        between D (A,B)
        ==> (orthogonal (A - B) (C - D) <=>
                angle(A,D,C) = pi / &2 /\ angle(B,D,C) = pi / &2)`,
  ("@binding:100/isosceles.ml:31:4:lemma:0", {miz|!(A:real^N) B C D. (between D (A,B)
==> (orthogonal (A - B) (C - D) <=>
     angle (A,D,C) = pi / &2 /\ angle (B,D,C) = pi / &2))
proof
  let A B C D be real^N;
  cases;
  suppose D = A [case_hyp];
    assume between D (A,B) [hyp];
    orthogonal (A - B) (C - A) <=> angle (B,A,C) = pi / &2 [sufficient] by (GEN_REWRITE_TAC LAND_CONV [GSYM ORTHOGONAL_LNEG] THEN REWRITE_TAC [VECTOR_NEG_SUB; ORTHOGONAL_VECTOR_ANGLE; angle]), case_hyp, hyp;
  qed by ASM_SIMP_TAC [ANGLE_REFL], case_hyp, hyp, sufficient;
  suppose ~(D = A) [case_hyp2];
    cases;
    suppose D = B [case_hyp3];
      assume between D (A,B) [hyp2];
    qed by (ASM_SIMP_TAC [ANGLE_REFL] THEN REWRITE_TAC [ORTHOGONAL_VECTOR_ANGLE; angle]), case_hyp2, case_hyp3, hyp2;
    suppose ~(D = B) [case_hyp4];
      assume between D (A,B) [hyp3];
      vector_angle (--(A - D)) (--(A - B)) = &0 [sufficient7] by (REWRITE_TAC [VECTOR_NEG_SUB; GSYM angle] THEN ASM_MESON_TAC [ANGLE_EQ_PI_OTHERS; BETWEEN_ANGLE]), case_hyp2, case_hyp4, hyp3;
      vector_angle (A - D) (A - B) = &0 [sufficient6] by ONCE_REWRITE_TAC [GSYM VECTOR_ANGLE_NEG2], sufficient7;
      vector_angle (A - D) (C - D) = vector_angle (A - B) (C - D) [sufficient5] by MATCH_MP_TAC VECTOR_ANGLE_EQ_0_RIGHT, sufficient6;
      angle (A,D,C) = vector_angle (A - B) (C - D) [sufficient4] by REWRITE_TAC [angle], sufficient5;
      angle (A,D,C) + angle (B,D,C) = pi
      ==> (vector_angle (A - B) (C - D) = pi / &2 <=>
           angle (A,D,C) = pi / &2 /\ angle (B,D,C) = pi / &2) [sufficient3] by MATCH_MP_TAC
        (REAL_ARITH
           `x = z ==> x + y = p ==> (z = p / &2 <=> x = p / &2 /\ y = p / &2)`), sufficient4;
      (~(D = A) /\ ~(D = B) /\ between D (A,B)
       ==> angle (A,D,C) + angle (B,D,C) = pi)
      ==> (orthogonal (A - B) (C - D) <=>
           angle (A,D,C) = pi / &2 /\ angle (B,D,C) = pi / &2) [sufficient2] by ASM_REWRITE_TAC [ORTHOGONAL_VECTOR_ANGLE], case_hyp2, case_hyp4, hyp3, sufficient3;
    qed by MP_TAC
      (ISPECL
         [`A:real^N`;
         `B:real^N`;
         `D:real^N`;
         `C:real^N`] ANGLES_ALONG_LINE), case_hyp2, case_hyp4, hyp3, sufficient2;
  end;
end;
|miz}));;

let ISOSCELES_TRIANGLE_1 = Miz3_inline.prove
 (`!A B C D:real^N.
        dist(A,C) = dist(B,C) /\ D = midpoint(A,B)
        ==> angle(A,C,D) = angle(B,C,D)`,
  ("@binding:100/isosceles.ml:57:4:ISOSCELES_TRIANGLE_1:0", {miz|!(A:real^N) B C D. (dist (A,C) = dist (B,C) /\ D = midpoint (A,B)
==> angle (A,C,D) = angle (B,C,D))
proof
  let A B C D be real^N;
  assume dist (A,C) = dist (B,C) /\ D = midpoint (A,B) [hyp];
  (dist (A,D) = dist (B,D) /\
   dist (D,C) = dist (D,C) /\
   dist (C,A) = dist (C,B)
   ==> dist (A,D) = dist (B,D) /\
       dist (D,C) = dist (D,C) /\
       dist (C,A) = dist (C,B) /\
       angle (A,D,C) = angle (B,D,C) /\
       angle (D,C,A) = angle (D,C,B) /\
       angle (C,A,D) = angle (C,B,D))
  ==> angle (A,C,D) = angle (B,C,D) [sufficient] by (ASM_REWRITE_TAC [DIST_MIDPOINT] THEN ASM_MESON_TAC [DIST_SYM; ANGLE_SYM]), hyp;
qed by MP_TAC
  (ISPECL
     [`A:real^N`;
     `D:real^N`;
     `C:real^N`;
     `B:real^N`;
     `D:real^N`;
     `C:real^N`] CONGRUENT_TRIANGLES_SSS_FULL), hyp, sufficient;
|miz}));;

let ISOSCELES_TRIANGLE_2 = Miz3_inline.prove
 (`!A B C D:real^N.
        between D (A,B) /\
        dist(A,C) = dist(B,C) /\ angle(A,C,D) = angle(B,C,D)
        ==> orthogonal (A - B) (C - D)`,
  ("@binding:100/isosceles.ml:67:4:ISOSCELES_TRIANGLE_2:0", {miz|!(A:real^N) B C D. (between D (A,B) /\
dist (A,C) = dist (B,C) /\
angle (A,C,D) = angle (B,C,D)
==> orthogonal (A - B) (C - D))
proof
  let A B C D be real^N;
  assume between D (A,B) /\
  dist (A,C) = dist (B,C) /\
  angle (A,C,D) = angle (B,C,D) [hyp];
  between D (A,B) [part] by MESON_TAC, hyp;
  dist (A,C) = dist (B,C) [part2] by MESON_TAC, hyp;
  angle (A,C,D) = angle (B,C,D) [part3] by MESON_TAC, hyp;
  angle (C,A,B) = angle (A,B,C) [fact] by (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP ISOSCELES_TRIANGLE_THEOREM)) THEN FIRST_ASSUM ACCEPT_TAC), part, part2, part3;
  dist (D,C) = dist (D,C) /\
  angle (D,C,A) = angle (D,C,B) /\
  dist (C,A) = dist (C,B) [first] by ASM_MESON_TAC [DIST_SYM; ANGLE_SYM], part, part2, part3, fact;
  dist (D,C) = dist (D,C) /\
  dist (C,A) = dist (C,B) /\
  dist (A,D) = dist (B,D) /\
  angle (D,C,A) = angle (D,C,B) /\
  angle (C,A,D) = angle (C,B,D) /\
  angle (A,D,C) = angle (B,D,C)
  ==> orthogonal (A - B) (C - D) [second]
  proof
    cases;
    suppose D = B [case_hyp];
    qed by ASM_SIMP_TAC [DIST_EQ_0; DIST_REFL; VECTOR_SUB_REFL; ORTHOGONAL_0], case_hyp;
    suppose ~(D = B) [case_hyp2];
      dist (C,A) = dist (C,B) /\
      dist (A,D) = dist (B,D) /\
      angle (D,C,A) = angle (D,C,B) /\
      angle (C,A,D) = angle (C,B,D) /\
      angle (A,D,C) = angle (B,D,C)
      ==> orthogonal (A - B) (C - D) [sufficient2]
      proof
        cases;
        suppose D = A [case_hyp3];
        qed by ASM_MESON_TAC [DIST_EQ_0], part, part2, part3, fact, case_hyp2, case_hyp3;
        suppose ~(D = A) [case_hyp4];
          (~(D = A) /\ ~(D = B) /\ between D (A,B)
           ==> angle (A,D,C) + angle (B,D,C) = pi)
          ==> dist (C,A) = dist (C,B) /\
              dist (A,D) = dist (B,D) /\
              angle (D,C,A) = angle (D,C,B) /\
              angle (C,A,D) = angle (C,B,D) /\
              angle (A,D,C) = angle (B,D,C)
          ==> angle (B,D,C) = pi / &2 [sufficient4] by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), part, part2, part3, fact, case_hyp2, case_hyp4;
          dist (C,A) = dist (C,B) /\
          dist (A,D) = dist (B,D) /\
          angle (D,C,A) = angle (D,C,B) /\
          angle (C,A,D) = angle (C,B,D) /\
          angle (A,D,C) = angle (B,D,C)
          ==> angle (B,D,C) = pi / &2 [sufficient3] by MP_TAC
            (ISPECL
               [`A:real^N`;
               `B:real^N`;
               `D:real^N`;
               `C:real^N`] ANGLES_ALONG_LINE), part, part2, part3, fact, case_hyp2, case_hyp4, sufficient4;
        qed by ASM_SIMP_TAC [lemma], part, part2, part3, fact, case_hyp2, case_hyp4, sufficient3;
      end;
    qed by ASM_SIMP_TAC [DIST_EQ_0; DIST_REFL; VECTOR_SUB_REFL; ORTHOGONAL_0], part, part2, part3, fact, case_hyp2, sufficient2;
  end;
  (dist (D,C) = dist (D,C) /\
   angle (D,C,A) = angle (D,C,B) /\
   dist (C,A) = dist (C,B)
   ==> dist (D,C) = dist (D,C) /\
       dist (C,A) = dist (C,B) /\
       dist (A,D) = dist (B,D) /\
       angle (D,C,A) = angle (D,C,B) /\
       angle (C,A,D) = angle (C,B,D) /\
       angle (A,D,C) = angle (B,D,C))
  ==> orthogonal (A - B) (C - D) [sufficient] by ANTS_TAC, part, part2, part3, fact, first, second;
qed by MP_TAC
  (ISPECL
     [`D:real^N`;
     `C:real^N`;
     `A:real^N`;
     `D:real^N`;
     `C:real^N`;
     `B:real^N`] CONGRUENT_TRIANGLES_SAS_FULL), part, part2, part3, fact, sufficient;
|miz}));;

let ISOSCELES_TRIANGLE_3 = Miz3_inline.prove
 (`!A B C D:real^N.
        between D (A,B) /\
        dist(A,C) = dist(B,C) /\ orthogonal (A - B) (C - D)
        ==> D = midpoint(A,B)`,
  ("@binding:100/isosceles.ml:85:4:ISOSCELES_TRIANGLE_3:0", {miz|!(A:real^N) B C D. (between D (A,B) /\
dist (A,C) = dist (B,C) /\
orthogonal (A - B) (C - D)
==> D = midpoint (A,B))
proof
  let A B C D be real^N;
  cases;
  suppose A = B [case_hyp];
  qed by ASM_SIMP_TAC [BETWEEN_REFL_EQ; MIDPOINT_REFL], case_hyp;
  suppose ~(A = B) [case_hyp2];
    cases;
    suppose D = A [case_hyp3];
      between A (A,B) /\
      dist (A,C) = dist (B,C) /\
      orthogonal (A - B) (C - A)
      ==> A = midpoint (A,B) [sufficient]
      proof
        assume between A (A,B) /\
        dist (A,C) = dist (B,C) /\
        orthogonal (A - B) (C - A) [hyp];
        between A (A,B) [part] by MESON_TAC, hyp;
        dist (A,C) = dist (B,C) [part2] by MESON_TAC, hyp;
        orthogonal (A - B) (C - A) [part3] by MESON_TAC, hyp;
        orthogonal (B - A) (C - A) [first] by ASM_MESON_TAC [ORTHOGONAL_LNEG; VECTOR_NEG_SUB], case_hyp2, case_hyp3, part, part2, part3;
        norm (C - B) pow 2 = norm (A - B) pow 2 + norm (C - A) pow 2
        ==> A = midpoint (A,B) [second]
        proof
          norm (B - C) pow 2 = norm (B - A) pow 2 + norm (A - C) pow 2
          ==> A = midpoint (A,B) [sufficient3] by ASM_REWRITE_TAC [GSYM dist; REAL_RING `a = x pow 2 + a <=> x = &0`; DIST_EQ_0], case_hyp2, part2;
        qed by ONCE_REWRITE_TAC [NORM_SUB], sufficient3;
        (orthogonal (B - A) (C - A)
         ==> norm (C - B) pow 2 = norm (A - B) pow 2 + norm (C - A) pow 2)
        ==> A = midpoint (A,B) [sufficient2] by ANTS_TAC, case_hyp2, case_hyp3, part, part2, part3, first, second;
      qed by MP_TAC
        (ISPECL
           [`B:real^N`; `A:real^N`; `C:real^N`]
           PYTHAGORAS), case_hyp2, case_hyp3, part, part2, part3, sufficient2;
    qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp3, sufficient;
    suppose ~(D = A) [case_hyp4];
      cases;
      suppose D = B [case_hyp5];
        between B (A,B) /\
        dist (A,C) = dist (B,C) /\
        orthogonal (A - B) (C - B)
        ==> B = midpoint (A,B) [sufficient4]
        proof
          assume between B (A,B) /\
          dist (A,C) = dist (B,C) /\
          orthogonal (A - B) (C - B) [hyp2];
          between B (A,B) [part4] by MESON_TAC, hyp2;
          dist (A,C) = dist (B,C) [part5] by MESON_TAC, hyp2;
          orthogonal (A - B) (C - B) [part6] by MESON_TAC, hyp2;
          norm (C - A) pow 2 = norm (B - A) pow 2 + norm (C - B) pow 2
          ==> B = midpoint (A,B) [second2]
          proof
            norm (A - C) pow 2 = norm (A - B) pow 2 + norm (B - C) pow 2
            ==> B = midpoint (A,B) [sufficient6] by ASM_REWRITE_TAC [GSYM dist; REAL_RING `a = x pow 2 + a <=> x = &0`; DIST_EQ_0], case_hyp2, case_hyp4, case_hyp5, part4, part5, part6;
          qed by ONCE_REWRITE_TAC [NORM_SUB], sufficient6;
          (orthogonal (A - B) (C - B)
           ==> norm (C - A) pow 2 = norm (B - A) pow 2 + norm (C - B) pow 2)
          ==> B = midpoint (A,B) [sufficient5] by ANTS_TAC, case_hyp2, case_hyp4, case_hyp5, part4, part5, part6, part6, second2;
        qed by MP_TAC
          (ISPECL
             [`A:real^N`; `B:real^N`; `C:real^N`]
             PYTHAGORAS), case_hyp2, case_hyp4, case_hyp5, part4, part5, part6, sufficient5;
      qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp4, case_hyp5, sufficient4;
      suppose ~(D = B) [case_hyp6];
        now [sufficient7]
          assume between D (A,B) [hyp3];
          thus dist (A,C) = dist (B,C) /\ orthogonal (A - B) (C - D)
          ==> D = midpoint (A,B)
          proof
            dist (A,C) = dist (B,C) /\
            angle (A,D,C) = pi / &2 /\
            angle (B,D,C) = pi / &2
            ==> dist (A,D) = dist (D,B) [sufficient8]
            proof
              assume dist (A,C) = dist (B,C) /\
              angle (A,D,C) = pi / &2 /\
              angle (B,D,C) = pi / &2 [hyp4];
              dist (A,C) = dist (B,C) [part7] by MESON_TAC, hyp4;
              angle (A,D,C) = pi / &2 [part8] by MESON_TAC, hyp4;
              angle (B,D,C) = pi / &2 [part9] by MESON_TAC, hyp4;
              angle (C,A,B) = angle (A,B,C) [fact] by (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP ISOSCELES_TRIANGLE_THEOREM)) THEN FIRST_ASSUM ACCEPT_TAC), case_hyp2, case_hyp4, case_hyp6, hyp3, part7, part8, part9;
              dist (A,C) = dist (B,C) /\
              angle (A,C,D) = angle (B,C,D) /\
              dist (C,D) = dist (C,D) [first2]
              proof
                ~(A = C /\ C = D /\ A = D) [first3] by ASM_MESON_TAC [DIST_EQ_0], case_hyp2, case_hyp4, case_hyp6, hyp3, part7, part8, part9, fact;
                angle (C,A,D) + angle (A,C,D) + angle (C,D,A) = pi
                ==> angle (A,C,D) = angle (B,C,D) [second3]
                proof
                  ~(B = C /\ C = D /\ B = D) [first4] by ASM_MESON_TAC [DIST_EQ_0], case_hyp2, case_hyp4, case_hyp6, hyp3, part7, part8, part9, fact;
                  angle (C,B,D) + angle (B,C,D) + angle (C,D,B) = pi
                  ==> angle (C,A,D) + angle (A,C,D) + angle (C,D,A) = pi
                  ==> angle (A,C,D) = angle (B,C,D) [second4]
                  proof
                    angle (C,B,D) = angle (C,A,D) /\ angle (C,D,B) = angle (C,D,A) [sufficient13]
                    proof
                      thus angle (C,B,D) = angle (C,A,D)
                      proof
                        angle (C,A,B) = angle (C,A,D) [first5]
                        proof
                          angle (B,A,D) = &0 [sufficient17] by ASM_MESON_TAC [ANGLE_EQ_PI_OTHERS; BETWEEN_ANGLE], case_hyp2, case_hyp4, case_hyp6, hyp3, part7, part8, part9;
                        qed by MATCH_MP_TAC ANGLE_EQ_0_LEFT, sufficient17;
                        angle (A,B,C) = angle (C,B,D) [second5]
                        proof
                          angle (A,B,D) = &0 [sufficient19] by ASM_MESON_TAC [ANGLE_EQ_PI_OTHERS; BETWEEN_ANGLE], case_hyp2, case_hyp4, case_hyp6, hyp3, part7, part8, part9;
                          angle (A,B,C) = angle (D,B,C) [sufficient18] by MATCH_MP_TAC ANGLE_EQ_0_RIGHT, sufficient19;
                        qed by GEN_REWRITE_TAC RAND_CONV [ANGLE_SYM], case_hyp2, case_hyp4, case_hyp6, hyp3, part7, part8, part9, sufficient18;
                        angle (C,A,B) = angle (A,B,C) <=> angle (C,A,D) = angle (C,B,D) [sufficient16] by BINOP_TAC, case_hyp2, case_hyp4, case_hyp6, hyp3, part7, part8, part9, first5, second5;
                        angle (C,A,B) = angle (A,B,C) ==> angle (C,A,D) = angle (C,B,D) [sufficient15] by MATCH_MP_TAC EQ_IMP, sufficient16;
                        angle (C,A,D) = angle (C,B,D) [sufficient14] by MATCH_MP_TAC, sufficient15, fact;
                      qed by CONV_TAC SYM_CONV, case_hyp2, case_hyp4, case_hyp6, hyp3, part7, part8, part9, fact, sufficient14;
                      thus angle (C,D,B) = angle (C,D,A) by ASM_MESON_TAC [ANGLE_SYM], case_hyp2, case_hyp4, case_hyp6, hyp3, part7, part8, part9, fact;
                    end;
                  qed by MATCH_MP_TAC
                    (REAL_ARITH
                       `a:real = a' /\ b = b'
                      ==> a + x + b = p ==> a' + x' + b' = p ==> x' = x`), sufficient13;
                  (~(B = C /\ C = D /\ B = D)
                   ==> angle (C,B,D) + angle (B,C,D) + angle (C,D,B) = pi)
                  ==> angle (C,A,D) + angle (A,C,D) + angle (C,D,A) = pi
                  ==> angle (A,C,D) = angle (B,C,D) [sufficient12] by ANTS_TAC, case_hyp2, case_hyp4, case_hyp6, hyp3, part7, part8, part9, fact, first4, second4;
                qed by MP_TAC
                  (ISPECL
                     [`B:real^N`; `C:real^N`; `D:real^N`]
                     TRIANGLE_ANGLE_SUM), case_hyp2, case_hyp4, case_hyp6, hyp3, part7, part8, part9, fact, sufficient12;
                (~(A = C /\ C = D /\ A = D)
                 ==> angle (C,A,D) + angle (A,C,D) + angle (C,D,A) = pi)
                ==> angle (A,C,D) = angle (B,C,D) [sufficient11] by ANTS_TAC, case_hyp2, case_hyp4, case_hyp6, hyp3, part7, part8, part9, fact, first3, second3;
                angle (A,C,D) = angle (B,C,D) [sufficient10] by MP_TAC
                  (ISPECL
                     [`A:real^N`; `C:real^N`; `D:real^N`]
                     TRIANGLE_ANGLE_SUM), case_hyp2, case_hyp4, case_hyp6, hyp3, part7, part8, part9, fact, sufficient11;
              qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp4, case_hyp6, hyp3, part7, part8, part9, fact, sufficient10;
              dist (A,D) = dist (B,D) ==> dist (A,D) = dist (D,B) [second6] by MESON_TAC [DIST_SYM], case_hyp2, case_hyp4, case_hyp6, hyp3, part7, part8, part9, fact;
              (dist (A,C) = dist (B,C) /\
               angle (A,C,D) = angle (B,C,D) /\
               dist (C,D) = dist (C,D)
               ==> dist (A,D) = dist (B,D))
              ==> dist (A,D) = dist (D,B) [sufficient9] by ANTS_TAC, case_hyp2, case_hyp4, case_hyp6, hyp3, part7, part8, part9, fact, first2, second6;
            qed by MP_TAC
              (ISPECL
                 [`A:real^N`;
                 `C:real^N`;
                 `D:real^N`;
                 `B:real^N`;
                 `C:real^N`;
                 `D:real^N`] CONGRUENT_TRIANGLES_SAS), case_hyp2, case_hyp4, case_hyp6, hyp3, part7, part8, part9, fact, sufficient9;
          qed by ASM_SIMP_TAC [lemma; MIDPOINT_COLLINEAR; BETWEEN_IMP_COLLINEAR], case_hyp2, case_hyp4, case_hyp6, hyp3, sufficient8;
        end;
      qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), case_hyp2, case_hyp4, case_hyp6, sufficient7;
    end;
  end;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now the converses to those as well.                                       *)
(* ------------------------------------------------------------------------- *)

let ISOSCELES_TRIANGLE_4 = Miz3_inline.prove
 (`!A B C D:real^N.
        D = midpoint(A,B) /\ orthogonal (A - B) (C - D)
        ==> dist(A,C) = dist(B,C)`,
  ("@binding:100/isosceles.ml:138:4:ISOSCELES_TRIANGLE_4:0", {miz|!(A:real^N) B C D. (D = midpoint (A,B) /\ orthogonal (A - B) (C - D)
==> dist (A,C) = dist (B,C))
proof
  let A B C D be real^N;
  now [sufficient2]
    assume midpoint (A,B) = D [hyp];
    thus angle (A,midpoint (A,B),C) = pi / &2
    ==> angle (B,midpoint (A,B),C) = pi / &2
    ==> dist (A,C) = dist (B,C)
    proof
      angle (A,D,C) = pi / &2
      ==> angle (B,D,C) = pi / &2
      ==> dist (A,C) = dist (B,C) [sufficient3]
      proof
        assume angle (A,D,C) = pi / &2 [hyp2];
        assume angle (B,D,C) = pi / &2 [hyp3];
        dist (A,D) = dist (B,D) [sufficient6] by (EXPAND_TAC "D" THEN REWRITE_TAC [DIST_MIDPOINT]), hyp, hyp2, hyp3;
        dist (A,D) = dist (B,D) /\
        angle (A,D,C) = angle (B,D,C) /\
        dist (D,C) = dist (D,C) [sufficient5] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient6;
        exists B' B''.
            dist (A,B') = dist (B,B'') /\
            angle (A,B',C) = angle (B,B'',C) /\
            dist (B',C) = dist (B'',C) [sufficient4] by MAP_EVERY EXISTS_TAC [`D:real^N`; `D:real^N`], hyp, hyp2, hyp3, sufficient5;
      qed by MATCH_MP_TAC CONGRUENT_TRIANGLES_SAS, sufficient4;
    qed by ASM_REWRITE_TAC [], hyp, sufficient3;
  end;
  D = midpoint (A,B)
  ==> angle (A,midpoint (A,B),C) = pi / &2
  ==> angle (B,midpoint (A,B),C) = pi / &2
  ==> dist (A,C) = dist (B,C) [sufficient] by DISCH_THEN ((o) ASSUME_TAC SYM), sufficient2;
qed by ASM_SIMP_TAC [IMP_CONJ; BETWEEN_MIDPOINT; lemma], sufficient;
|miz}));;

let ISOSCELES_TRIANGLE_5 = Miz3_inline.prove
 (`!A B C D:real^N.
        ~collinear{D,C,A} /\ between D (A,B) /\
        angle(A,C,D) = angle(B,C,D) /\ orthogonal (A - B) (C - D)
        ==> dist(A,C) = dist(B,C)`,
  ("@binding:100/isosceles.ml:148:4:ISOSCELES_TRIANGLE_5:0", {miz|!(A:real^N) B C D. (~collinear {D, C, A} /\
between D (A,B) /\
angle (A,C,D) = angle (B,C,D) /\
orthogonal (A - B) (C - D)
==> dist (A,C) = dist (B,C))
proof
  let A B C D be real^N;
  cases;
  suppose C = D [case_hyp];
  qed by ASM_REWRITE_TAC [INSERT_AC; COLLINEAR_2], case_hyp;
  suppose ~(C = D) [case_hyp2];
    now [sufficient]
      assume ~collinear {D, C, A} [hyp];
      thus between D (A,B) /\
      angle (A,C,D) = angle (B,C,D) /\
      orthogonal (A - B) (C - D)
      ==> dist (A,C) = dist (B,C)
      proof
        between D (A,B) /\
        angle (A,C,D) = angle (B,C,D) /\
        orthogonal (A - B) (C - D) /\
        ~(C = D)
        ==> dist (A,C) = dist (B,C) [sufficient3]
        proof
          cases;
          suppose A = B [case_hyp3];
          qed by ASM_REWRITE_TAC [], case_hyp3;
          suppose ~(A = B) [case_hyp4];
            cases;
            suppose C = A [case_hyp5];
              now [sufficient4]
                assume between D (A,B) [hyp2];
                thus angle (A,C,D) = angle (B,C,D) /\ orthogonal (A - B) (C - D) /\ ~(C = D)
                ==> dist (A,C) = dist (B,C)
                proof
                  D = A \/ D = B \/ angle (A,D,B) = pi
                  ==> pi / &2 = angle (B,A,D) /\ orthogonal (A - B) (A - D) /\ ~(A = D)
                  ==> dist (A,A) = dist (B,A) [sufficient6]
                  proof
                    cases;
                    suppose D = A [case_hyp6];
                    qed by ASM_REWRITE_TAC [], case_hyp6;
                    suppose ~(D = A) [case_hyp7];
                      D = B \/ angle (A,D,B) = pi
                      ==> pi / &2 = angle (B,A,D) /\ orthogonal (A - B) (A - D)
                      ==> dist (A,A) = dist (B,A) [sufficient7]
                      proof
                        cases;
                        suppose D = B [case_hyp8];
                        qed by (ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC
                          [ANGLE_REFL_MID; REAL_ARITH `x / &2 = &0 <=> x = &0`; PI_NZ]), hyp, case_hyp4, case_hyp5, hyp2, case_hyp7, case_hyp8;
                        suppose ~(D = B) [case_hyp9];
                          angle (D,B,A) = &0 /\
                          angle (A,B,D) = &0 /\
                          angle (D,A,B) = &0 /\
                          angle (B,A,D) = &0
                          ==> pi / &2 = angle (B,A,D) /\ orthogonal (A - B) (A - D)
                          ==> dist (A,A) = dist (B,A) [sufficient9] by (MP_TAC PI_NZ THEN REAL_ARITH_TAC), hyp, case_hyp4, case_hyp5, hyp2, case_hyp7, case_hyp9;
                          angle (A,D,B) = pi
                          ==> pi / &2 = angle (B,A,D) /\ orthogonal (A - B) (A - D)
                          ==> dist (A,A) = dist (B,A) [sufficient8] by DISCH_THEN ((o) MP_TAC (MATCH_MP ANGLE_EQ_PI_OTHERS)), hyp, case_hyp4, case_hyp5, hyp2, case_hyp7, case_hyp9, sufficient9;
                        qed by ASM_REWRITE_TAC [], hyp, case_hyp4, case_hyp5, hyp2, case_hyp7, case_hyp9, sufficient8;
                      end;
                    qed by ASM_REWRITE_TAC [], hyp, case_hyp4, case_hyp5, hyp2, case_hyp7, sufficient7;
                  end;
                  pi / &2 = angle (B,A,D) /\ orthogonal (A - B) (A - D) /\ ~(A = D)
                  ==> dist (A,A) = dist (B,A) [sufficient5] by FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [BETWEEN_ANGLE])), hyp, case_hyp4, case_hyp5, hyp2, sufficient6;
                qed by ASM_REWRITE_TAC [ANGLE_REFL], hyp, case_hyp4, case_hyp5, hyp2, sufficient5;
              end;
            qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), hyp, case_hyp4, case_hyp5, sufficient4;
            suppose ~(C = A) [case_hyp10];
              cases;
              suppose C = B [case_hyp11];
                now [sufficient10]
                  assume between D (A,B) [hyp3];
                  thus angle (A,C,D) = angle (B,C,D) /\ orthogonal (A - B) (C - D) /\ ~(C = D)
                  ==> dist (A,C) = dist (B,C)
                  proof
                    D = A \/ D = B \/ angle (A,D,B) = pi
                    ==> angle (A,B,D) = pi / &2 /\ orthogonal (A - B) (B - D) /\ ~(B = D)
                    ==> dist (A,B) = dist (B,B) [sufficient12]
                    proof
                      cases;
                      suppose D = B [case_hyp12];
                      qed by ASM_REWRITE_TAC [], hyp, case_hyp4, case_hyp10, case_hyp11, hyp3, case_hyp12;
                      suppose ~(D = B) [case_hyp13];
                        D = A \/ angle (A,D,B) = pi
                        ==> angle (A,B,D) = pi / &2 /\ orthogonal (A - B) (B - D)
                        ==> dist (A,B) = dist (B,B) [sufficient13]
                        proof
                          cases;
                          suppose D = A [case_hyp14];
                          qed by (ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC
                            [ANGLE_REFL_MID; REAL_ARITH `&0 = x / &2 <=> x = &0`; PI_NZ]), hyp, case_hyp4, case_hyp10, case_hyp11, hyp3, case_hyp13, case_hyp14;
                          suppose ~(D = A) [case_hyp15];
                            angle (D,B,A) = &0 /\
                            angle (A,B,D) = &0 /\
                            angle (D,A,B) = &0 /\
                            angle (B,A,D) = &0
                            ==> angle (A,B,D) = pi / &2 /\ orthogonal (A - B) (B - D)
                            ==> dist (A,B) = dist (B,B) [sufficient15] by (MP_TAC PI_NZ THEN REAL_ARITH_TAC), hyp, case_hyp4, case_hyp10, case_hyp11, hyp3, case_hyp13, case_hyp15;
                            angle (A,D,B) = pi
                            ==> angle (A,B,D) = pi / &2 /\ orthogonal (A - B) (B - D)
                            ==> dist (A,B) = dist (B,B) [sufficient14] by DISCH_THEN ((o) MP_TAC (MATCH_MP ANGLE_EQ_PI_OTHERS)), hyp, case_hyp4, case_hyp10, case_hyp11, hyp3, case_hyp13, case_hyp15, sufficient15;
                          qed by ASM_REWRITE_TAC [], hyp, case_hyp4, case_hyp10, case_hyp11, hyp3, case_hyp13, case_hyp15, sufficient14;
                        end;
                      qed by ASM_REWRITE_TAC [], hyp, case_hyp4, case_hyp10, case_hyp11, hyp3, case_hyp13, sufficient13;
                    end;
                    angle (A,B,D) = pi / &2 /\ orthogonal (A - B) (B - D) /\ ~(B = D)
                    ==> dist (A,B) = dist (B,B) [sufficient11] by FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [BETWEEN_ANGLE])), hyp, case_hyp4, case_hyp10, case_hyp11, hyp3, sufficient12;
                  qed by ASM_REWRITE_TAC [ANGLE_REFL], hyp, case_hyp4, case_hyp10, case_hyp11, hyp3, sufficient11;
                end;
              qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), hyp, case_hyp4, case_hyp10, case_hyp11, sufficient10;
              suppose ~(C = B) [case_hyp16];
                between D (A,B)
                ==> angle (A,C,D) = angle (B,C,D)
                ==> angle (A,D,C) = pi / &2
                ==> angle (B,D,C) = pi / &2
                ==> ~(C = D)
                ==> dist (A,C) = dist (B,C) [sufficient16]
                proof
                  assume between D (A,B) [hyp4];
                  assume angle (A,C,D) = angle (B,C,D) [hyp5];
                  assume angle (A,D,C) = pi / &2 [hyp6];
                  assume angle (B,D,C) = pi / &2 [hyp7];
                  assume ~(C = D) [hyp8];
                  angle (D,C,A) = angle (D,C,B) /\
                  dist (D,C) = dist (D,C) /\
                  angle (C,D,A) = angle (C,D,B) /\
                  ~collinear {D, C, A} [first] by (ONCE_REWRITE_TAC [ANGLE_SYM] THEN ASM_REWRITE_TAC []), hyp, case_hyp4, case_hyp10, case_hyp16, hyp4, hyp5, hyp6, hyp7, hyp8;
                  dist (D,C) = dist (D,C) /\
                  dist (C,A) = dist (C,B) /\
                  dist (A,D) = dist (B,D) /\
                  angle (D,C,A) = angle (D,C,B) /\
                  angle (C,A,D) = angle (C,B,D) /\
                  angle (A,D,C) = angle (B,D,C)
                  ==> dist (A,C) = dist (B,C) [second] by MESON_TAC [DIST_SYM], hyp, case_hyp4, case_hyp10, case_hyp16, hyp4, hyp5, hyp6, hyp7, hyp8;
                  (angle (D,C,A) = angle (D,C,B) /\
                   dist (D,C) = dist (D,C) /\
                   angle (C,D,A) = angle (C,D,B) /\
                   ~collinear {D, C, A}
                   ==> dist (D,C) = dist (D,C) /\
                       dist (C,A) = dist (C,B) /\
                       dist (A,D) = dist (B,D) /\
                       angle (D,C,A) = angle (D,C,B) /\
                       angle (C,A,D) = angle (C,B,D) /\
                       angle (A,D,C) = angle (B,D,C))
                  ==> dist (A,C) = dist (B,C) [sufficient17] by ANTS_TAC, hyp, case_hyp4, case_hyp10, case_hyp16, hyp4, hyp5, hyp6, hyp7, hyp8, first, second;
                qed by MP_TAC
                  (ISPECL
                     [`D:real^N`;
                     `C:real^N`;
                     `A:real^N`;
                     `D:real^N`;
                     `C:real^N`;
                     `B:real^N`] CONGRUENT_TRIANGLES_ASA_FULL), hyp, case_hyp4, case_hyp10, case_hyp16, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient17;
              qed by ASM_SIMP_TAC [IMP_CONJ; lemma], hyp, case_hyp4, case_hyp10, case_hyp16, sufficient16;
            end;
          end;
        end;
        ~(C = D)
        ==> between D (A,B) /\
            angle (A,C,D) = angle (B,C,D) /\
            orthogonal (A - B) (C - D)
        ==> dist (A,C) = dist (B,C) [sufficient2] by REWRITE_TAC [GSYM IMP_CONJ_ALT; GSYM CONJ_ASSOC], sufficient3;
      qed by MATCH_MP_TAC, sufficient2, case_hyp2;
    end;
  qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), case_hyp2, sufficient;
end;
|miz}));;

let ISOSCELES_TRIANGLE_6 = Miz3_inline.prove
 (`!A B C D:real^N.
        ~collinear{D,C,A} /\ D = midpoint(A,B) /\ angle(A,C,D) = angle(B,C,D)
        ==> dist(A,C) = dist(B,C)`,
  ("@binding:100/isosceles.ml:190:4:ISOSCELES_TRIANGLE_6:0", {miz|!(A:real^N) B C D. (~collinear {D, C, A} /\
D = midpoint (A,B) /\
angle (A,C,D) = angle (B,C,D)
==> dist (A,C) = dist (B,C))
proof
  let A B C D be real^N;
  now [sufficient]
    assume ~collinear {D, C, A} [hyp];
    assume midpoint (A,B) = D [hyp2];
    assume angle (B,C,D) = angle (A,C,D) [hyp3];
    thus dist (A,C) = dist (B,C)
    proof
      cases;
      suppose A = B [case_hyp];
      qed by ASM_REWRITE_TAC [], case_hyp;
      suppose ~(A = B) [case_hyp2];
        now [first]
          assume angle (C,B,D) = angle (C,A,D) [hyp4];
          thus dist (A,C) = dist (B,C)
          proof
            angle (D,C,A) = angle (D,C,B) /\
            angle (C,A,D) = angle (C,B,D) /\
            dist (D,C) = dist (D,C) /\
            ~collinear {D, C, A} [first2]
            proof
              angle (D,C,A) = angle (D,C,B) [sufficient10] by (ONCE_REWRITE_TAC [ANGLE_SYM] THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3, case_hyp2, hyp4;
            qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, case_hyp2, hyp4, sufficient10;
            dist (D,A) = dist (D,B) /\ dist (C,A) = dist (C,B)
            ==> dist (A,C) = dist (B,C) [second] by MESON_TAC [DIST_SYM], hyp, hyp2, hyp3, case_hyp2, hyp4;
            (angle (D,C,A) = angle (D,C,B) /\
             angle (C,A,D) = angle (C,B,D) /\
             dist (D,C) = dist (D,C) /\
             ~collinear {D, C, A}
             ==> dist (D,A) = dist (D,B) /\ dist (C,A) = dist (C,B))
            ==> dist (A,C) = dist (B,C) [sufficient9] by ANTS_TAC, hyp, hyp2, hyp3, case_hyp2, hyp4, first2, second;
          qed by MP_TAC
            (ISPECL
               [`D:real^N`;
               `C:real^N`;
               `A:real^N`;
               `D:real^N`;
               `C:real^N`;
               `B:real^N`] CONGRUENT_TRIANGLES_AAS), hyp, hyp2, hyp3, case_hyp2, hyp4, sufficient9;
        end;
        now [second2]
          assume angle (C,B,D) = pi - angle (C,A,D) [hyp5];
          thus dist (A,C) = dist (B,C)
          proof
            angle (A,B,C) = angle (C,B,D) /\ angle (B,A,C) = angle (C,A,D) [first3]
            proof
              thus angle (A,B,C) = angle (C,B,D)
              proof
                (A = B \/ A = B \/ angle (A,midpoint (A,B),B) = pi) /\
                (A = B \/ A = B \/ angle (B,midpoint (A,B),A) = pi)
                ==> angle (A,B,midpoint (A,B)) = &0 [sufficient24] by (ASM_REWRITE_TAC [] THEN MESON_TAC [ANGLE_EQ_PI_OTHERS]), hyp, hyp2, hyp3, case_hyp2, hyp5;
                (midpoint (A,B) = A \/
                 midpoint (A,B) = B \/
                 angle (A,midpoint (A,B),B) = pi) /\
                (midpoint (A,B) = B \/
                 midpoint (A,B) = A \/
                 angle (B,midpoint (A,B),A) = pi)
                ==> angle (A,B,midpoint (A,B)) = &0 [sufficient23] by REWRITE_TAC [MIDPOINT_EQ_ENDPOINT], sufficient24;
                (D = A \/ D = B \/ angle (A,D,B) = pi) /\
                (D = B \/ D = A \/ angle (B,D,A) = pi)
                ==> angle (A,B,D) = &0 [sufficient22] by EXPAND_TAC "D", hyp, hyp2, hyp3, case_hyp2, hyp5, sufficient23;
                between (midpoint (A,B)) (A,B) /\ between (midpoint (A,B)) (B,A)
                ==> angle (A,B,D) = &0 [sufficient21] by ASM_REWRITE_TAC [BETWEEN_ANGLE], hyp, hyp2, hyp3, case_hyp2, hyp5, sufficient22;
                angle (A,B,D) = &0 [sufficient20] by MP_TAC
                  (ISPECL [`A:real^N`; `B:real^N`] BETWEEN_MIDPOINT), hyp, hyp2, hyp3, case_hyp2, hyp5, sufficient21;
                angle (C,B,A) = angle (C,B,D) [sufficient19] by MATCH_MP_TAC ANGLE_EQ_0_LEFT, sufficient20;
              qed by GEN_REWRITE_TAC LAND_CONV [ANGLE_SYM], hyp, hyp2, hyp3, case_hyp2, hyp5, sufficient19;
              thus angle (B,A,C) = angle (C,A,D)
              proof
                (A = B \/ A = B \/ angle (A,midpoint (A,B),B) = pi) /\
                (A = B \/ A = B \/ angle (B,midpoint (A,B),A) = pi)
                ==> angle (B,A,midpoint (A,B)) = &0 [sufficient18] by (ASM_REWRITE_TAC [] THEN MESON_TAC [ANGLE_EQ_PI_OTHERS]), hyp, hyp2, hyp3, case_hyp2, hyp5;
                (midpoint (A,B) = A \/
                 midpoint (A,B) = B \/
                 angle (A,midpoint (A,B),B) = pi) /\
                (midpoint (A,B) = B \/
                 midpoint (A,B) = A \/
                 angle (B,midpoint (A,B),A) = pi)
                ==> angle (B,A,midpoint (A,B)) = &0 [sufficient17] by REWRITE_TAC [MIDPOINT_EQ_ENDPOINT], sufficient18;
                (D = A \/ D = B \/ angle (A,D,B) = pi) /\
                (D = B \/ D = A \/ angle (B,D,A) = pi)
                ==> angle (B,A,D) = &0 [sufficient16] by EXPAND_TAC "D", hyp, hyp2, hyp3, case_hyp2, hyp5, sufficient17;
                between (midpoint (A,B)) (A,B) /\ between (midpoint (A,B)) (B,A)
                ==> angle (B,A,D) = &0 [sufficient15] by ASM_REWRITE_TAC [BETWEEN_ANGLE], hyp, hyp2, hyp3, case_hyp2, hyp5, sufficient16;
                angle (B,A,D) = &0 [sufficient14] by MP_TAC
                  (ISPECL [`A:real^N`; `B:real^N`] BETWEEN_MIDPOINT), hyp, hyp2, hyp3, case_hyp2, hyp5, sufficient15;
                angle (C,A,B) = angle (C,A,D) [sufficient13] by MATCH_MP_TAC ANGLE_EQ_0_LEFT, sufficient14;
              qed by GEN_REWRITE_TAC LAND_CONV [ANGLE_SYM], hyp, hyp2, hyp3, case_hyp2, hyp5, sufficient13;
            end;
            angle (C,A,D) + angle (C,B,D) + angle (B,C,A) = pi
            ==> dist (A,C) = dist (B,C) [second3]
            proof
              angle (B,C,A) = &0 ==> dist (A,C) = dist (B,C) [sufficient25]
              proof
                cases;
                suppose B = C [case_hyp3];
                  cases;
                  suppose A = C [case_hyp4];
                  qed by ASM_REWRITE_TAC
                    [ANGLE_REFL; REAL_ARITH `p / &2 = &0 <=> p = &0`], hyp, hyp2, hyp3, case_hyp2, hyp5, case_hyp3, case_hyp4;
                  suppose ~(A = C) [case_hyp5];
                  qed by ASM_REWRITE_TAC [ANGLE_REFL; REAL_ARITH `p / &2 = &0 <=> p = &0`; PI_NZ], hyp, hyp2, hyp3, case_hyp2, hyp5, case_hyp3, case_hyp5;
                end;
                suppose ~(B = C) [case_hyp6];
                  cases;
                  suppose A = C [case_hyp7];
                  qed by ASM_REWRITE_TAC [ANGLE_REFL; REAL_ARITH `p / &2 = &0 <=> p = &0`; PI_NZ], hyp, hyp2, hyp3, case_hyp2, hyp5, case_hyp6, case_hyp7;
                  suppose ~(A = C) [case_hyp8];
                    assume angle (B,C,A) = &0 [hyp6];
                    (exists c. B - A = c % (C - A))
                    ==> inv (&2) % (A + B) = A \/
                        (exists c. inv (&2) % (A + B) - A = c % (C - A)) [sufficient35] by (REWRITE_TAC
                      [VECTOR_ARITH `inv(&2) % (A + B) - A = inv(&2) % (B - A)`] THEN MESON_TAC [VECTOR_MUL_ASSOC]), hyp2, hyp3, case_hyp2, hyp5, case_hyp6, case_hyp8, hyp6;
                    (exists c. B - A = c % (C - A))
                    ==> midpoint (A,B) = A \/ (exists c. midpoint (A,B) - A = c % (C - A)) [sufficient34] by REWRITE_TAC [midpoint], sufficient35;
                    (exists c. B - A = c % (C - A))
                    ==> D = A \/ (exists c. D - A = c % (C - A)) [sufficient33] by EXPAND_TAC "D", hyp2, hyp3, case_hyp2, hyp5, case_hyp6, case_hyp8, hyp6, sufficient34;
                    C - A = vec 0 \/ B - A = vec 0 \/ (exists c. B - A = c % (C - A))
                    ==> C - A = vec 0 \/ D - A = vec 0 \/ (exists c. D - A = c % (C - A)) [sufficient32] by ASM_REWRITE_TAC [VECTOR_SUB_EQ], hyp2, hyp3, case_hyp2, hyp5, case_hyp6, case_hyp8, hyp6, sufficient33;
                    collinear {vec 0, C - A, B - A} ==> collinear {vec 0, C - A, D - A} [sufficient31] by REWRITE_TAC [COLLINEAR_LEMMA], sufficient32;
                    collinear {C, A, B} ==> collinear {C, A, D} [sufficient30] by ONCE_REWRITE_TAC [COLLINEAR_3], sufficient31;
                    collinear {B, C, A} ==> collinear {D, C, A} [sufficient29] by ONCE_REWRITE_TAC [SET_RULE `{bd,c,a} = {c,a,bd}`], sufficient30;
                    ~collinear {D, C, A}
                    ==> collinear {B, C, A}
                    ==> dist (A,C) = dist (B,C) [sufficient28] by MATCH_MP_TAC (TAUT `(q ==> p) ==> ~p ==> q ==> r`), sufficient29;
                    collinear {B, C, A} ==> dist (A,C) = dist (B,C) [sufficient27] by MATCH_MP_TAC, sufficient28, hyp;
                    (~(B = C) /\ ~(C = A)
                     ==> (collinear {B, C, A} <=> angle (B,C,A) = &0 \/ angle (B,C,A) = pi))
                    ==> dist (A,C) = dist (B,C) [sufficient26] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, case_hyp2, hyp5, case_hyp6, case_hyp8, hyp6, sufficient27;
                  qed by MP_TAC
                    (ISPECL
                       [`B:real^N`; `C:real^N`; `A:real^N`]
                       COLLINEAR_ANGLE), hyp, hyp2, hyp3, case_hyp2, hyp5, case_hyp6, case_hyp8, hyp6, sufficient26;
                end;
              end;
            qed by ASM_REWRITE_TAC [REAL_ARITH `a + pi - a + x = pi <=> x = &0`], hyp, hyp2, hyp3, case_hyp2, hyp5, sufficient25;
            angle (B,A,C) + angle (A,B,C) + angle (B,C,A) = pi
            ==> dist (A,C) = dist (B,C) [sufficient12] by SUBGOAL_THEN
              `angle(A:real^N,B,C) = angle(C,B,D) /\
                              angle(B,A,C) = angle(C,A,D)`
              (CONJUNCTS_THEN SUBST1_TAC), hyp, hyp2, hyp3, case_hyp2, hyp5, first3, second3;
            (~(A = B /\ B = C /\ A = C)
             ==> angle (B,A,C) + angle (A,B,C) + angle (B,C,A) = pi)
            ==> dist (A,C) = dist (B,C) [sufficient11] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, case_hyp2, hyp5, sufficient12;
          qed by MP_TAC
            (ISPECL
               [`A:real^N`; `B:real^N`; `C:real^N`]
               TRIANGLE_ANGLE_SUM), hyp, hyp2, hyp3, case_hyp2, hyp5, sufficient11;
        end;
        angle (C,B,D) = angle (C,A,D) \/ angle (C,B,D) = pi - angle (C,A,D)
        ==> dist (A,C) = dist (B,C) [sufficient8] by STRIP_TAC, hyp, hyp2, hyp3, case_hyp2, first, second2;
        sin (angle (C,B,midpoint (A,B))) * dist (A,B) / &2 =
        sin (angle (C,A,midpoint (A,B))) * dist (A,B) / &2
        ==> dist (A,C) = dist (B,C) [sufficient7] by ASM_SIMP_TAC
          [REAL_EQ_MUL_RCANCEL; REAL_LT_IMP_NZ; REAL_HALF; DIST_POS_LT; SIN_ANGLE_EQ], hyp, hyp2, hyp3, case_hyp2, sufficient8;
        sin (angle (C,B,midpoint (A,B))) * dist (B,midpoint (A,B)) =
        sin (angle (C,A,midpoint (A,B))) * dist (A,midpoint (A,B))
        ==> dist (A,C) = dist (B,C) [sufficient6] by REWRITE_TAC [DIST_MIDPOINT], sufficient7;
        sin (angle (C,B,D)) * dist (B,D) = sin (angle (C,A,D)) * dist (A,D)
        ==> dist (A,C) = dist (B,C) [sufficient5] by EXPAND_TAC "D", hyp, hyp2, hyp3, case_hyp2, sufficient6;
        sin (angle (A,C,D)) * dist (C,D) = sin (angle (C,B,D)) * dist (B,D)
        ==> sin (angle (A,C,D)) * dist (C,D) = sin (angle (C,A,D)) * dist (A,D)
        ==> dist (A,C) = dist (B,C) [sufficient4] by DISCH_THEN SUBST1_TAC, hyp, hyp2, hyp3, case_hyp2, sufficient5;
        sin (angle (B,C,D)) * dist (C,D) = sin (angle (C,B,D)) * dist (B,D)
        ==> sin (angle (A,C,D)) * dist (C,D) = sin (angle (C,A,D)) * dist (A,D)
        ==> dist (A,C) = dist (B,C) [sufficient3] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, case_hyp2, sufficient4;
        sin (angle (A,C,D)) * dist (C,D) = sin (angle (C,A,D)) * dist (A,D)
        ==> dist (A,C) = dist (B,C) [sufficient2] by MP_TAC
          (ISPECL
             [`B:real^N`; `C:real^N`; `D:real^N`]
             LAW_OF_SINES), hyp, hyp2, hyp3, case_hyp2, sufficient3;
      qed by MP_TAC
        (ISPECL
           [`A:real^N`; `C:real^N`; `D:real^N`]
           LAW_OF_SINES), hyp, hyp2, hyp3, case_hyp2, sufficient2;
    end;
  end;
qed by DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM), sufficient;
|miz}));;

(* ========================================================================= *)
(* Some formalization around a cute puzzle on stackexchange.                 *)
(*                                                                           *)
(* See https://math.stackexchange.com/questions/4892153, in particular the   *)
(* observation from Dario extending Carl Schildkraut's proof to equivalence. *)
(*                                                                           *)
(* A polygon with its vertices on the unit circle is closed under complex    *)
(* multiplication iff the vertices are n'th roots of unity for some n.       *)
(* ========================================================================= *)

needs "Multivariate/transcendentals.ml";;

(* ------------------------------------------------------------------------- *)
(* Actually set up the circle group of unimodular complex numbers.           *)
(* ------------------------------------------------------------------------- *)

let circle_group = new_definition
 `circle_group = group({z| norm z = &1},Cx(&1),complex_inv,complex_mul)`;;

let CIRCLE_GROUP = Miz3_inline.prove_block
 (`group_carrier circle_group = {z | norm z = &1} /\
   group_id circle_group = Cx(&1) /\
   group_inv circle_group = complex_inv /\
   group_mul circle_group = complex_mul`,
  ("@binding:Examples/complexpolygon.ml:20:4:CIRCLE_GROUP:0", {miz|proof
  now [sufficient7]
    let z be real^2;
    thus norm z = &1 ==> inv z * z = Cx (&1) /\ z * inv z = Cx (&1)
    proof
      cases;
      suppose z = Cx (&0) [case_hyp];
      qed by ASM_REWRITE_TAC [COMPLEX_NORM_0; REAL_OF_NUM_EQ; ARITH_EQ], case_hyp;
      suppose ~(z = Cx (&0)) [case_hyp2];
        ~(z = Cx (&0)) ==> inv z * z = Cx (&1) /\ z * inv z = Cx (&1) [sufficient9] by CONV_TAC COMPLEX_FIELD;
        inv z * z = Cx (&1) /\ z * inv z = Cx (&1) [sufficient8] by MATCH_MP_TAC, sufficient9, case_hyp2;
      qed by DISCH_THEN (K ALL_TAC), case_hyp2, sufficient8;
    end;
  end;
  forall x. norm x = &1 ==> inv x * x = Cx (&1) /\ x * inv x = Cx (&1) [sufficient6] by X_GEN_TAC `z:complex`, sufficient7;
  (forall x y z.
       norm x = &1 /\ norm y = &1 /\ norm z = &1
       ==> x * y * z = (x * y) * z) /\
  (forall x. norm x = &1 ==> inv x * x = Cx (&1) /\ x * inv x = Cx (&1)) [sufficient5] by REWRITE_TAC [COMPLEX_MUL_ASSOC], sufficient6;
  abs (&1) = &1 /\
  (forall x. (norm :real^2->real) x = &1 ==> inv (&1) = &1) /\
  (forall x y.
       (norm :real^2->real) x = &1 /\ (norm :real^2->real) y = &1
       ==> &1 * &1 = &1) /\
  (forall x y z.
       (norm :real^2->real) x = &1 /\
       (norm :real^2->real) y = &1 /\
       (norm :real^2->real) z = &1
       ==> x * y * z = (x * y) * z) /\
  (forall x.
       (norm :real^2->real) x = &1
       ==> inv x * x = Cx (&1) /\ x * inv x = Cx (&1)) [sufficient4] by CONV_TAC REAL_RAT_REDUCE_CONV, sufficient5;
  norm (Cx (&1)) = &1 /\
  (forall x. norm x = &1 ==> norm (inv x) = &1) /\
  (forall x y. norm x = &1 /\ norm y = &1 ==> norm (x * y) = &1) /\
  (forall x y z.
       norm x = &1 /\ norm y = &1 /\ norm z = &1
       ==> x * y * z = (x * y) * z) /\
  (forall x. norm x = &1 ==> inv x * x = Cx (&1) /\ x * inv x = Cx (&1)) [sufficient3] by SIMP_TAC [COMPLEX_NORM_INV; COMPLEX_NORM_MUL; COMPLEX_NORM_CX], sufficient4;
  Cx (&1) IN {z | norm z = &1} /\
  (forall x. x IN {z | norm z = &1} ==> inv x IN {z | norm z = &1}) /\
  (forall x y.
       x IN {z | norm z = &1} /\ y IN {z | norm z = &1}
       ==> x * y IN {z | norm z = &1}) /\
  (forall x y z.
       x IN {z | norm z = &1} /\
       y IN {z | norm z = &1} /\
       z IN {z | norm z = &1}
       ==> x * y * z = (x * y) * z) /\
  (forall x.
       x IN {z | norm z = &1} ==> Cx (&1) * x = x /\ x * Cx (&1) = x) /\
  (forall x.
       x IN {z | norm z = &1}
       ==> inv x * x = Cx (&1) /\ x * inv x = Cx (&1)) [sufficient2] by REWRITE_TAC [IN_ELIM_THM; COMPLEX_MUL_LID; COMPLEX_MUL_RID], sufficient3;
  group_operations circle_group = {z | norm z = &1},Cx (&1),inv,(*) [sufficient] by REWRITE_TAC [circle_group; GSYM (CONJUNCT2 group_tybij)], sufficient2;
qed by REWRITE_TAC [group_carrier; group_id; group_inv; group_mul; GSYM PAIR_EQ], sufficient;
|miz}));;

let ABELIAN_CIRCLE_GROUP = Miz3_inline.prove_block
 (`abelian_group circle_group`,
  ("@binding:Examples/complexpolygon.ml:34:4:ABELIAN_CIRCLE_GROUP:0", {miz|by REWRITE_TAC [abelian_group; CIRCLE_GROUP; COMPLEX_MUL_SYM];
|miz}));;

let GROUP_POW_CIRCLE_GROUP = Miz3_inline.prove_block
 (`!z n. group_pow circle_group z n = z pow n`,
  ("@binding:Examples/complexpolygon.ml:38:4:GROUP_POW_CIRCLE_GROUP:0", {miz|proof
  let z be real^2;
  group_pow circle_group z 0 = z pow 0 [base] by ASM_REWRITE_TAC [group_pow; CIRCLE_GROUP; complex_pow];
  now [step]
    let n be num;
    assume group_pow circle_group z n = z pow n [hyp];
    thus group_pow circle_group z (SUC n) = z pow SUC n by ASM_REWRITE_TAC [group_pow; CIRCLE_GROUP; complex_pow], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let FINITE_SUBGROUP_OF_CIRCLE_GROUP = Miz3_inline.prove_block
 (`!s:complex->bool.
        FINITE s /\ s subgroup_of circle_group
        ==> ?n. 1 <= n /\ s = {z | z pow n = Cx(&1)}`,
  ("@binding:Examples/complexpolygon.ml:43:4:FINITE_SUBGROUP_OF_CIRCLE_GROUP:0", {miz|proof
  let s be real^2->bool;
  assume FINITE s /\ s subgroup_of circle_group [hyp];
  now [sufficient3]
    let z be real^2;
    assume z IN s [hyp2];
    assume forall y.
        y IN s
        ==> group_element_order (subgroup_generated circle_group s) y divides
            group_element_order (subgroup_generated circle_group s) z [hyp3];
    thus exists n. 1 <= n /\ s = {z | z pow n = Cx (&1)}
    proof
      set n = group_element_order (subgroup_generated circle_group s) z [definition];
      group_element_order (subgroup_generated circle_group s) z = n [fold] by SYM, definition;
      forall y.
          y IN s
          ==> group_element_order (subgroup_generated circle_group s) y divides
              n [given2] by SUBS, fold, hyp3;
      ~(n = 0) ==> 1 <= n /\ s = {z | z pow n = Cx (&1)} [sufficient6]
      proof
        assume ~(n = 0) [hyp4];
        FINITE {z | z pow n = Cx (&1)} /\ CARD {z | z pow n = Cx (&1)} <= n
        ==> s SUBSET {z | z pow n = Cx (&1)} /\
            CARD {z | z pow n = Cx (&1)} <= CARD s [sufficient10]
        proof
          assume FINITE {z | z pow n = Cx (&1)} /\ CARD {z | z pow n = Cx (&1)} <= n [hyp5];
          thus s SUBSET {z | z pow n = Cx (&1)}
          proof
            now [sufficient15]
              let w be real^2;
              thus w IN s ==> w pow n = Cx (&1)
              proof
                assume w IN s [hyp6];
                (w IN group_carrier (subgroup_generated circle_group s)
                 ==> (group_pow (subgroup_generated circle_group s) w n =
                      group_id (subgroup_generated circle_group s) <=>
                      group_element_order (subgroup_generated circle_group s) w divides
                      n))
                ==> w pow n = Cx (&1) [sufficient16] by ASM_SIMP_TAC
                  [CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                  CIRCLE_GROUP;
                  CONJUNCT2 SUBGROUP_GENERATED;
                  GROUP_POW_SUBGROUP_GENERATED;
                  GROUP_POW_CIRCLE_GROUP], hyp, hyp2, given2, fold, hyp4, hyp5, hyp6;
              qed by MP_TAC
                (ISPECL
                   [`subgroup_generated circle_group s`;
                   `w:complex`;
                   `n:num`] GROUP_POW_EQ_ID), hyp, hyp2, given2, fold, hyp4, hyp5, hyp6, sufficient16;
            end;
            forall x. x IN s ==> x pow n = Cx (&1) [sufficient14] by X_GEN_TAC `w:complex`, hyp, hyp2, given2, fold, hyp4, hyp5, sufficient15;
          qed by REWRITE_TAC [SUBSET; IN_ELIM_THM], sufficient14;
          thus CARD {z | z pow n = Cx (&1)} <= CARD s
          proof
            (z IN group_carrier (subgroup_generated circle_group s) /\
             FINITE (group_carrier (subgroup_generated circle_group s))
             ==> group_element_order (subgroup_generated circle_group s) z divides
                 CARD (group_carrier (subgroup_generated circle_group s)))
            ==> n <= CARD s [sufficient13] by (ASM_SIMP_TAC [CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN ASM_MESON_TAC [CARD_EQ_0; NOT_IN_EMPTY; DIVIDES_LE_IMP]), hyp, hyp2, given2, fold, hyp4, hyp5;
            n <= CARD s [sufficient12] by MP_TAC
              (ISPECL
                 [`subgroup_generated circle_group s`; `z:complex`]
                 GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER), hyp, hyp2, given2, fold, hyp4, hyp5, sufficient13;
            CARD {z | z pow n = Cx (&1)} <= n /\ n <= CARD s [sufficient11] by ASM_REWRITE_TAC [], hyp, hyp2, given2, fold, hyp4, hyp5, sufficient12;
          qed by TRANS_TAC LE_TRANS `n:num`, hyp, hyp2, given2, fold, hyp4, hyp5, sufficient11;
        end;
        (1 <= n
         ==> FINITE {z | z pow n = Cx (&1)} /\
             CARD {z | z pow n = Cx (&1)} <= n)
        ==> FINITE {z | z pow n = Cx (&1)} /\
            s SUBSET {z | z pow n = Cx (&1)} /\
            CARD {z | z pow n = Cx (&1)} <= CARD s [sufficient9] by ASM_SIMP_TAC [LE_1], hyp, hyp2, given2, fold, hyp4, sufficient10;
        FINITE {z | z pow n = Cx (&1)} /\
        s SUBSET {z | z pow n = Cx (&1)} /\
        CARD {z | z pow n = Cx (&1)} <= CARD s [sufficient8] by MP_TAC (SPEC `n:num` FINITE_CARD_COMPLEX_ROOTS_UNITY), hyp, hyp2, given2, fold, hyp4, sufficient9;
        s = {z | z pow n = Cx (&1)} [sufficient7] by MATCH_MP_TAC CARD_SUBSET_LE, sufficient8;
      qed by ASM_SIMP_TAC [LE_1], hyp, hyp2, given2, fold, hyp4, sufficient7;
      (FINITE (group_carrier (subgroup_generated circle_group s)) /\
       z IN group_carrier (subgroup_generated circle_group s)
       ==> ~(group_element_order (subgroup_generated circle_group s) z = 0))
      ==> 1 <= n /\ s = {z | z pow n = Cx (&1)} [sufficient5] by ASM_SIMP_TAC [CARRIER_SUBGROUP_GENERATED_SUBGROUP], hyp, hyp2, given2, fold, sufficient6;
      1 <= n /\ s = {z | z pow n = Cx (&1)} [sufficient4] by MP_TAC
        (ISPECL
           [`subgroup_generated circle_group s`; `z:complex`]
           FINITE_GROUP_ELEMENT_ORDER_NONZERO), hyp, hyp2, given2, fold, sufficient5;
    qed by EXISTS_TAC `n:num`, hyp, hyp2, given2, fold, sufficient4;
  end;
  (exists x.
       x IN s /\
       (forall y.
            y IN s
            ==> group_element_order (subgroup_generated circle_group s) y divides
                group_element_order (subgroup_generated circle_group s) x))
  ==> (exists n. 1 <= n /\ s = {z | z pow n = Cx (&1)}) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC), hyp, sufficient3;
  (abelian_group (subgroup_generated circle_group s) /\
   FINITE (group_carrier (subgroup_generated circle_group s))
   ==> (exists x.
            x IN group_carrier (subgroup_generated circle_group s) /\
            (forall y.
                 y IN group_carrier (subgroup_generated circle_group s)
                 ==> group_element_order
                     (subgroup_generated circle_group s)
                     y divides
                     group_element_order
                     (subgroup_generated circle_group s)
                     x)))
  ==> (exists n. 1 <= n /\ s = {z | z pow n = Cx (&1)}) [sufficient] by ASM_SIMP_TAC
    [CYCLIC_GROUP_ELEMENT_ORDER;
    CARRIER_SUBGROUP_GENERATED_SUBGROUP;
    ABELIAN_SUBGROUP_GENERATED;
    ABELIAN_CIRCLE_GROUP], hyp, sufficient2;
qed by MP_TAC
  (ISPEC `subgroup_generated circle_group s`
     ABELIAN_GROUP_ORDER_DIVIDES_MAXIMAL), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The nice observation from Dario combined with Carl Schildkraut's          *)
(* ------------------------------------------------------------------------- *)

let DARIO_LEMMA1 = Miz3_inline.prove_block
 (`!s:complex->bool.
      (!z. z IN s ==> norm z = &1)
      ==> ((!w z. w IN convex hull s /\ z IN convex hull s
                  ==> w * z IN convex hull s) <=>
           (!w z. w IN s /\ z IN s ==> w * z IN s))`,
  ("@binding:Examples/complexpolygon.ml:79:4:DARIO_LEMMA1:0", {miz|proof
  let s be real^2->bool;
  assume forall z. z IN s ==> norm z = &1 [hyp];
  now [forward]
    assume forall w z.
        w IN convex hull s /\ z IN convex hull s ==> w * z IN convex hull s [hyp2];
    let w z be real^2;
    assume w IN s /\ z IN s [hyp3];
    thus w * z IN s
    proof
      ~(exists y. y IN s /\ norm (w * z) < norm y) [sufficient3] by (ASM_SIMP_TAC [COMPLEX_NORM_MUL; REAL_MUL_LID] THEN ASM_MESON_TAC [REAL_LT_REFL]), hyp, hyp2, hyp3;
      (~(w * z IN s) ==> (exists y. y IN s /\ norm (w * z) < norm y))
      ==> w * z IN s [sufficient2] by MATCH_MP_TAC (TAUT `~q ==> (~p ==> q) ==> p`), sufficient3;
      (w * z IN convex hull s /\ ~(w * z IN s)
       ==> (exists y. y IN s /\ norm (w * z - Cx (&0)) < norm (y - Cx (&0))))
      ==> w * z IN s [sufficient] by ASM_SIMP_TAC [HULL_INC; COMPLEX_SUB_RZERO], hyp, hyp2, hyp3, sufficient2;
    qed by MP_TAC
      (ISPECL
         [`Cx(&0)`;
         `s:complex->bool`;
         `w * z:complex`] SIMPLEX_FURTHEST_LT_EXISTS), hyp, hyp2, hyp3, sufficient;
  end;
  now [backward]
    assume forall w z. w IN s /\ z IN s ==> w * z IN s [hyp4];
    let w z be real^2;
    assume w IN convex hull s /\ z IN convex hull s [hyp5];
    thus w * z IN convex hull s
    proof
      forall x. x IN {a * b | a IN s /\ b IN s} ==> x IN s [sufficient6] by ASM SET_TAC [], hyp, hyp4, hyp5;
      w * z IN convex hull {a * b | a IN s /\ b IN s}
      ==> w * z IN convex hull s [sufficient5] by MATCH_MP_TAC (REWRITE_RULE [SUBSET; RIGHT_IMP_FORALL_THM] HULL_MONO), sufficient6;
      (bilinear (*) /\ w IN convex hull s /\ z IN convex hull s
       ==> w * z IN convex hull {a * b | a IN s /\ b IN s})
      ==> w * z IN convex hull s [sufficient4] by ASM_REWRITE_TAC [BILINEAR_COMPLEX_MUL], hyp, hyp4, hyp5, sufficient5;
    qed by MP_TAC
      (ISPECL
         [`complex_mul`;
         `s:complex->bool`;
         `s:complex->bool`;
         `w:complex`;
         `z:complex`] BILINEAR_IN_CONVEX_HULL), hyp, hyp4, hyp5, sufficient4;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The other lemma                                                           *)
(* ------------------------------------------------------------------------- *)

let DARIO_LEMMA2 = Miz3_inline.prove_block
 (`!s:complex->bool.
        FINITE s /\ ~(s = {}) /\ (!z. z IN s ==> norm z = &1)
        ==> ((!w z. w IN s /\ z IN s ==> w * z IN s) <=>
             s subgroup_of circle_group)`,
  ("@binding:Examples/complexpolygon.ml:102:4:DARIO_LEMMA2:0", {miz|proof
  let s be real^2->bool;
  assume FINITE s /\ ~(s = {}) /\ (forall z. z IN s ==> norm z = &1) [hyp];
  (forall w z. w IN s /\ z IN s ==> w * z IN s) <=>
  s SUBSET group_carrier circle_group /\
  group_setmul circle_group s s SUBSET s [sufficient3] by (REWRITE_TAC [group_setmul; SUBSET; FORALL_IN_GSPEC; CIRCLE_GROUP] THEN ASM_REWRITE_TAC [IN_ELIM_THM]), hyp;
  (s subgroup_of circle_group <=>
   s SUBSET group_carrier circle_group /\
   group_setmul circle_group s s SUBSET s)
  ==> ((forall w z. w IN s /\ z IN s ==> w * z IN s) <=>
       s subgroup_of circle_group) [sufficient2] by DISCH_THEN SUBST1_TAC, hyp, sufficient3;
  (FINITE s
   ==> (s subgroup_of circle_group <=>
        s SUBSET group_carrier circle_group /\
        ~(s = {}) /\
        group_setmul circle_group s s SUBSET s))
  ==> ((forall w z. w IN s /\ z IN s ==> w * z IN s) <=>
       s subgroup_of circle_group) [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC
  (ISPECL [`circle_group`; `s:complex->bool`]
     FINITE_SUBGROUP_OF_SETWISE), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And so the finale.                                                        *)
(* ------------------------------------------------------------------------- *)

let DARIO = Miz3_inline.prove_block
 (`!s:complex->bool.
      FINITE s /\ ~(s = {}) /\ (!z. z IN s ==> norm z = &1)
      ==> ((!w z. w IN convex hull s /\ z IN convex hull s
                  ==> w * z IN convex hull s) <=>
           ?n. 1 <= n /\ s = {z | z pow n = Cx(&1)})`,
  ("@binding:Examples/complexpolygon.ml:118:4:DARIO:0", {miz|proof
  let s be real^2->bool;
  assume FINITE s /\ ~(s = {}) /\ (forall z. z IN s ==> norm z = &1) [hyp];
  (forall w z. w IN s /\ z IN s ==> w * z IN s)
  ==> (exists n. 1 <= n /\ s = {z | z pow n = Cx (&1)}) [forward] by ASM_SIMP_TAC [DARIO_LEMMA2; FINITE_SUBGROUP_OF_CIRCLE_GROUP], hyp;
  (exists n. 1 <= n /\ s = {z | z pow n = Cx (&1)})
  ==> (forall w z. w IN s /\ z IN s ==> w * z IN s) [backward]
  proof
    now [sufficient2]
      let n be num;
      assume s = {z | z pow n = Cx (&1)} [hyp3];
      thus forall w z. w IN s /\ z IN s ==> w * z IN s by ASM_SIMP_TAC [IN_ELIM_THM; COMPLEX_POW_MUL; COMPLEX_MUL_LID], hyp3;
    end;
  qed by STRIP_TAC, hyp, sufficient2;
  (forall w z. w IN s /\ z IN s ==> w * z IN s) <=>
  (exists n. 1 <= n /\ s = {z | z pow n = Cx (&1)}) [sufficient] by EQ_TAC, forward, backward;
qed by ASM_SIMP_TAC [DARIO_LEMMA1], hyp, sufficient;
|miz}));;

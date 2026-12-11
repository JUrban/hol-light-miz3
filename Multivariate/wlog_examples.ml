(* ========================================================================= *)
(* Examples of using the "without loss of generality" tactics.               *)
(* ========================================================================= *)

needs "Multivariate/wlog.ml";;

(* ------------------------------------------------------------------------- *)
(* Example 1.                                                                *)
(* ------------------------------------------------------------------------- *)

let lemma = Miz3_inline.prove
 (`(?y. y pow 2 = a) <=> &0 <= a`,
  ("@binding:Multivariate/wlog_examples.ml:11:4:lemma:0", {miz|parameter a be real;
(exists y. y pow 2 = a) <=> &0 <= a by MESON_TAC [SQRT_POW_2; REAL_LE_SQUARE; REAL_POW_2];
|miz}));;

let TRUONG_1 = Miz3_inline.prove
 (`!u1:real^3 u2 p a b.
     ~(u1 = u2) /\
     plane p /\
     {u1,u2} SUBSET p /\
     dist(u1,u2) <= a + b /\
     abs(a - b) < dist(u1,u2) /\
     &0 <= a /\
     &0 <= b
     ==> (?d1 d2.
              {d1, d2} SUBSET p /\
              &1 / &2 % (d1 + d2) IN affine hull {u1, u2} /\
              dist(d1,u1) = a /\
              dist(d1,u2) = b /\
              dist(d2,u1) = a /\
              dist(d2,u2) = b)`,
  (*** First, rotate the plane p to the special case z$3 = &0 ***)

  ("@binding:Multivariate/wlog_examples.ml:15:4:TRUONG_1:0", {miz|!(u1:real^3) u2 p a b. (~(u1 = u2) /\
plane p /\
{u1, u2} SUBSET p /\
dist (u1,u2) <= a + b /\
abs (a - b) < dist (u1,u2) /\
&0 <= a /\
&0 <= b
==> (exists d1 d2.
         {d1, d2} SUBSET p /\
         &1 / &2 % (d1 + d2) IN affine hull {u1, u2} /\
         dist (d1,u1) = a /\
         dist (d1,u2) = b /\
         dist (d2,u1) = a /\
         dist (d2,u2) = b))
proof
  forall u2.
      u2$2 = &0
      ==> (forall a b.
               ~(vec 0 = u2) /\
               plane {(z :real^3) | (z :real^3)$3 = &0} /\
               dist (vec 0,u2) <= a + b /\
               abs (a - b) < dist (vec 0,u2) /\
               &0 <= a /\
               &0 <= b
               ==> (exists (d1 :real^2) d2.
                        &1 / &2 % ((d1 :real^2) + d2) IN
                        affine hull {vec 0, u2} /\
                        dist ((d1 :real^2),vec 0) = a /\
                        dist ((d1 :real^2),u2) = b /\
                        dist (d2,vec 0) = a /\
                        dist (d2,u2) = b)) [sufficient10]
  proof
    let u2 be real^2;
    assume u2$2 = &0 [hyp];
    let a b be real;
    now [sufficient15]
      assume ~(u2$1 = &0) [hyp2];
      assume (plane :(real^3->bool)->bool) {z | z$3 = &0} [hyp3];
      assume &0 <= a + b [hyp4];
      assume u2$1 * u2$1 <= (a + b) pow 2 [hyp5];
      assume (a - b) pow 2 < u2$1 * u2$1 [hyp6];
      assume &0 <= a [hyp7];
      assume &0 <= b [hyp8];
      thus exists (d1 :real^2) (d2 :real^2).
          (exists u v.
               u + v = &1 /\
               &1 / &2 * ((d1 :real^2)$1 + (d2 :real^2)$1) = v * u2$1 /\
               &1 / &2 * ((d1 :real^2)$2 + (d2 :real^2)$2) = &0) /\
          (d1 :real^2)$1 * (d1 :real^2)$1 + (d1 :real^2)$2 * (d1 :real^2)$2 =
          a pow 2 /\
          ((d1 :real^2)$1 - u2$1) * ((d1 :real^2)$1 - u2$1) +
          (d1 :real^2)$2 * (d1 :real^2)$2 =
          b pow 2 /\
          (d2 :real^2)$1 * (d2 :real^2)$1 + (d2 :real^2)$2 * (d2 :real^2)$2 =
          a pow 2 /\
          ((d2 :real^2)$1 - u2$1) * ((d2 :real^2)$1 - u2$1) +
          (d2 :real^2)$2 * (d2 :real^2)$2 =
          b pow 2
      proof
        exists x y.
            x * x + y * y = a pow 2 /\
            (x - u2$1) * (x - u2$1) + y * y = b pow 2 /\
            x * x + --y * --y = a pow 2 /\
            (x - u2$1) * (x - u2$1) + --y * --y = b pow 2 [sufficient21]
        proof
          set u = u2$1 [definition];
          u2$1 = u [fold] by SYM, definition;
          ~(u = &0) [given2] by SUBS, fold, hyp2;
          u * u <= (a + b) pow 2 [given3] by SUBS, fold, hyp5;
          (a - b) pow 2 < u * u [given4] by SUBS, fold, hyp6;
          &0 <= u * u - (a - b) pow 2 /\ &0 <= (a + b) pow 2 - u * u
          ==> &0 <= (b * &2 * u) pow 2 - (a pow 2 - b pow 2 - u pow 2) pow 2 [sufficient33] by (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LE_MUL)) THEN REAL_ARITH_TAC), hyp, given2, hyp3, hyp4, hyp7, hyp8, fold;
          &0 <= u * u - (a - b) pow 2
          ==> &0 <= (a + b) pow 2 - u * u
          ==> &0 <= (b * &2 * u) pow 2 - (a pow 2 - b pow 2 - u pow 2) pow 2 [sufficient32] by REWRITE_TAC [IMP_IMP], sufficient33;
          (a - b) pow 2 <= u * u
          ==> u * u <= (a + b) pow 2
          ==> (a pow 2 - b pow 2 - u pow 2) pow 2 <= (b * &2 * u) pow 2 [sufficient31] by ONCE_REWRITE_TAC [GSYM REAL_SUB_LE], sufficient32;
          (a - b) pow 2 < u * u
          ==> u * u <= (a + b) pow 2
          ==> (a pow 2 - b pow 2 - u pow 2) pow 2 <= (b * &2 * u) pow 2 [sufficient30] by DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_IMP_LE)), hyp, given2, hyp3, hyp4, hyp7, hyp8, fold, sufficient31;
          (a pow 2 - b pow 2 - u pow 2) pow 2 <= (b * &2 * u) pow 2 [sufficient29] by MAP_EVERY UNDISCH_TAC
            [`u * u <= (a + b) pow 2`; `(a - b) pow 2 < u * u`], hyp, given2, hyp3, hyp4, given3, given4, hyp7, hyp8, fold, sufficient30;
          abs (a pow 2 - b pow 2 - u pow 2) <= abs b * abs (&2 * u) [sufficient28] by REWRITE_TAC [GSYM REAL_ABS_MUL; REAL_LE_SQUARE_ABS], sufficient29;
          abs ((a pow 2 - b pow 2 - u pow 2) / (&2 * u)) <= abs b [sufficient27] by ASM_SIMP_TAC
            [REAL_ABS_DIV;
            REAL_LE_LDIV_EQ;
            REAL_ARITH `~(u = &0) ==> &0 < abs(&2 * u)`], hyp, given2, hyp3, hyp4, given3, given4, hyp7, hyp8, fold, sufficient28;
          ((a pow 2 - b pow 2 - u pow 2) / (&2 * u)) pow 2 <= b pow 2 [sufficient26] by REWRITE_TAC [GSYM REAL_LE_SQUARE_ABS], sufficient27;
          &0 <= b pow 2 - ((u pow 2 + a pow 2 - b pow 2) / (&2 * u) - u) pow 2 [sufficient25] by ASM_SIMP_TAC
            [REAL_SUB_LE;
            REAL_FIELD
              `(u pow 2 + a - b) / (&2 * u) - u = (a - b - u pow 2) / (&2 * u)`], hyp, given2, hyp3, hyp4, given3, given4, hyp7, hyp8, fold, sufficient26;
          exists x y.
              x = (u pow 2 + a pow 2 - b pow 2) / (&2 * u) /\
              y pow 2 = b pow 2 - (x - u) pow 2 [sufficient24] by REWRITE_TAC
            [RIGHT_EXISTS_AND_THM;
            UNWIND_THM2;
            Miz3_import_facts.get "@binding:Multivariate/wlog_examples.ml:11:4:lemma:0"], sufficient25;
          exists x y.
              x * x + y * y = a pow 2 /\ (x - u) * (x - u) + y * y = b pow 2 [sufficient23] by ASM_SIMP_TAC
            [REAL_FIELD
               `~(u = &0)
              ==> (x * x + y * y = a pow 2 /\ (x - u) * (x - u) + y * y = b pow 2 <=>
                   x = (u pow 2 + a pow 2 - b pow 2) / (&2 * u) /\
                   y pow 2 = b pow 2 - (x - u) pow 2)`], hyp, given2, hyp3, hyp4, given3, given4, hyp7, hyp8, fold, sufficient24;
          exists x y.
              x * x + y * y = a pow 2 /\
              (x - u) * (x - u) + y * y = b pow 2 /\
              x * x + y * y = a pow 2 /\
              (x - u) * (x - u) + y * y = b pow 2 [sufficient22] by REWRITE_TAC [TAUT `a /\ b /\ a /\ b <=> a /\ b`], sufficient23;
          exists x y.
              x * x + y * y = a pow 2 /\
              (x - u) * (x - u) + y * y = b pow 2 /\
              x * x + --y * --y = a pow 2 /\
              (x - u) * (x - u) + --y * --y = b pow 2 [result] by REWRITE_TAC [REAL_ARITH `x + --y * --y:real = x + y * y`], sufficient22;
        qed by SUBS, definition, result;
        exists x y.
            (exists u v.
                 u = &1 - (&1 / &2 * (x + x)) / u2$1 /\
                 v = (&1 / &2 * (x + x)) / u2$1) /\
            x * x + y * y = a pow 2 /\
            (x - u2$1) * (x - u2$1) + y * y = b pow 2 /\
            x * x + --y * --y = a pow 2 /\
            (x - u2$1) * (x - u2$1) + --y * --y = b pow 2 [sufficient20] by REWRITE_TAC [RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM; EXISTS_REFL], sufficient21;
        exists x y.
            (exists u v. u + v = &1 /\ &1 / &2 * (x + x) = v * u2$1) /\
            x * x + y * y = a pow 2 /\
            (x - u2$1) * (x - u2$1) + y * y = b pow 2 /\
            x * x + --y * --y = a pow 2 /\
            (x - u2$1) * (x - u2$1) + --y * --y = b pow 2 [sufficient19] by ASM_SIMP_TAC
          [REAL_FIELD
             `~(a = &0)
            ==> (u + v = &1 /\ b = v * a <=> u = &1 - b / a /\ v = b / a)`], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient20;
        exists x y.
            (exists u v.
                 u + v = &1 /\
                 &1 / &2 * (x + x) = v * u2$1 /\
                 &1 / &2 * (y + --y) = &0) /\
            x * x + y * y = a pow 2 /\
            (x - u2$1) * (x - u2$1) + y * y = b pow 2 /\
            x * x + --y * --y = a pow 2 /\
            (x - u2$1) * (x - u2$1) + --y * --y = b pow 2 [sufficient18] by ASM_REWRITE_TAC [REAL_MUL_RZERO; REAL_ADD_LID; REAL_ADD_RINV], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient19;
        exists x y.
            (exists u v.
                 u + v = &1 /\
                 &1 / &2 *
                 ((vector :(real)list->real^2) [x; y]$1 +
                  (vector :(real)list->real^2) [x; --y]$1) =
                 v * u2$1 /\
                 &1 / &2 *
                 ((vector :(real)list->real^2) [x; y]$2 +
                  (vector :(real)list->real^2) [x; --y]$2) =
                 &0) /\
            (vector :(real)list->real^2) [x; y]$1 *
            (vector :(real)list->real^2) [x; y]$1 +
            (vector :(real)list->real^2) [x; y]$2 *
            (vector :(real)list->real^2) [x; y]$2 =
            a pow 2 /\
            ((vector :(real)list->real^2) [x; y]$1 - u2$1) *
            ((vector :(real)list->real^2) [x; y]$1 - u2$1) +
            (vector :(real)list->real^2) [x; y]$2 *
            (vector :(real)list->real^2) [x; y]$2 =
            b pow 2 /\
            (vector :(real)list->real^2) [x; --y]$1 *
            (vector :(real)list->real^2) [x; --y]$1 +
            (vector :(real)list->real^2) [x; --y]$2 *
            (vector :(real)list->real^2) [x; --y]$2 =
            a pow 2 /\
            ((vector :(real)list->real^2) [x; --y]$1 - u2$1) *
            ((vector :(real)list->real^2) [x; --y]$1 - u2$1) +
            (vector :(real)list->real^2) [x; --y]$2 *
            (vector :(real)list->real^2) [x; --y]$2 =
            b pow 2 [sufficient17] by SIMP_TAC
          [AFFINE_HULL_2;
          IN_ELIM_THM;
          CART_EQ;
          DIMINDEX_2;
          FORALL_2;
          VECTOR_2;
          VECTOR_ADD_COMPONENT;
          VECTOR_MUL_COMPONENT;
          VEC_COMPONENT;
          ARITH], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient18;
        exists x y x' y'.
            (exists u v.
                 u + v = &1 /\
                 &1 / &2 *
                 ((vector :(real)list->real^2) [x; y]$1 +
                  (vector :(real)list->real^2) [x'; y']$1) =
                 v * u2$1 /\
                 &1 / &2 *
                 ((vector :(real)list->real^2) [x; y]$2 +
                  (vector :(real)list->real^2) [x'; y']$2) =
                 &0) /\
            (vector :(real)list->real^2) [x; y]$1 *
            (vector :(real)list->real^2) [x; y]$1 +
            (vector :(real)list->real^2) [x; y]$2 *
            (vector :(real)list->real^2) [x; y]$2 =
            a pow 2 /\
            ((vector :(real)list->real^2) [x; y]$1 - u2$1) *
            ((vector :(real)list->real^2) [x; y]$1 - u2$1) +
            (vector :(real)list->real^2) [x; y]$2 *
            (vector :(real)list->real^2) [x; y]$2 =
            b pow 2 /\
            (vector :(real)list->real^2) [x'; y']$1 *
            (vector :(real)list->real^2) [x'; y']$1 +
            (vector :(real)list->real^2) [x'; y']$2 *
            (vector :(real)list->real^2) [x'; y']$2 =
            a pow 2 /\
            ((vector :(real)list->real^2) [x'; y']$1 - u2$1) *
            ((vector :(real)list->real^2) [x'; y']$1 - u2$1) +
            (vector :(real)list->real^2) [x'; y']$2 *
            (vector :(real)list->real^2) [x'; y']$2 =
            b pow 2 [sufficient16] by MATCH_MP_TAC
          (MESON []
             `(?x y:real. P x y x (--y)) ==> (?x y x' y'. P x y x' y')`), sufficient17;
      qed by REWRITE_TAC [EXISTS_VECTOR_2], sufficient16;
    end;
    ~(&0 = u2$1) /\
    plane {(z :real^3) | (z :real^3)$3 = &0} /\
    (&0 <= a + b /\ u2$1 * u2$1 <= (a + b) pow 2) /\
    (a - b) pow 2 < u2$1 * u2$1 /\
    &0 <= a /\
    &0 <= b
    ==> (exists (d1 :real^2) (d2 :real^2).
             (exists u v.
                  u + v = &1 /\
                  &1 / &2 * ((d1 :real^2)$1 + (d2 :real^2)$1) = v * u2$1 /\
                  &1 / &2 * ((d1 :real^2)$2 + (d2 :real^2)$2) = &0) /\
             (d1 :real^2)$1 * (d1 :real^2)$1 +
             (d1 :real^2)$2 * (d1 :real^2)$2 =
             a pow 2 /\
             ((d1 :real^2)$1 - u2$1) * ((d1 :real^2)$1 - u2$1) +
             (d1 :real^2)$2 * (d1 :real^2)$2 =
             b pow 2 /\
             (d2 :real^2)$1 * (d2 :real^2)$1 +
             (d2 :real^2)$2 * (d2 :real^2)$2 =
             a pow 2 /\
             ((d2 :real^2)$1 - u2$1) * ((d2 :real^2)$1 - u2$1) +
             (d2 :real^2)$2 * (d2 :real^2)$2 =
             b pow 2) [sufficient14] by DISCH_THEN (CONJUNCTS_THEN2 ((o) ASSUME_TAC GSYM) STRIP_ASSUME_TAC), hyp, sufficient15;
    ~(vec 0 = u2) /\
    plane {(z :real^3) | (z :real^3)$3 = &0} /\
    (&0 <= a + b /\ u2 dot u2 <= (a + b) pow 2) /\
    abs (a - b) pow 2 < u2 dot u2 /\
    &0 <= a /\
    &0 <= b
    ==> (exists d1 d2.
             &1 / &2 % (d1 + d2) IN affine hull {vec 0, u2} /\
             d1 dot d1 = a pow 2 /\
             (d1 - u2) dot (d1 - u2) = b pow 2 /\
             d2 dot d2 = a pow 2 /\
             (d2 - u2) dot (d2 - u2) = b pow 2) [sufficient13] by ASM_SIMP_TAC
      [DOT_2;
      REAL_MUL_RZERO;
      REAL_ADD_RID;
      CART_EQ;
      DIMINDEX_2;
      FORALL_2;
      AFFINE_HULL_2;
      CART_EQ;
      VECTOR_MUL_COMPONENT;
      VECTOR_SUB_COMPONENT;
      VEC_COMPONENT;
      ARITH;
      IN_ELIM_THM;
      VECTOR_ADD_COMPONENT;
      REAL_SUB_RZERO;
      REAL_ADD_LID;
      REAL_POW2_ABS], hyp, sufficient14;
    ~(vec 0 = u2) /\
    plane {(z :real^3) | (z :real^3)$3 = &0} /\
    (&0 <= a + b /\ u2 dot u2 <= (a + b) pow 2) /\
    (&0 > abs (a - b) \/ u2 dot u2 > abs (a - b) pow 2) /\
    &0 <= a /\
    &0 <= b
    ==> (exists d1 d2.
             &1 / &2 % (d1 + d2) IN affine hull {vec 0, u2} /\
             d1 dot d1 = a pow 2 /\
             (d1 - u2) dot (d1 - u2) = b pow 2 /\
             d2 dot d2 = a pow 2 /\
             (d2 - u2) dot (d2 - u2) = b pow 2) [sufficient12] by REWRITE_TAC [real_gt; REAL_ARITH `~(abs x < &0)`], sufficient13;
    ~(vec 0 = u2) /\
    plane {(z :real^3) | (z :real^3)$3 = &0} /\
    norm u2 <= a + b /\
    abs (a - b) < norm u2 /\
    &0 <= a /\
    &0 <= b
    ==> (exists d1 d2.
             &1 / &2 % (d1 + d2) IN affine hull {vec 0, u2} /\
             norm d1 = a /\
             norm (d1 - u2) = b /\
             norm d2 = a /\
             norm (d2 - u2) = b) [sufficient11] by SIMP_TAC [GSYM real_gt; NORM_GT_SQUARE; NORM_EQ_SQUARE; NORM_LE_SQUARE], hyp, sufficient12;
  qed by REWRITE_TAC [dist; VECTOR_SUB_RZERO; VECTOR_SUB_LZERO; NORM_NEG], sufficient11;
  forall u2 a b.
      ~(vec 0 = u2) /\
      plane {(z :real^3) | (z :real^3)$3 = &0} /\
      dist (vec 0,u2) <= a + b /\
      abs (a - b) < dist (vec 0,u2) /\
      &0 <= a /\
      &0 <= b
      ==> (exists (d1 :real^2) d2.
               &1 / &2 % ((d1 :real^2) + d2) IN affine hull {vec 0, u2} /\
               dist ((d1 :real^2),vec 0) = a /\
               dist ((d1 :real^2),u2) = b /\
               dist (d2,vec 0) = a /\
               dist (d2,u2) = b) [sufficient9] by GEOM_HORIZONTAL_LINE_TAC `u2:real^2`, sufficient10;
  forall u1 u2 a b.
      ~(u1 = u2) /\
      plane {(z :real^3) | (z :real^3)$3 = &0} /\
      dist (u1,u2) <= a + b /\
      abs (a - b) < dist (u1,u2) /\
      &0 <= a /\
      &0 <= b
      ==> (exists (d1 :real^2) d2.
               &1 / &2 % ((d1 :real^2) + d2) IN affine hull {u1, u2} /\
               dist ((d1 :real^2),u1) = a /\
               dist ((d1 :real^2),u2) = b /\
               dist (d2,u1) = a /\
               dist (d2,u2) = b) [sufficient8] by GEOM_ORIGIN_TAC `u1:real^2`, sufficient9;
  forall u1 u2.
      ~(u1 = u2)
      ==> plane {(z :real^3) | (z :real^3)$3 = &0}
      ==> (forall a b.
               dist (u1,u2) <= a + b
               ==> abs (a - b) < dist (u1,u2)
               ==> &0 <= a
               ==> &0 <= b
               ==> (exists (d1 :real^2) d2.
                        &1 / &2 % ((d1 :real^2) + d2) IN
                        affine hull {u1, u2} /\
                        dist ((d1 :real^2),u1) = a /\
                        dist ((d1 :real^2),u2) = b /\
                        dist (d2,u1) = a /\
                        dist (d2,u2) = b)) [sufficient7] by REWRITE_TAC [RIGHT_IMP_FORALL_THM; IMP_IMP; GSYM CONJ_ASSOC], sufficient8;
  forall u1.
      u1$3 = &0
      ==> (forall u2.
               u2$3 = &0
               ==> ~(u1 = u2)
               ==> plane {(z :real^3) | (z :real^3)$3 = &0}
               ==> (forall a b.
                        dist (u1,u2) <= a + b
                        ==> abs (a - b) < dist (u1,u2)
                        ==> &0 <= a
                        ==> &0 <= b
                        ==> (exists (d1 :real^3).
                                 (d1 :real^3)$3 = &0 /\
                                 (exists d2.
                                      d2$3 = &0 /\
                                      &1 / &2 % ((d1 :real^3) + d2) IN
                                      affine hull {u1, u2} /\
                                      dist ((d1 :real^3),u1) = a /\
                                      dist ((d1 :real^3),u2) = b /\
                                      dist (d2,u1) = a /\
                                      dist (d2,u2) = b)))) [sufficient6] by PAD2D3D_TAC, sufficient7;
  forall u1.
      u1 IN {(z :real^3) | (z :real^3)$3 = &0}
      ==> (forall u2.
               u2 IN {(z :real^3) | (z :real^3)$3 = &0}
               ==> ~(u1 = u2)
               ==> plane {(z :real^3) | (z :real^3)$3 = &0}
               ==> (forall a b.
                        dist (u1,u2) <= a + b
                        ==> abs (a - b) < dist (u1,u2)
                        ==> &0 <= a
                        ==> &0 <= b
                        ==> (exists d1.
                                 d1 IN {(z :real^3) | (z :real^3)$3 = &0} /\
                                 (exists d2.
                                      d2 IN
                                      {(z :real^3) | (z :real^3)$3 = &0} /\
                                      &1 / &2 % (d1 + d2) IN
                                      affine hull {u1, u2} /\
                                      dist (d1,u1) = a /\
                                      dist (d1,u2) = b /\
                                      dist (d2,u1) = a /\
                                      dist (d2,u2) = b)))) [sufficient5] by REWRITE_TAC [IN_ELIM_THM], sufficient6;
  forall u1.
      u1 IN {(z :real^3) | (z :real^3)$3 = &0}
      ==> (forall u2.
               u2 IN {(z :real^3) | (z :real^3)$3 = &0}
               ==> ~(u1 = u2)
               ==> plane {(z :real^3) | (z :real^3)$3 = &0}
               ==> (forall a b.
                        dist (u1,u2) <= a + b
                        ==> abs (a - b) < dist (u1,u2)
                        ==> &0 <= a
                        ==> &0 <= b
                        ==> (exists d1 d2.
                                 (d1 IN
                                  {(z :real^3) | (z :real^3)$3 = &0} /\
                                  d2 IN
                                  {(z :real^3) | (z :real^3)$3 = &0}) /\
                                 &1 / &2 % (d1 + d2) IN
                                 affine hull {u1, u2} /\
                                 dist (d1,u1) = a /\
                                 dist (d1,u2) = b /\
                                 dist (d2,u1) = a /\
                                 dist (d2,u2) = b))) [sufficient4] by REWRITE_TAC [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM], sufficient5;
  forall u1 u2 a b.
      (u1 IN {(z :real^3) | (z :real^3)$3 = &0} /\
       u2 IN {(z :real^3) | (z :real^3)$3 = &0}) /\
      ~(u1 = u2) /\
      plane {(z :real^3) | (z :real^3)$3 = &0} /\
      dist (u1,u2) <= a + b /\
      abs (a - b) < dist (u1,u2) /\
      &0 <= a /\
      &0 <= b
      ==> (exists d1 d2.
               (d1 IN {(z :real^3) | (z :real^3)$3 = &0} /\
                d2 IN {(z :real^3) | (z :real^3)$3 = &0}) /\
               &1 / &2 % (d1 + d2) IN affine hull {u1, u2} /\
               dist (d1,u1) = a /\
               dist (d1,u2) = b /\
               dist (d2,u1) = a /\
               dist (d2,u2) = b) [sufficient3] by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient4;
  forall u1 u2 a b.
      {u1, u2} SUBSET {(z :real^3) | (z :real^3)$3 = &0} /\
      ~(u1 = u2) /\
      plane {(z :real^3) | (z :real^3)$3 = &0} /\
      dist (u1,u2) <= a + b /\
      abs (a - b) < dist (u1,u2) /\
      &0 <= a /\
      &0 <= b
      ==> (exists d1 d2.
               {d1, d2} SUBSET {(z :real^3) | (z :real^3)$3 = &0} /\
               &1 / &2 % (d1 + d2) IN affine hull {u1, u2} /\
               dist (d1,u1) = a /\
               dist (d1,u2) = b /\
               dist (d2,u1) = a /\
               dist (d2,u2) = b) [sufficient2] by REWRITE_TAC [INSERT_SUBSET; EMPTY_SUBSET], sufficient3;
  forall u1 u2 a b.
      ~(u1 = u2) /\
      plane {(z :real^3) | (z :real^3)$3 = &0} /\
      {u1, u2} SUBSET {(z :real^3) | (z :real^3)$3 = &0} /\
      dist (u1,u2) <= a + b /\
      abs (a - b) < dist (u1,u2) /\
      &0 <= a /\
      &0 <= b
      ==> (exists d1 d2.
               {d1, d2} SUBSET {(z :real^3) | (z :real^3)$3 = &0} /\
               &1 / &2 % (d1 + d2) IN affine hull {u1, u2} /\
               dist (d1,u1) = a /\
               dist (d1,u2) = b /\
               dist (d2,u1) = a /\
               dist (d2,u2) = b) [sufficient] by ONCE_REWRITE_TAC
    [TAUT
       `a /\ b /\ c /\ d ==> e <=> c /\ a /\ b /\ d ==> e`], sufficient2;
qed by GEOM_HORIZONTAL_PLANE_TAC `p:real^3->bool`, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of "opposite" for example 2, and its invariance theorems.      *)
(* ------------------------------------------------------------------------- *)

let opposite = new_definition
  `opposite a b p <=>
        (&1 / &2 % (a + b)) IN p /\
        (!x y:real^N. {x,y} SUBSET p ==> (x - y) dot (a - b) = &0)`;;

let OPPOSITE_TRANSLATION_EQ = Miz3_inline.prove
 (`!c a b p. opposite (c + a) (c + b) (IMAGE (\x. c + x) p) <=>
             opposite a b p`,
  ("@binding:Multivariate/wlog_examples.ml:120:4:OPPOSITE_TRANSLATION_EQ:0", {miz|!(c:real^?906024) a b p. (opposite (c + a) (c + b) (IMAGE (\x. c + x) p) <=> opposite a b p) by (REWRITE_TAC [opposite] THEN GEOM_TRANSLATE_TAC []);
|miz}));;

add_translation_invariants [OPPOSITE_TRANSLATION_EQ];;

let OPPOSITE_LINEAR_IMAGE_EQ = Miz3_inline.prove
 (`!f a b p. linear f /\ (!x. norm(f x) = norm x)
             ==> (opposite (f a) (f b) (IMAGE f p) <=> opposite a b p)`,
  ("@binding:Multivariate/wlog_examples.ml:127:4:OPPOSITE_LINEAR_IMAGE_EQ:0", {miz|!(f:real^?906056->real^?906057) a b p. (linear f /\ (forall x. norm (f x) = norm x)
==> (opposite (f a) (f b) (IMAGE f p) <=> opposite a b p))
proof
  forall (f :real^?906056->real^?906057).
      linear (f :real^?906056->real^?906057)
      ==> (forall x. norm ((f :real^?906056->real^?906057) x) = norm x)
      ==> (forall a b p.
               &1 / &2 % (f :real^?906056->real^?906057) (a + b) IN
               IMAGE (f :real^?906056->real^?906057) p /\
               (forall x.
                    x IN p
                    ==> (forall x'.
                             x' IN p ==> orthogonal (x - x') (a - b))) <=>
               &1 / &2 % (a + b) IN p /\
               (forall x.
                    x IN p
                    ==> (forall y. y IN p ==> orthogonal (x - y) (a - b)))) [sufficient3] by (SIMP_TAC [GSYM LINEAR_CMUL; IN_IMAGE] THEN MESON_TAC [PRESERVES_NORM_INJECTIVE]);
  forall (f :real^?906056->real^?906057).
      linear (f :real^?906056->real^?906057)
      ==> (forall x. norm ((f :real^?906056->real^?906057) x) = norm x)
      ==> (forall a b p.
               &1 / &2 %
               ((f :real^?906056->real^?906057) a +
                (f :real^?906056->real^?906057) b) IN
               IMAGE (f :real^?906056->real^?906057) p /\
               (forall x.
                    x IN p
                    ==> (forall x'.
                             x' IN p
                             ==> orthogonal
                                 ((f :real^?906056->real^?906057) x -
                                  (f :real^?906056->real^?906057) x')
                                 ((f :real^?906056->real^?906057) a -
                                  (f :real^?906056->real^?906057) b))) <=>
               &1 / &2 % (a + b) IN p /\
               (forall x.
                    x IN p
                    ==> (forall y. y IN p ==> orthogonal (x - y) (a - b)))) [sufficient2] by SIMP_TAC [GSYM LINEAR_ADD; GSYM LINEAR_SUB; ORTHOGONAL_LINEAR_IMAGE_EQ], sufficient3;
  forall (f :real^?906056->real^?906057) a b p.
      linear (f :real^?906056->real^?906057) /\
      (forall x. norm ((f :real^?906056->real^?906057) x) = norm x)
      ==> (&1 / &2 %
           ((f :real^?906056->real^?906057) a +
            (f :real^?906056->real^?906057) b) IN
           IMAGE (f :real^?906056->real^?906057) p /\
           (forall x y.
                x IN IMAGE (f :real^?906056->real^?906057) p /\
                y IN IMAGE (f :real^?906056->real^?906057) p
                ==> orthogonal (x - y)
                    ((f :real^?906056->real^?906057) a -
                     (f :real^?906056->real^?906057) b)) <=>
           &1 / &2 % (a + b) IN p /\
           (forall x y. x IN p /\ y IN p ==> orthogonal (x - y) (a - b))) [sufficient] by REWRITE_TAC [IMP_CONJ; FORALL_IN_IMAGE; RIGHT_FORALL_IMP_THM], sufficient2;
qed by SIMP_TAC [opposite; INSERT_SUBSET; EMPTY_SUBSET; GSYM orthogonal], sufficient;
|miz}));;

add_linear_invariants [OPPOSITE_LINEAR_IMAGE_EQ];;

(* ------------------------------------------------------------------------- *)
(* Example 2.                                                                *)
(* ------------------------------------------------------------------------- *)

let AFFINE_PLANE = Miz3_inline.prove
 (`!p. plane p ==> affine p`,
  ("@binding:Multivariate/wlog_examples.ml:142:4:AFFINE_PLANE:0", {miz|!(p:real^?906098->bool). (plane p ==> affine p) by SIMP_TAC [plane; LEFT_IMP_EXISTS_THM; AFFINE_AFFINE_HULL];
|miz}));;

let lemma = Miz3_inline.prove
 (`!a b:real^2.
        a$2 <= &0 /\ &0 <= b$2 ==> ?x. x IN convex hull {a,b} /\ x$2 = &0`,
  ("@binding:Multivariate/wlog_examples.ml:146:4:lemma:0", {miz|!(a:real^2) b. (a$2 <= &0 /\ &0 <= b$2
==> (exists x. x IN convex hull {a, b} /\ x$2 = &0))
proof
  let a b be real^2;
  assume a$2 <= &0 /\ &0 <= b$2 [hyp];
  now [first]
    assume a$2 = &0 /\ b$2 = &0 [hyp2];
    thus exists x. x IN convex hull {a, b} /\ x$2 = &0
    proof
      take a;
    qed by ASM_SIMP_TAC [HULL_INC; IN_INSERT], hyp2;
  end;
  now [second]
    assume &0 < b$2 - a$2 [hyp3];
    thus exists x. x IN convex hull {a, b} /\ x$2 = &0
    proof
      exists u. (&0 <= u /\ u <= &1) /\ a$2 + u * (b$2 - a$2) = &0 [sufficient2]
      proof
        take --(a$2) / (b$2 - a$2);
      qed by (ASM_SIMP_TAC
        [REAL_LT_IMP_NZ; REAL_DIV_RMUL; REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC), hyp, hyp3;
      exists u. (&0 <= u /\ u <= &1) /\ (a + u % (b - a))$2 = &0 [sufficient] by SIMP_TAC
        [VECTOR_ADD_COMPONENT;
        VECTOR_MUL_COMPONENT;
        VECTOR_SUB_COMPONENT;
        DIMINDEX_2;
        ARITH], hyp, hyp3, sufficient2;
    qed by REWRITE_TAC [CONVEX_HULL_2_ALT; EXISTS_IN_GSPEC], sufficient;
  end;
qed by FIRST_ASSUM
  ((o) DISJ_CASES_TAC
     (MATCH_MP
        (REAL_ARITH
           `a <= &0 /\ &0 <= b ==> a = &0 /\ b = &0 \/ &0 < b - a`))), hyp, first, second;
|miz}));;

let TRUONG_OPPOSITE_LEMMA = Miz3_inline.prove
 (`!p a b bb m x y:real^3.
     plane p /\
     {a, b, bb, m, x, y} SUBSET p /\
     ~(x = y) /\ m IN affine hull {x,y} /\ midpoint(b,bb) = m
     ==> ~(convex hull {a, b} INTER affine hull {x, y} = {}) \/
         ~(convex hull {a, bb} INTER affine hull {x, y} = {})`,

  (*** Make the plane p the xy-plane ***)

  ("@binding:Multivariate/wlog_examples.ml:162:4:TRUONG_OPPOSITE_LEMMA:0", {miz|!(p:real^3->bool) a b bb m x y. (plane p /\
{a, b, bb, m, x, y} SUBSET p /\
~(x = y) /\
m IN affine hull {x, y} /\
midpoint (b,bb) = m
==> ~(convex hull {a, b} INTER affine hull {x, y} = {}) \/
    ~(convex hull {a, bb} INTER affine hull {x, y} = {}))
proof
  forall y.
      y$2 = &0
      ==> (forall (a :real^2) b bb m.
               ~(vec 0 = y)
               ==> m IN affine hull {vec 0, y}
               ==> midpoint (b,bb) = m
               ==> ~(convex hull {(a :real^2), b} INTER
                     affine hull {vec 0, y} =
                     {}) \/
                   ~(convex hull {(a :real^2), bb} INTER
                     affine hull {vec 0, y} =
                     {})) [sufficient7]
  proof
    let y be real^2;
    assume y$2 = &0 [hyp];
    let a b bb m be real^2;
    now [sufficient9]
      assume ~(y$1 = &0) [hyp2];
      thus m IN affine hull {vec 0, y}
      ==> midpoint (b,bb)$1 = m$1 /\ midpoint (b,bb)$2 = m$2
      ==> ~(convex hull {a, b} INTER affine hull {vec 0, y} = {}) \/
          ~(convex hull {a, bb} INTER affine hull {vec 0, y} = {})
      proof
        affine hull {vec 0, y} = {u | u$2 = &0} [first]
        proof
          now [sufficient14]
            let s be real^2->bool;
            thus (vec 0 IN s /\ y IN s) /\
            (forall x y u v. x IN s /\ y IN s /\ u + v = &1 ==> u % x + v % y IN s)
            ==> {u | u$2 = &0} SUBSET s
            proof
              assume (vec 0 IN s /\ y IN s) /\
              (forall x y u v. x IN s /\ y IN s /\ u + v = &1 ==> u % x + v % y IN s) [hyp3];
              vec 0 IN s [part] by MESON_TAC, hyp3;
              y IN s [part2] by MESON_TAC, hyp3;
              forall x y u v. x IN s /\ y IN s /\ u + v = &1 ==> u % x + v % y IN s [part3] by MESON_TAC, hyp3;
              forall u. u$2 = &0 ==> u IN s [sufficient15]
              proof
                let u be real^2;
                assume u$2 = &0 [hyp4];
                u = (&1 - u$1 / y$1) % vec 0 + u$1 / y$1 % y [first2]
                proof
                  u = u$1 / y$1 % y [sufficient16] by ASM_SIMP_TAC
                    [CART_EQ;
                    VECTOR_MUL_COMPONENT;
                    DIMINDEX_2;
                    ARITH;
                    FORALL_2;
                    REAL_MUL_RZERO;
                    REAL_DIV_RMUL], hyp, hyp2, part, part2, part3, hyp4;
                qed by REWRITE_TAC [VECTOR_MUL_RZERO; VECTOR_ADD_LID], sufficient16;
                (&1 - u$1 / y$1) % vec 0 + u$1 / y$1 % y IN s [second]
                proof
                  vec 0 IN s /\ y IN s /\ &1 - u$1 / y$1 + u$1 / y$1 = &1 [sufficient17] by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), hyp, hyp2, part, part2, hyp4;
                qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, hyp2, part, part2, part3, hyp4, sufficient17;
              qed by SUBGOAL_THEN
                (parse_term
                   "u = (&1 - u$1 / (y:real^2)$1) % vec 0 +\n                  (u$1 / (y:real^2)$1) % y")
                SUBST1_TAC, hyp, hyp2, part, part2, part3, hyp4, first2, second;
            qed by REWRITE_TAC [SUBSET; FORALL_IN_GSPEC], sufficient15;
          end;
          forall t'.
              (vec 0 IN t' /\ y IN t') /\
              (forall x y u v.
                   x IN t' /\ y IN t' /\ u + v = &1 ==> u % x + v % y IN t')
              ==> {u | u$2 = &0} SUBSET t' [sufficient13] by X_GEN_TAC (parse_term "s:real^2->bool"), hyp, hyp2, sufficient14;
          ((vec 0 :real^2)$2 = &0 /\ y$2 = &0) /\
          (forall (x :real^2) y u v.
               (x :real^2)$2 = &0 /\ y$2 = &0 /\ u + v = &1
               ==> (u % (x :real^2) + v % y)$2 = &0) /\
          (forall t'.
               ((vec 0 :real^2) IN t' /\ y IN t') /\
               (forall (x :real^2) y u v.
                    (x :real^2) IN t' /\ y IN t' /\ u + v = &1
                    ==> u % (x :real^2) + v % y IN t')
               ==> {u | u$2 = &0} SUBSET t') [sufficient12] by ASM_SIMP_TAC
            [VEC_COMPONENT;
            DIMINDEX_2;
            ARITH;
            VECTOR_ADD_COMPONENT;
            VECTOR_MUL_COMPONENT;
            REAL_MUL_RZERO;
            REAL_ADD_RID], hyp, hyp2, sufficient13;
          {vec 0, y} SUBSET {u | u$2 = &0} /\
          (affine :(real^2->bool)->bool) {u | u$2 = &0} /\
          (forall t'.
               {vec 0, y} SUBSET t' /\ (affine :(real^2->bool)->bool) t'
               ==> {u | u$2 = &0} SUBSET t') [sufficient11] by REWRITE_TAC [affine; INSERT_SUBSET; EMPTY_SUBSET; IN_ELIM_THM], sufficient12;
        qed by MATCH_MP_TAC HULL_UNIQUE, sufficient11;
        m IN {u | u$2 = &0}
        ==> inv (&2) * (b$1 + bb$1) = m$1 /\ inv (&2) * (b$2 + bb$2) = m$2
        ==> ~(convex hull {a, b} INTER {u | u$2 = &0} = {}) \/
            ~(convex hull {a, bb} INTER {u | u$2 = &0} = {}) [second2]
        proof
          m$2 = &0
          ==> inv (&2) * (b$1 + bb$1) = m$1 /\ bb$2 = --(b$2)
          ==> ~(convex hull {a, b} INTER {u | u$2 = &0} = {}) \/
              ~(convex hull {a, bb} INTER {u | u$2 = &0} = {}) [sufficient18]
          proof
            assume m$2 = &0 [hyp5];
            assume inv (&2) * (b$1 + bb$1) = m$1 /\ bb$2 = --(b$2) [hyp6];
            inv (&2) * (b$1 + bb$1) = m$1 [part4] by MESON_TAC, hyp6;
            bb$2 = --(b$2) [part5] by MESON_TAC, hyp6;
            a$2 <= &0 /\ &0 <= b$2 \/
            a$2 <= &0 /\ &0 <= bb$2 \/
            b$2 <= &0 /\ &0 <= a$2 \/
            bb$2 <= &0 /\ &0 <= a$2
            ==> (exists x. x IN convex hull {a, b} /\ x$2 = &0) \/
                (exists x. x IN convex hull {a, bb} /\ x$2 = &0) [sufficient21] by MESON_TAC [lemma; SET_RULE (parse_term "{a,b} = {b,a}")], hyp, hyp2, hyp5, part4, part5;
            (exists x. x IN convex hull {a, b} /\ x$2 = &0) \/
            (exists x. x IN convex hull {a, bb} /\ x$2 = &0) [sufficient20] by FIRST_ASSUM
              ((o) ((o) MP_TAC (SPEC (parse_term "(a:real^2)$2")))
                 (MATCH_MP
                    (REAL_ARITH
                       (parse_term
                          "b' = --b ==> !a. a <= &0 /\\ &0 <= b \\/ a <= &0 /\\ &0 <= b' \\/\n                     b <= &0 /\\ &0 <= a \\/ b' <= &0 /\\ &0 <= a")))), hyp, hyp2, hyp5, part4, part5, sufficient21;
            (exists x. x IN convex hull {a, b} /\ x IN {u | u$2 = &0}) \/
            (exists x. x IN convex hull {a, bb} /\ x IN {u | u$2 = &0}) [sufficient19] by REWRITE_TAC [IN_ELIM_THM], sufficient20;
          qed by REWRITE_TAC
            [SET_RULE (parse_term "~(s INTER t = {}) <=> ?x. x IN s /\\ x IN t")], sufficient19;
        qed by SIMP_TAC
          [IN_ELIM_THM; REAL_ARITH (parse_term "inv(&2) * (x + y) = &0 <=> y = --x")], hyp, hyp2, sufficient18;
        m IN affine hull {vec 0, y}
        ==> inv (&2) * (b$1 + bb$1) = m$1 /\ inv (&2) * (b$2 + bb$2) = m$2
        ==> ~(convex hull {a, b} INTER affine hull {vec 0, y} = {}) \/
            ~(convex hull {a, bb} INTER affine hull {vec 0, y} = {}) [sufficient10] by SUBGOAL_THEN (parse_term "affine hull {vec 0,y} = {u:real^2 | u$2 = &0}")
          SUBST1_TAC, hyp, hyp2, first, second2;
      qed by SIMP_TAC
        [midpoint; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH], hyp, hyp2, sufficient10;
    end;
    ~(&0 = y$1)
    ==> m IN affine hull {vec 0, y}
    ==> midpoint (b,bb)$1 = m$1 /\ midpoint (b,bb)$2 = m$2
    ==> ~(convex hull {a, b} INTER affine hull {vec 0, y} = {}) \/
        ~(convex hull {a, bb} INTER affine hull {vec 0, y} = {}) [sufficient8] by DISCH_THEN ((o) ASSUME_TAC GSYM), hyp, sufficient9;
  qed by ASM_SIMP_TAC [CART_EQ; DIMINDEX_2; FORALL_2; VEC_COMPONENT], hyp, sufficient8;
  forall (a :real^2) b bb m y.
      ~(vec 0 = y)
      ==> m IN affine hull {vec 0, y}
      ==> midpoint (b,bb) = m
      ==> ~(convex hull {(a :real^2), b} INTER affine hull {vec 0, y} =
            {}) \/
          ~(convex hull {(a :real^2), bb} INTER affine hull {vec 0, y} =
            {}) [sufficient6] by GEOM_HORIZONTAL_LINE_TAC (parse_term "y:real^2"), sufficient7;
  forall a b bb m x y.
      ~(x = y)
      ==> m IN (affine :(real^2->bool)->bool) hull {x, y}
      ==> midpoint (b,bb) = m
      ==> ~(convex hull {a, b} INTER
            (affine :(real^2->bool)->bool) hull {x, y} =
            {}) \/
          ~(convex hull {a, bb} INTER
            (affine :(real^2->bool)->bool) hull {x, y} =
            {}) [sufficient5] by GEOM_ORIGIN_TAC (parse_term "x:real^2"), sufficient6;
  forall (a :real^3).
      (a :real^3)$3 = &0
      ==> (forall b.
               b$3 = &0
               ==> (forall bb.
                        bb$3 = &0
                        ==> (forall m.
                                 m$3 = &0
                                 ==> (forall x.
                                          x$3 = &0
                                          ==> (forall y.
                                                   y$3 = &0
                                                   ==> ~(x = y)
                                                   ==> m IN
                                                       affine hull {x, y}
                                                   ==> midpoint (b,bb) =
                                                       m
                                                   ==> ~(convex hull
                                                         {(a :real^3), b} INTER
                                                         affine hull
                                                         {x, y} =
                                                         {}) \/
                                                       ~(convex hull
                                                         {(a :real^3), bb} INTER
                                                         affine hull
                                                         {x, y} =
                                                         {})))))) [sufficient4] by PAD2D3D_TAC, sufficient5;
  plane {(z :real^3) | (z :real^3)$3 = &0}
  ==> (forall (a :real^3).
           (a :real^3)$3 = &0
           ==> (forall b.
                    b$3 = &0
                    ==> (forall bb.
                             bb$3 = &0
                             ==> (forall m.
                                      m$3 = &0
                                      ==> (forall x.
                                               x$3 = &0
                                               ==> (forall y.
                                                        y$3 = &0
                                                        ==> ~(x = y)
                                                        ==> m IN
                                                            affine hull
                                                            {x, y}
                                                        ==> midpoint
                                                            (b,bb) =
                                                            m
                                                        ==> ~(convex hull
                                                              {(a :real^3),
                                                               b} INTER
                                                              affine hull
                                                              {x, y} =
                                                              {}) \/
                                                            ~(convex hull
                                                              {(a :real^3),
                                                               bb} INTER
                                                              affine hull
                                                              {x, y} =
                                                              {}))))))) [sufficient3] by DISCH_THEN (K ALL_TAC), sufficient4;
  plane {(z :real^3) | (z :real^3)$3 = &0}
  ==> (forall a.
           a IN {(z :real^3) | (z :real^3)$3 = &0}
           ==> (forall b.
                    b IN {(z :real^3) | (z :real^3)$3 = &0}
                    ==> (forall bb.
                             bb IN {(z :real^3) | (z :real^3)$3 = &0}
                             ==> (forall m.
                                      m IN
                                      {(z :real^3) | (z :real^3)$3 = &0}
                                      ==> (forall x.
                                               x IN
                                               {(z :real^3) | (z :real^3)$
                                                              3 =
                                                              &0}
                                               ==> (forall y.
                                                        y IN
                                                        {(z :real^3) | 
                                                        (z :real^3)$3 =
                                                        &0}
                                                        ==> ~(x = y)
                                                        ==> m IN
                                                            affine hull
                                                            {x, y}
                                                        ==> midpoint
                                                            (b,bb) =
                                                            m
                                                        ==> ~(convex hull
                                                              {a, b} INTER
                                                              affine hull
                                                              {x, y} =
                                                              {}) \/
                                                            ~(convex hull
                                                              {a, bb} INTER
                                                              affine hull
                                                              {x, y} =
                                                              {}))))))) [sufficient2] by REWRITE_TAC [IN_ELIM_THM], sufficient3;
  forall a b bb m x y.
      plane {(z :real^3) | (z :real^3)$3 = &0} /\
      {a, b, bb, m, x, y} SUBSET {(z :real^3) | (z :real^3)$3 = &0} /\
      ~(x = y) /\
      m IN affine hull {x, y} /\
      midpoint (b,bb) = m
      ==> ~(convex hull {a, b} INTER affine hull {x, y} = {}) \/
          ~(convex hull {a, bb} INTER affine hull {x, y} = {}) [sufficient] by REWRITE_TAC [INSERT_SUBSET; EMPTY_SUBSET; IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient2;
qed by GEOM_HORIZONTAL_PLANE_TAC (parse_term "p:real^3->bool"), sufficient;
|miz}));;

let TRUONG_OPPOSITE_THM = Miz3_inline.prove
 (`!a b bb x y:real^3 p.
     ~(x = y) /\
     plane p /\
     {a, b, x, y} SUBSET p /\
     opposite b bb (affine hull {x, y})
     ==> ~(convex hull {a, b} INTER affine hull {x, y} = {}) \/
         ~(convex hull {a, bb} INTER affine hull {x, y} = {})`,
  ("@binding:Multivariate/wlog_examples.ml:230:4:TRUONG_OPPOSITE_THM:0", {miz|!(a:real^3) b bb x y p. (~(x = y) /\
plane p /\
{a, b, x, y} SUBSET p /\
opposite b bb (affine hull {x, y})
==> ~(convex hull {a, b} INTER affine hull {x, y} = {}) \/
    ~(convex hull {a, bb} INTER affine hull {x, y} = {}))
proof
  forall (a :real^3) b bb x y p.
      ~(x = y) /\
      plane p /\
      ((a :real^3) IN p /\ b IN p /\ x IN p /\ y IN p) /\
      &1 / &2 % (b + bb) IN affine hull {x, y} /\
      (forall x' y'.
           x' IN affine hull {x, y} /\ y' IN affine hull {x, y}
           ==> (x' - y') dot (b - bb) = &0)
      ==> ~(convex hull {(a :real^3), b} INTER affine hull {x, y} = {}) \/
          ~(convex hull {(a :real^3), bb} INTER affine hull {x, y} = {}) [sufficient]
  proof
    let a b bb x y be real^3;
    let p be real^3->bool;
    assume ~(x = y) /\
    plane p /\
    (a IN p /\ b IN p /\ x IN p /\ y IN p) /\
    &1 / &2 % (b + bb) IN affine hull {x, y} /\
    (forall x' y'.
         x' IN affine hull {x, y} /\ y' IN affine hull {x, y}
         ==> (x' - y') dot (b - bb) = &0) [hyp];
    ~(x = y) [part] by MESON_TAC, hyp;
    plane p [part2] by MESON_TAC, hyp;
    a IN p [part3] by MESON_TAC, hyp;
    b IN p [part4] by MESON_TAC, hyp;
    x IN p [part5] by MESON_TAC, hyp;
    y IN p [part6] by MESON_TAC, hyp;
    &1 / &2 % (b + bb) IN affine hull {x, y} [part7] by MESON_TAC, hyp;
    forall x' y'.
        x' IN affine hull {x, y} /\ y' IN affine hull {x, y}
        ==> (x' - y') dot (b - bb) = &0 [part8] by MESON_TAC, hyp;
    (bb IN p /\ &1 / &2 % (b + bb) IN p) /\
    inv (&2) % (b + bb) = &1 / &2 % (b + bb) [sufficient4]
    proof
      thus bb IN p /\ &1 / &2 % (b + bb) IN p
      proof
        affine p [fact] by (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP AFFINE_PLANE)) THEN FIRST_ASSUM ACCEPT_TAC), part, part2, part3, part4, part5, part6, part7, part8;
        &1 / &2 % (b + bb) IN p /\ (&1 / &2 % (b + bb) IN p ==> bb IN p) [sufficient5]
        proof
          thus &1 / &2 % (b + bb) IN p
          proof
            exists t. &1 / &2 % (b + bb) IN t /\ t SUBSET p [sufficient8]
            proof
              take affine hull {x, y};
              {x, y} SUBSET p /\ affine p [sufficient10] by ASM_SIMP_TAC [INSERT_SUBSET; EMPTY_SUBSET], part, part2, part3, part4, part5, part6, part7, part8, fact;
              affine hull {x, y} SUBSET p [sufficient9] by MATCH_MP_TAC HULL_MINIMAL, sufficient10;
            qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, fact, sufficient9;
          qed by MATCH_MP_TAC (SET_RULE `!t. x IN t /\ t SUBSET s ==> x IN s`), sufficient8;
          thus &1 / &2 % (b + bb) IN p ==> bb IN p
          proof
            assume &1 / &2 % (b + bb) IN p [hyp2];
            b IN p /\ &1 / &2 % (b + bb) IN p /\ -- &1 + &2 = &1 [sufficient7] by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), part, part2, part3, part4, part5, part6, part7, part8, hyp2;
            -- &1 % b + &2 % &1 / &2 % (b + bb) IN p [sufficient6] by FIRST_X_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [affine])), part, part2, part3, part4, part5, part6, part7, part8, fact, hyp2, sufficient7;
          qed by SUBST1_TAC
            (VECTOR_ARITH
               `bb:real^3 = -- &1 % b + &2 % &1 / &2 % (b + bb)`), part, part2, part3, part4, part5, part6, part7, part8, fact, hyp2, sufficient6;
        end;
      qed by MATCH_MP_TAC (TAUT `b /\ (b ==> a) ==> a /\ b`), sufficient5;
      thus inv (&2) % (b + bb) = &1 / &2 % (b + bb) by VECTOR_ARITH_TAC, part, part2, part3, part4, part5, part6, part7, part8;
    end;
    plane p /\
    {a, b, bb, &1 / &2 % (b + bb), x, y} SUBSET p /\
    ~(x = y) /\
    &1 / &2 % (b + bb) IN affine hull {x, y} /\
    midpoint (b,bb) = &1 / &2 % (b + bb) [sufficient3] by ASM_REWRITE_TAC [INSERT_SUBSET; EMPTY_SUBSET; midpoint], part, part2, part3, part4, part5, part6, part7, part8, sufficient4;
    exists p m.
        plane p /\
        {a, b, bb, m, x, y} SUBSET p /\
        ~(x = y) /\
        m IN affine hull {x, y} /\
        midpoint (b,bb) = m [sufficient2] by MAP_EVERY EXISTS_TAC
      [`p:real^3->bool`; `&1 / &2 % (b + bb):real^3`], part, part2, part3, part4, part5, part6, part7, part8, sufficient3;
  qed by MATCH_MP_TAC TRUONG_OPPOSITE_LEMMA, sufficient2;
qed by REWRITE_TAC [opposite; INSERT_SUBSET; EMPTY_SUBSET], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Affsign variants for example 3, and invariance theorems.                  *)
(* ------------------------------------------------------------------------- *)

let lin_combo = new_definition
  `lin_combo V f = vsum V (\v. f v % (v:real^N))`;;

let affsign = new_definition
  `affsign sgn s t (v:real^A) <=>
     (?f. (v = lin_combo (s UNION t) f) /\
          (!w. t w ==> sgn (f w)) /\
          (sum (s UNION t) f = &1))`;;

let sgn_gt = new_definition `sgn_gt = (\t. (&0 < t))`;;
let sgn_ge = new_definition `sgn_ge = (\t. (&0 <= t))`;;
let sgn_lt = new_definition `sgn_lt = (\t. (t < &0))`;;
let sgn_le = new_definition `sgn_le = (\t. (t <= &0))`;;

let aff_gt_def = new_definition `aff_gt = affsign sgn_gt`;;
let aff_ge_def = new_definition `aff_ge = affsign sgn_ge`;;
let aff_lt_def = new_definition `aff_lt = affsign sgn_lt`;;
let aff_le_def = new_definition `aff_le = affsign sgn_le`;;

let AFFSIGN = Miz3_inline.prove
 (`affsign sgn s t =
        {y | ?f. y = vsum (s UNION t) (\v. f v % v) /\
                (!w. w IN t ==> sgn(f w)) /\
                sum (s UNION t) f = &1}`,
  ("@binding:Multivariate/wlog_examples.ml:276:4:AFFSIGN:0", {miz|parameter sgn be real->bool;
parameter s t be real^?906963->bool;
affsign sgn s t =
{y | exists f.
         y = vsum (s UNION t) (\v. f v % v) /\
         (forall w. w IN t ==> sgn (f w)) /\
         sum (s UNION t) f = &1} by REWRITE_TAC [FUN_EQ_THM; affsign; lin_combo; IN_ELIM_THM; IN];
|miz}));;

let AFFSIGN_ALT = Miz3_inline.prove
 (`affsign sgn s t =
        {y | ?f. (!w. w IN (s UNION t) ==> w IN t ==> sgn(f w)) /\
                 sum (s UNION t) f = &1 /\
                 vsum (s UNION t) (\v. f v % v) = y}`,
  ("@binding:Multivariate/wlog_examples.ml:284:4:AFFSIGN_ALT:0", {miz|parameter sgn be real->bool;
parameter s t be real^?907052->bool;
affsign sgn s t =
{y | exists f.
         (forall w. w IN s UNION t ==> w IN t ==> sgn (f w)) /\
         sum (s UNION t) f = &1 /\
         vsum (s UNION t) (\v. f v % v) = y}
proof
  forall x.
      (exists f.
           x = vsum (s UNION t) (\v. f v % v) /\
           (forall w. w IN t ==> sgn (f w)) /\
           sum (s UNION t) f = &1) <=>
      (exists f.
           (forall w. w IN t ==> sgn (f w)) /\
           sum (s UNION t) f = &1 /\
           vsum (s UNION t) (\v. f v % v) = x) [sufficient2] by MESON_TAC [];
  affsign sgn s t =
  {y | exists f.
           (forall w. w IN t ==> sgn (f w)) /\
           sum (s UNION t) f = &1 /\
           vsum (s UNION t) (\v. f v % v) = y} [sufficient] by REWRITE_TAC
    [Miz3_import_facts.get
       "@binding:Multivariate/wlog_examples.ml:276:4:AFFSIGN:0";
    EXTENSION;
    IN_ELIM_THM], sufficient2;
qed by REWRITE_TAC
  [SET_RULE
     `(w IN (s UNION t) ==> w IN t ==> P w) <=>
                        (w IN t ==> P w)`], sufficient;
|miz}));;

let IN_AFFSIGN = Miz3_inline.prove
 (`y IN affsign sgn s t <=>
        ?u. (!x. x IN t ==> sgn(u x)) /\
            sum (s UNION t) u = &1 /\
            vsum (s UNION t) (\x. u(x) % x) = y`,
  ("@binding:Multivariate/wlog_examples.ml:293:4:IN_AFFSIGN:0", {miz|parameter sgn be real->bool;
parameter s t be real^?907128->bool;
parameter y be real^?907128;
y IN affsign sgn s t <=>
(exists u.
     (forall x. x IN t ==> sgn (u x)) /\
     sum (s UNION t) u = &1 /\
     vsum (s UNION t) (\x. u x % x) = y) by (REWRITE_TAC
  [Miz3_import_facts.get
     "@binding:Multivariate/wlog_examples.ml:276:4:AFFSIGN:0";
  IN_ELIM_THM] THEN SET_TAC []);
|miz}));;

let AFFSIGN_INJECTIVE_LINEAR_IMAGE = Miz3_inline.prove
 (`!f:real^M->real^N sgn s t v.
        linear f /\ (!x y. f x = f y ==> x = y)
        ==> (affsign sgn (IMAGE f s) (IMAGE f t) =
             IMAGE f (affsign sgn s t))`,
  ("@binding:Multivariate/wlog_examples.ml:300:4:AFFSIGN_INJECTIVE_LINEAR_IMAGE:0", {miz|!(f:real^M->real^N) sgn s t (v:?907501). (linear f /\ (forall x y. f x = f y ==> x = y)
==> affsign sgn (IMAGE f s) (IMAGE f t) = IMAGE f (affsign sgn s t))
proof
  let f be real^M->real^N;
  let sgn be real->bool;
  let s t be real^M->bool;
  let v be ?907501;
  assume linear f /\ (forall x y. f x = f y ==> x = y) [hyp];
  now [sufficient6]
    let y be real^N;
    thus (exists u.
         (forall x. x IN t ==> sgn (u (f x))) /\
         sum (s UNION t) (u o f) = &1 /\
         f (vsum (s UNION t) (\x. (u o f) x % x)) = y) <=>
    (exists x.
         y = f x /\
         (exists u.
              (forall x. x IN t ==> sgn (u x)) /\
              sum (s UNION t) u = &1 /\
              vsum (s UNION t) (\x. u x % x) = x))
    proof
      (exists u.
           (forall x. x IN t ==> sgn (u (f x))) /\
           sum (s UNION t) (u o f) = &1 /\
           f (vsum (s UNION t) (\x. (u o f) x % x)) = y)
      ==> (exists x.
               y = f x /\
               (exists u.
                    (forall x. x IN t ==> sgn (u x)) /\
                    sum (s UNION t) u = &1 /\
                    vsum (s UNION t) (\x. u x % x) = x)) [forward]
      proof
        now [sufficient7]
          let u be real^N->real;
          assume forall x. x IN t ==> sgn (u (f x)) [hyp2];
          assume sum (s UNION t) (u o f) = &1 [hyp3];
          assume f (vsum (s UNION t) (\x. (u o f) x % x)) = y [hyp4];
          thus exists x.
              y = f x /\
              (exists u.
                   (forall x. x IN t ==> sgn (u x)) /\
                   sum (s UNION t) u = &1 /\
                   vsum (s UNION t) (\x. u x % x) = x)
          proof
            take vsum (s UNION t) (\x. (u o f) x % x);
            exists u'.
                (forall x. x IN t ==> sgn (u' x)) /\
                sum (s UNION t) u' = &1 /\
                vsum (s UNION t) (\x. u' x % x) =
                vsum (s UNION t) (\x. (u o f) x % x) [sufficient8]
            proof
              take u o f;
            qed by ASM_REWRITE_TAC [o_THM], hyp2, hyp3;
          qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, sufficient8;
        end;
      qed by DISCH_THEN (X_CHOOSE_THEN `u:real^N->real` STRIP_ASSUME_TAC), hyp, sufficient7;
      (exists x.
           y = f x /\
           (exists u.
                (forall x. x IN t ==> sgn (u x)) /\
                sum (s UNION t) u = &1 /\
                vsum (s UNION t) (\x. u x % x) = x))
      ==> (exists u.
               (forall x. x IN t ==> sgn (u (f x))) /\
               sum (s UNION t) (u o f) = &1 /\
               f (vsum (s UNION t) (\x. (u o f) x % x)) = y) [backward]
      proof
        now [sufficient11]
          let g be real^N->real^M;
          assume linear g [hyp5];
          assume forall x. g (f x) = x [hyp6];
          thus (exists x.
               y = f x /\
               (exists u.
                    (forall x. x IN t ==> sgn (u x)) /\
                    sum (s UNION t) u = &1 /\
                    vsum (s UNION t) (\x. u x % x) = x))
          ==> (exists u.
                   (forall x. x IN t ==> sgn (u (f x))) /\
                   sum (s UNION t) (u o f) = &1 /\
                   f (vsum (s UNION t) (\x. u (f x) % x)) = y)
          proof
            now [sufficient12]
              let x be real^M;
              thus (exists u.
                   (forall x. x IN t ==> sgn (u x)) /\
                   sum (s UNION t) u = &1 /\
                   vsum (s UNION t) (\x. u x % x) = x)
              ==> (exists u.
                       (forall x. x IN t ==> sgn (u (f x))) /\
                       sum (s UNION t) (u o f) = &1 /\
                       f (vsum (s UNION t) (\x. u (f x) % x)) = f x)
              proof
                now [sufficient13]
                  let u be real^M->real;
                  assume forall x. x IN t ==> sgn (u x) [hyp7];
                  assume sum (s UNION t) u = &1 [hyp8];
                  assume vsum (s UNION t) (\x. u x % x) = x [hyp9];
                  thus exists u.
                      (forall x. x IN t ==> sgn (u (f x))) /\
                      sum (s UNION t) (u o f) = &1 /\
                      f (vsum (s UNION t) (\x. u (f x) % x)) = f x
                  proof
                    take u o g;
                  qed by ASM_REWRITE_TAC [o_DEF; ETA_AX], hyp, hyp5, hyp6, hyp7, hyp8, hyp9;
                end;
              qed by DISCH_THEN (X_CHOOSE_THEN `u:real^M->real` STRIP_ASSUME_TAC), hyp, hyp5, hyp6, sufficient13;
            end;
          qed by DISCH_THEN
            (X_CHOOSE_THEN `x:real^M` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)), hyp, hyp5, hyp6, sufficient12;
        end;
        (exists g. linear g /\ (forall x. g (f x) = x))
        ==> (exists x.
                 y = f x /\
                 (exists u.
                      (forall x. x IN t ==> sgn (u x)) /\
                      sum (s UNION t) u = &1 /\
                      vsum (s UNION t) (\x. u x % x) = x))
        ==> (exists u.
                 (forall x. x IN t ==> sgn (u (f x))) /\
                 sum (s UNION t) (u o f) = &1 /\
                 f (vsum (s UNION t) (\x. u (f x) % x)) = y) [sufficient10] by DISCH_THEN (X_CHOOSE_THEN `g:real^N->real^M` STRIP_ASSUME_TAC), hyp, sufficient11;
        (linear f /\ (forall x y. f x = f y ==> x = y)
         ==> (exists g. linear g /\ g o f = I))
        ==> (exists x.
                 y = f x /\
                 (exists u.
                      (forall x. x IN t ==> sgn (u x)) /\
                      sum (s UNION t) u = &1 /\
                      vsum (s UNION t) (\x. u x % x) = x))
        ==> (exists u.
                 (forall x. x IN t ==> sgn (u (f x))) /\
                 sum (s UNION t) (u o f) = &1 /\
                 f (vsum (s UNION t) (\x. (u o f) x % x)) = y) [sufficient9] by ASM_REWRITE_TAC [FUN_EQ_THM; o_THM; I_THM], hyp, sufficient10;
      qed by MP_TAC (ISPEC `f:real^M->real^N` LINEAR_INJECTIVE_LEFT_INVERSE), hyp, sufficient9;
    qed by EQ_TAC, forward, backward;
  end;
  forall x.
      (exists u.
           (forall x. x IN t ==> sgn (u (f x))) /\
           sum (s UNION t) (u o f) = &1 /\
           f (vsum (s UNION t) (\x. (u o f) x % x)) = x) <=>
      (exists x'.
           x = f x' /\
           (exists u.
                (forall x. x IN t ==> sgn (u x)) /\
                sum (s UNION t) u = &1 /\
                vsum (s UNION t) (\x. u x % x) = x')) [sufficient5] by X_GEN_TAC `y:real^N`, hyp, sufficient6;
  forall x.
      (exists u.
           (forall x. x IN t ==> sgn (u (f x))) /\
           sum (IMAGE f (s UNION t)) u = &1 /\
           vsum (IMAGE f (s UNION t)) (\x. u x % x) = x) <=>
      (exists x'.
           x = f x' /\
           (exists u.
                (forall x. x IN t ==> sgn (u x)) /\
                sum (s UNION t) u = &1 /\
                vsum (s UNION t) (\x. u x % x) = x')) [sufficient4] by exec_tactic "let lemma0 =\n  prove\n    ((parse_term\n        \"vsum s (\\\\x. u x % x) = vsum {x | x IN s /\\\\ ~(u x = &0)} (\\\\x. u x % x)\"),\n      (then_\n         (then_\n            (then_ (MATCH_MP_TAC VSUM_SUPERSET)\n               (SIMP_TAC [SUBSET; IN_ELIM_THM]))\n            (REWRITE_TAC [TAUT (parse_term \"p /\\\\ ~(p /\\\\ ~q) <=> p /\\\\ q\")]))\n         (SIMP_TAC [o_THM; VECTOR_MUL_LZERO]))) in\nlet lemma1 =\n  prove\n    ((parse_term\n        \"!f:real^M->real^N s.\\n           linear f /\\\\ (!x y. f x = f y ==> x = y)\\n           ==> (sum(IMAGE f s) u = &1 /\\\\ vsum(IMAGE f s) (\\\\x. u x % x) = y <=>\\n                sum s (u o f) = &1 /\\\\ f(vsum s (\\\\x. (u o f) x % x)) = y)\"),\n      (thenl_\n         (then_\n            (thenl_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (thenl_\n                              (then_\n                                 (then_ (REPEAT STRIP_TAC)\n                                    (W\n                                       ((o)\n                                          ((o)\n                                             ((o) MP_TAC\n                                                (PART_MATCH ((o) lhs rand)\n                                                   SUM_IMAGE))\n                                             (funpow 3 lhand)) snd)))\n                                 ANTS_TAC)\n                              [ASM_MESON_TAC []; DISCH_THEN SUBST1_TAC])\n                           (MATCH_MP_TAC\n                              (MESON []\n                                 (parse_term\n                                    \"(p ==> z = x) ==> (p /\\\\ x = y <=> p /\\\\ z = y)\"))))\n                        DISCH_TAC) (ONCE_REWRITE_TAC [lemma0]))\n                  (SUBGOAL_THEN\n                     (parse_term\n                        \"{y | y IN IMAGE (f:real^M->real^N) s /\\\\ ~(u y = &0)} =\\n      IMAGE f {x | x IN s /\\\\ ~(u(f x) = &0)}\")\n                     SUBST1_TAC)) [ASM SET_TAC []; CONV_TAC SYM_CONV])\n            (SUBGOAL_THEN\n               (parse_term\n                  \"FINITE {x | x IN s /\\\\ ~(u((f:real^M->real^N) x) = &0)}\")\n               ASSUME_TAC))\n         [then_\n            (then_\n               (then_\n                  (then_\n                     (FIRST_X_ASSUM\n                        ((o) MP_TAC\n                           (GEN_REWRITE_RULE\n                              ((o) ((o) LAND_CONV RATOR_CONV) RATOR_CONV)\n                              [sum])))\n                     (ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES]))\n                  (REWRITE_TAC [GSYM sum; support; NEUTRAL_REAL_ADD; o_THM]))\n               COND_CASES_TAC) (ASM_REWRITE_TAC [REAL_OF_NUM_EQ; ARITH_EQ]);\n         then_\n           (then_\n              (then_\n                 (thenl_\n                    (then_\n                       (W\n                          ((o)\n                             ((o)\n                                ((o) MP_TAC\n                                   (PART_MATCH ((o) lhs rand) VSUM_IMAGE))\n                                lhand) snd)) ANTS_TAC)\n                    [then_ (ASM_REWRITE_TAC []) (ASM_MESON_TAC []); ALL_TAC])\n                 (DISCH_THEN SUBST1_TAC)) (REWRITE_TAC [o_DEF]))\n           (ASM_SIMP_TAC [LINEAR_VSUM; o_DEF; GSYM LINEAR_CMUL])])) in\nFIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP lemma1 th])", hyp, sufficient5;
  forall x.
      (exists u.
           (forall x. x IN t ==> sgn (u (f x))) /\
           sum (IMAGE f s UNION IMAGE f t) u = &1 /\
           vsum (IMAGE f s UNION IMAGE f t) (\x. u x % x) = x) <=>
      (exists x'.
           x = f x' /\
           (exists u.
                (forall x. x IN t ==> sgn (u x)) /\
                sum (s UNION t) u = &1 /\
                vsum (s UNION t) (\x. u x % x) = x')) [sufficient3] by REWRITE_TAC [GSYM IMAGE_UNION], sufficient4;
  forall x.
      (exists u.
           (forall x. x IN t ==> sgn (u (f x))) /\
           sum (IMAGE f s UNION IMAGE f t) u = &1 /\
           vsum (IMAGE f s UNION IMAGE f t) (\x. u x % x) = x) <=>
      x IN IMAGE f (affsign sgn s t) [sufficient2] by REWRITE_TAC
    [IN_IMAGE;
    Miz3_import_facts.get
      "@binding:Multivariate/wlog_examples.ml:293:4:IN_AFFSIGN:0"], sufficient3;
  forall x.
      (exists u.
           (forall x. x IN IMAGE f t ==> sgn (u x)) /\
           sum (IMAGE f s UNION IMAGE f t) u = &1 /\
           vsum (IMAGE f s UNION IMAGE f t) (\x. u x % x) = x) <=>
      x IN IMAGE f (affsign sgn s t) [sufficient] by REWRITE_TAC [FORALL_IN_IMAGE], sufficient2;
qed by REWRITE_TAC
  [EXTENSION;
  Miz3_import_facts.get
    "@binding:Multivariate/wlog_examples.ml:293:4:IN_AFFSIGN:0"], sufficient;
|miz}));;

let AFF_GE_INJECTIVE_LINEAR_IMAGE = Miz3_inline.prove
 (`!f:real^M->real^N s t.
        linear f /\ (!x y. f x = f y ==> x = y)
        ==> aff_ge (IMAGE f s) (IMAGE f t) = IMAGE f (aff_ge s t)`,
  ("@binding:Multivariate/wlog_examples.ml:354:4:AFF_GE_INJECTIVE_LINEAR_IMAGE:0", {miz|!(f:real^M->real^N) s t. (linear f /\ (forall x y. f x = f y ==> x = y)
==> aff_ge (IMAGE f s) (IMAGE f t) = IMAGE f (aff_ge s t)) by REWRITE_TAC [aff_ge_def; AFFSIGN_INJECTIVE_LINEAR_IMAGE];
|miz}));;

let AFF_GT_INJECTIVE_LINEAR_IMAGE = Miz3_inline.prove
 (`!f:real^M->real^N s t.
        linear f /\ (!x y. f x = f y ==> x = y)
        ==> aff_gt (IMAGE f s) (IMAGE f t) = IMAGE f (aff_gt s t)`,
  ("@binding:Multivariate/wlog_examples.ml:360:4:AFF_GT_INJECTIVE_LINEAR_IMAGE:0", {miz|!(f:real^M->real^N) s t. (linear f /\ (forall x y. f x = f y ==> x = y)
==> aff_gt (IMAGE f s) (IMAGE f t) = IMAGE f (aff_gt s t)) by REWRITE_TAC [aff_gt_def; AFFSIGN_INJECTIVE_LINEAR_IMAGE];
|miz}));;

let AFF_LE_INJECTIVE_LINEAR_IMAGE = Miz3_inline.prove
 (`!f:real^M->real^N s t.
        linear f /\ (!x y. f x = f y ==> x = y)
        ==> aff_le (IMAGE f s) (IMAGE f t) = IMAGE f (aff_le s t)`,
  ("@binding:Multivariate/wlog_examples.ml:366:4:AFF_LE_INJECTIVE_LINEAR_IMAGE:0", {miz|!(f:real^M->real^N) s t. (linear f /\ (forall x y. f x = f y ==> x = y)
==> aff_le (IMAGE f s) (IMAGE f t) = IMAGE f (aff_le s t)) by REWRITE_TAC [aff_le_def; AFFSIGN_INJECTIVE_LINEAR_IMAGE];
|miz}));;

let AFF_LT_INJECTIVE_LINEAR_IMAGE = Miz3_inline.prove
 (`!f:real^M->real^N s t.
        linear f /\ (!x y. f x = f y ==> x = y)
        ==> aff_lt (IMAGE f s) (IMAGE f t) = IMAGE f (aff_lt s t)`,
  ("@binding:Multivariate/wlog_examples.ml:372:4:AFF_LT_INJECTIVE_LINEAR_IMAGE:0", {miz|!(f:real^M->real^N) s t. (linear f /\ (forall x y. f x = f y ==> x = y)
==> aff_lt (IMAGE f s) (IMAGE f t) = IMAGE f (aff_lt s t)) by REWRITE_TAC [aff_lt_def; AFFSIGN_INJECTIVE_LINEAR_IMAGE];
|miz}));;

add_linear_invariants
  [AFFSIGN_INJECTIVE_LINEAR_IMAGE;
   AFF_GE_INJECTIVE_LINEAR_IMAGE;
   AFF_GT_INJECTIVE_LINEAR_IMAGE;
   AFF_LE_INJECTIVE_LINEAR_IMAGE;
   AFF_LT_INJECTIVE_LINEAR_IMAGE];;

let IN_AFFSIGN_TRANSLATION = Miz3_inline.prove
 (`!sgn s t a v:real^N.
        affsign sgn s t v
        ==> affsign sgn (IMAGE (\x. a + x) s) (IMAGE (\x. a + x) t) (a + v)`,
  ("@binding:Multivariate/wlog_examples.ml:385:4:IN_AFFSIGN_TRANSLATION:0", {miz|!sgn (s :real^N->bool) t a v.
    affsign sgn (s :real^N->bool) t v
    ==> affsign sgn (IMAGE (\x. vector_add a x) (s :real^N->bool))
        (IMAGE (\x. vector_add a x) t)
        (vector_add a v) [1]
proof
  let sgn be real->bool;
  let s t be real^N->bool;
  let a v be real^N;
  !f.
      sum (s UNION t) f = (real_of_num 1)
      ==> (!w. w IN t ==> sgn (f w))
      ==> (?f'.
               vector_add a (vsum (s UNION t) (\v. f v % v)) =
               vsum
               (IMAGE (\x. vector_add a x) s UNION
                IMAGE (\x. vector_add a x) t)
               (\v. f' v % v) /\
               (!w.
                    w IN (\w. IMAGE (\x. vector_add a x) t w)
                    ==> sgn (f' w)) /\
               sum
               (IMAGE (\x. vector_add a x) s UNION
                IMAGE (\x. vector_add a x) t)
               f' =
               (real_of_num 1)) [2]
  proof
    let f be real^N->real;
    assume sum (s UNION t) f = (real_of_num 1) [3];
    assume !w. w IN t ==> sgn (f w) [4];
    (!x. x IN s UNION t /\ ~(f x = (real_of_num 0)) ==> x IN s UNION t) /\
    (!x.
    x IN s UNION t /\ ~(x IN s UNION t /\ ~(f x = (real_of_num 0)))
    ==> f x = (real_of_num 0) \/ x = vec 0) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),4,3;
    {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} SUBSET s UNION t /\
    (!x.
    x IN s UNION t /\
    ~(x IN {x | x IN s UNION t /\ ~(f x = (real_of_num 0))})
    ==> (\v. f v % v) x = vec 0) [6]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [VECTOR_MUL_EQ_0; SUBSET; IN_ELIM_THM])),4,3,5;
    vsum (s UNION t) (\v. f v % v) =
    vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} (\v. f v % v) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC VSUM_SUPERSET),4,3,6;
    vector_add a (vsum (s UNION t) (\v. f v % v)) =
    vector_add a
    (vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} (\v. f v % v)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),4,3,7;
    FINITE {x | x IN s UNION t /\ ~(f x = (real_of_num 0))}
    ==> sum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} f = (real_of_num 1)
    ==> T [9]
    proof
      assume FINITE {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} [10];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_OF_NUM_EQ; ARITH_EQ]),4,10;
    ~FINITE {x | x IN s UNION t /\ ~(f x = (real_of_num 0))}
    ==> (real_of_num 0) = (real_of_num 1)
    ==> F [11]
    proof
      assume ~FINITE {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} [12];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_OF_NUM_EQ; ARITH_EQ]),4,12;
    (if FINITE {x | x IN s UNION t /\ ~(f x = (real_of_num 0))}
     then sum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} f
     else (real_of_num 0)) =
    (real_of_num 1)
    ==> FINITE {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} [13]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,9,11;
    (if FINITE (support real_add f (s UNION t))
     then iterate real_add (support real_add f (s UNION t)) f
     else neutral real_add) =
    (real_of_num 1)
    ==> FINITE {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} [14]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM sum; support; NEUTRAL_REAL_ADD]),4,13;
    iterate real_add (s UNION t) f = (real_of_num 1)
    ==> FINITE {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} [15]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES]),4,14;
    FINITE {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (GEN_REWRITE_RULE ((o) ((o) LAND_CONV RATOR_CONV) RATOR_CONV) [sum]))),4,3,15;
    FINITE {x | x IN s UNION t /\ ~(f x = (real_of_num 0))}
    ==> vector_add a
    (vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} (\v. f v % v)) =
    vsum
    (IMAGE (\x. vector_add a x)
    {x | x IN s UNION t /\ ~(f x = (real_of_num 0))})
    (\v. f (vector_sub v a) % v) [17]
    proof
      assume FINITE {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} [18];
      {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} SUBSET s UNION t /\
      (!x.
           x IN s UNION t /\
           ~(x IN {x | x IN s UNION t /\ ~(f x = (real_of_num 0))})
           ==> f x = (real_of_num 0)) [19]
        by MIZ3_HOL_CONTEXT [""; ""] (SET_TAC []),4,18;
      sum (s UNION t) f =
      sum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} f [20]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_SUPERSET),4,18,19;
      (real_of_num 1) =
      sum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} f [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) SUBST1_TAC SYM)),4,3,18,20;
      ((%) :real->real^N->real^N) (real_of_num 1) =
      ((%) :real->real^N->real^N)
      (sum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} f) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),4,3,18,21;
      (real_of_num 1) % a =
      sum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} f % a [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_THM_TAC),4,3,18,22;
      a = sum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} f % a [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM VECTOR_MUL_LID]),4,3,18,23;
      a =
      vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))}
      (\x. f x % a) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [VSUM_RMUL]),4,3,18,24;
      vector_add a =
      vector_add
      (vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))}
      (\x. f x % a)) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),4,3,18,25;
      vector_add a
      (vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))}
      (\v. f v % v)) =
      vector_add
      (vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))}
      (\x. f x % a))
      (vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))}
      (\x. f x % x)) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_THM_TAC),4,3,18,26;
      vector_add a
      (vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))}
      (\v. f v % v)) =
      vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))}
      (\x. f x % vector_add a x) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [VECTOR_ADD_LDISTRIB; VSUM_ADD]),4,3,18,27;
      vector_add a
      (vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))}
      (\v. f v % v)) =
      vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))}
      ((\v. f (vector_sub v a) % v) o (\x. vector_add a x)) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [o_DEF; VECTOR_ADD_SUB]),4,3,18,28;
      vsum
      (IMAGE (\x. vector_add a x)
      {x | x IN s UNION t /\ ~(f x = (real_of_num 0))})
      (\v. f (vector_sub v a) % v) =
      vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))}
      ((\v. f (vector_sub v a) % v) o (\x. vector_add a x))
      ==> vector_add a
          (vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))}
          (\v. f v % v)) =
          vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))}
          ((\v. f (vector_sub v a) % v) o (\x. vector_add a x)) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),4,3,18,29;
      (FINITE {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} /\
       (!x y.
            x IN {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} /\
            y IN {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} /\
            (\x. vector_add a x) x = (\x. vector_add a x) y
            ==> x = y)
       ==> vsum
           (IMAGE (\x. vector_add a x)
           {x | x IN s UNION t /\ ~(f x = (real_of_num 0))})
           (\v. f (vector_sub v a) % v) =
           vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))}
           ((\v. f (vector_sub v a) % v) o (\x. vector_add a x)))
      ==> vector_add a
          (vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))}
          (\v. f v % v)) =
          vsum
          (IMAGE (\x. vector_add a x)
          {x | x IN s UNION t /\ ~(f x = (real_of_num 0))})
          (\v. f (vector_sub v a) % v) [31]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [VECTOR_ARITH (parse_term "a + x:real^N = a + y <=> x = y")])),4,3,18,30;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) VSUM_IMAGE)) rhs) snd)),4,3,18,31;
    vector_add a
    (vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} (\v. f v % v)) =
    vsum
    (IMAGE (\x. vector_add a x) {x | x IN s UNION t /\ ~(f x = (real_of_num 0))})
    (\v. f (vector_sub v a) % v) [32] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term "FINITE {x:real^N | x IN s UNION t /\\ ~(f x = &0)}")
  ASSUME_TAC),4,3,16,17;
    IMAGE (\x. vector_add a x) {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} SUBSET
    IMAGE (\x. vector_add a x) (s UNION t) [33]
      by MIZ3_HOL_CONTEXT [""; ""] (SET_TAC []),4,3;
    !x.
    x IN s UNION t
    ==> ~(vector_add a x IN
    IMAGE (\x. vector_add a x)
    {x | x IN s UNION t /\ ~(f x = (real_of_num 0))})
    ==> f x = (real_of_num 0) \/ vector_add a x = vec 0 [34]
      by MIZ3_HOL_CONTEXT [""; ""] (SET_TAC []),4,3;
    !x.
    x IN s UNION t
    ==> ~(vector_add a x IN
    IMAGE (\x. vector_add a x)
    {x | x IN s UNION t /\ ~(f x = (real_of_num 0))})
    ==> f (vector_sub (vector_add a x) a) = (real_of_num 0) \/
    vector_add a x = vec 0 [35]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [VECTOR_ADD_SUB]),4,3,34;
    !x.
    x IN IMAGE (\x. vector_add a x) (s UNION t) /\
    ~(x IN
    IMAGE (\x. vector_add a x)
    {x | x IN s UNION t /\ ~(f x = (real_of_num 0))})
    ==> (\v. f (vector_sub v a) % v) x = vec 0 [36]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [IMP_CONJ; FORALL_IN_IMAGE; VECTOR_MUL_EQ_0])),4,3,35;
    IMAGE (\x. vector_add a x) {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} SUBSET
    IMAGE (\x. vector_add a x) (s UNION t) /\
    (!x.
    x IN IMAGE (\x. vector_add a x) (s UNION t) /\
    ~(x IN
    IMAGE (\x. vector_add a x)
    {x | x IN s UNION t /\ ~(f x = (real_of_num 0))})
    ==> (\v. f (vector_sub v a) % v) x = vec 0) [37]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC)),4,3,33,36;
    vsum (IMAGE (\x. vector_add a x) (s UNION t)) (\v. f (vector_sub v a) % v) =
    vsum
    (IMAGE (\x. vector_add a x) {x | x IN s UNION t /\ ~(f x = (real_of_num 0))})
    (\v. f (vector_sub v a) % v) [38]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC VSUM_SUPERSET),4,3,37;
    vsum
    (IMAGE (\x. vector_add a x) {x | x IN s UNION t /\ ~(f x = (real_of_num 0))})
    (\v. f (vector_sub v a) % v) =
    vsum (IMAGE (\x. vector_add a x) (s UNION t)) (\v. f (vector_sub v a) % v) [39]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC SYM_CONV),4,3,38;
    vector_add a
    (vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} (\v. f v % v)) =
    vsum
    (IMAGE (\x. vector_add a x) {x | x IN s UNION t /\ ~(f x = (real_of_num 0))})
    (\v. f (vector_sub v a) % v) /\
    vsum
    (IMAGE (\x. vector_add a x) {x | x IN s UNION t /\ ~(f x = (real_of_num 0))})
    (\v. f (vector_sub v a) % v) =
    vsum (IMAGE (\x. vector_add a x) (s UNION t)) (\v. f (vector_sub v a) % v) [40]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,32,39;
    ?y.
    vector_add a
    (vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} (\v. f v % v)) =
    y /\
    y =
    vsum (IMAGE (\x. vector_add a x) (s UNION t))
    (\v. f (vector_sub v a) % v) [41]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "vsum (IMAGE (\\x:real^N. a + x)\n                          {x | x IN s UNION t /\\ ~(f x = &0)})\n                   (\\v. f(v - a) % v)")),4,3,40;
    vector_add a
    (vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} (\v. f v % v)) =
    vsum (IMAGE (\x. vector_add a x) (s UNION t)) (\v. f (vector_sub v a) % v) [42]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_TRANS),4,3,41;
    vector_add a (vsum (s UNION t) (\v. f v % v)) =
    vector_add a
    (vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} (\v. f v % v)) /\
    vector_add a
    (vsum {x | x IN s UNION t /\ ~(f x = (real_of_num 0))} (\v. f v % v)) =
    vsum (IMAGE (\x. vector_add a x) (s UNION t)) (\v. f (vector_sub v a) % v) [43]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,8,42;
    ?y.
    vector_add a (vsum (s UNION t) (\v. f v % v)) = y /\
    y =
    vsum (IMAGE (\x. vector_add a x) (s UNION t))
    (\v. f (vector_sub v a) % v) [44]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "a + vsum {x | x IN s UNION t /\\ ~(f x = &0)} (\\v:real^N. f v % v)")),4,3,43;
    vector_add a (vsum (s UNION t) (\v. f v % v)) =
    vsum (IMAGE (\x. vector_add a x) (s UNION t)) (\v. f (vector_sub v a) % v) [45]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_TRANS),4,3,44;
    !w. w IN (\w. IMAGE (\x. vector_add a x) t w) ==> sgn (f (vector_sub w a)) [46] by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [FORALL_IN_IMAGE;
  ETA_AX;
  VECTOR_ARITH (parse_term "(a + x) - a:real^N = x")]),4,3;
    sum (IMAGE (\x. vector_add a x) (s UNION t)) (\x. f (vector_sub x a)) =
    sum (s UNION t) ((\x. f (vector_sub x a)) o (\x. vector_add a x))
    ==> sum (s UNION t) ((\x. f (vector_sub x a)) o (\x. vector_add a x)) =
    (real_of_num 1) [47]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [o_DEF; VECTOR_ADD_SUB; ETA_AX]),4,3;
    ((!x y.
    x IN s UNION t /\
    y IN s UNION t /\
    (\x. vector_add a x) x = (\x. vector_add a x) y
    ==> x = y)
    ==> sum (IMAGE (\x. vector_add a x) (s UNION t)) (\x. f (vector_sub x a)) =
    sum (s UNION t) ((\x. f (vector_sub x a)) o (\x. vector_add a x)))
    ==> sum (IMAGE (\x. vector_add a x) (s UNION t)) (\x. f (vector_sub x a)) =
    (real_of_num 1) [48]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [VECTOR_ARITH (parse_term "a + x:real^N = a + y <=> x = y")])),4,3,47;
    sum (IMAGE (\x. vector_add a x) (s UNION t)) (\x. f (vector_sub x a)) =
    (real_of_num 1) [49]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) SUM_IMAGE)) lhs) snd)),4,3,48;
    vector_add a (vsum (s UNION t) (\v. f v % v)) =
    vsum (IMAGE (\x. vector_add a x) (s UNION t)) (\v. f (vector_sub v a) % v) /\
    (!w. w IN (\w. IMAGE (\x. vector_add a x) t w) ==> sgn (f (vector_sub w a))) /\
    sum (IMAGE (\x. vector_add a x) (s UNION t)) (\x. f (vector_sub x a)) =
    (real_of_num 1) [50]
      by MIZ3_HOL_BRANCHES [""; ""] 3 (REPEAT CONJ_TAC),4,3,45,46,49;
    vector_add a (vsum (s UNION t) (\v. f v % v)) =
    vsum (IMAGE (\x. vector_add a x) s UNION IMAGE (\x. vector_add a x) t)
    (\v. (\x. f (vector_sub x a)) v % v) /\
    (!w.
    w IN (\w. IMAGE (\x. vector_add a x) t w)
    ==> sgn ((\x. f (vector_sub x a)) w)) /\
    sum (IMAGE (\x. vector_add a x) s UNION IMAGE (\x. vector_add a x) t)
    (\x. f (vector_sub x a)) =
    (real_of_num 1) [51]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GSYM IMAGE_UNION])),4,3,50;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "\\x. (f:real^N->real)(x - a)")),4,3,51;
  (?f.
       v = vsum (s UNION t) (\v. f v % v) /\
       (!w. w IN t ==> sgn (f w)) /\
       sum (s UNION t) f = (real_of_num 1))
  ==> (?f.
           vector_add a v =
           vsum
           (IMAGE (\x. vector_add a x) s UNION
            IMAGE (\x. vector_add a x) t)
           (\v. f v % v) /\
           (!w.
                w IN (\w. IMAGE (\x. vector_add a x) t w) ==> sgn (f w)) /\
           sum
           (IMAGE (\x. vector_add a x) s UNION
            IMAGE (\x. vector_add a x) t)
           f =
           (real_of_num 1)) [52] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "f:real^N->real")
     (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))),2;
  (?f.
       v = vsum (s UNION t) (\v. f v % v) /\
       (!w. t w ==> sgn (f w)) /\
       sum (s UNION t) f = (real_of_num 1))
  ==> (?f.
           vector_add a v =
           vsum
           (IMAGE (\x. vector_add a x) s UNION
            IMAGE (\x. vector_add a x) t)
           (\v. f v % v) /\
           (!w. IMAGE (\x. vector_add a x) t w ==> sgn (f w)) /\
           sum
           (IMAGE (\x. vector_add a x) s UNION
            IMAGE (\x. vector_add a x) t)
           f =
           (real_of_num 1)) [53]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [SET_RULE (parse_term "(!x. s x ==> p x) <=> (!x. x IN s ==> p x)")]),52;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [affsign; lin_combo]),53;
|miz}));;

let AFFSIGN_TRANSLATION = Miz3_inline.prove
 (`!a:real^N sgn s t.
        affsign sgn (IMAGE (\x. a + x) s) (IMAGE (\x. a + x) t) =
        IMAGE (\x. a + x) (affsign sgn s t)`,
  ("@binding:Multivariate/wlog_examples.ml:434:4:AFFSIGN_TRANSLATION:0", {miz|!(a:real^N) sgn s t. (affsign sgn (IMAGE (\x. a + x) s) (IMAGE (\x. a + x) t) =
IMAGE (\x. a + x) (affsign sgn s t))
proof
  let a be real^N;
  let sgn be real->bool;
  let s t be real^N->bool;
  affsign sgn (IMAGE (\x. a + x) s) (IMAGE (\x. a + x) t) SUBSET
  IMAGE (\x. a + x) (affsign sgn s t) /\
  IMAGE (\x. a + x) (affsign sgn s t) SUBSET
  affsign sgn (IMAGE (\x. a + x) s) (IMAGE (\x. a + x) t) [sufficient]
  proof
    thus affsign sgn (IMAGE (\x. a + x) s) (IMAGE (\x. a + x) t) SUBSET
    IMAGE (\x. a + x) (affsign sgn s t)
    proof
      forall x.
          affsign sgn (IMAGE (\x. a + x) s) (IMAGE (\x. a + x) t) x
          ==> IMAGE (\x. a + x) (affsign sgn s t) x [sufficient4]
      proof
        let x be real^N;
        affsign sgn s t (--a + x) ==> IMAGE (\x. a + x) (affsign sgn s t) x [sufficient6]
        proof
          assume affsign sgn s t (--a + x) [hyp];
          exists x'. x' IN affsign sgn s t /\ x = a + x' [sufficient7]
          proof
            take --a + x;
          qed by (ASM_REWRITE_TAC [IN] THEN VECTOR_ARITH_TAC), hyp;
        qed by REWRITE_TAC [IMAGE; IN_ELIM_THM], sufficient7;
        affsign sgn (IMAGE (\x. --a + x) (IMAGE (\x. a + x) s))
        (IMAGE (\x. --a + x) (IMAGE (\x. a + x) t))
        (--a + x)
        ==> IMAGE (\x. a + x) (affsign sgn s t) x [sufficient5] by REWRITE_TAC
          [GSYM IMAGE_o;
          o_DEF;
          VECTOR_ARITH `--a + a + x:real^N = x`;
          IMAGE_ID], sufficient6;
      qed by DISCH_THEN
        ((o) ((o) MP_TAC (SPEC `--a:real^N`))
           (MATCH_MP IN_AFFSIGN_TRANSLATION)), sufficient5;
    qed by REWRITE_TAC [SUBSET; IN], sufficient4;
    thus IMAGE (\x. a + x) (affsign sgn s t) SUBSET
    affsign sgn (IMAGE (\x. a + x) s) (IMAGE (\x. a + x) t)
    proof
      forall x.
          x IN affsign sgn s t
          ==> a + x IN
              affsign sgn (IMAGE (\x. a + x) s) (IMAGE (\x. a + x) t) [sufficient2]
      proof
        let x be real^N;
        affsign sgn s t x
        ==> affsign sgn (IMAGE (\x. a + x) s) (IMAGE (\x. a + x) t) (a + x) [sufficient3] by (DISCH_THEN
          ((o) ((o) MP_TAC (SPEC `a:real^N`))
             (MATCH_MP IN_AFFSIGN_TRANSLATION)) THEN REWRITE_TAC []);
      qed by REWRITE_TAC [IN], sufficient3;
    qed by REWRITE_TAC [SUBSET; FORALL_IN_IMAGE], sufficient2;
  end;
qed by MATCH_MP_TAC SUBSET_ANTISYM, sufficient;
|miz}));;

let AFF_GE_TRANSLATION = Miz3_inline.prove
 (`!a:real^N s t.
        aff_ge (IMAGE (\x. a + x) s) (IMAGE (\x. a + x) t) =
        IMAGE (\x. a + x) (aff_ge s t)`,
  ("@binding:Multivariate/wlog_examples.ml:450:4:AFF_GE_TRANSLATION:0", {miz|!(a:real^N) s t. (aff_ge (IMAGE (\x. a + x) s) (IMAGE (\x. a + x) t) =
IMAGE (\x. a + x) (aff_ge s t)) by REWRITE_TAC [aff_ge_def; AFFSIGN_TRANSLATION];
|miz}));;

let AFF_GT_TRANSLATION = Miz3_inline.prove
 (`!a:real^N s t.
        aff_gt (IMAGE (\x. a + x) s) (IMAGE (\x. a + x) t) =
        IMAGE (\x. a + x) (aff_gt s t)`,
  ("@binding:Multivariate/wlog_examples.ml:456:4:AFF_GT_TRANSLATION:0", {miz|!(a:real^N) s t. (aff_gt (IMAGE (\x. a + x) s) (IMAGE (\x. a + x) t) =
IMAGE (\x. a + x) (aff_gt s t)) by REWRITE_TAC [aff_gt_def; AFFSIGN_TRANSLATION];
|miz}));;

let AFF_LE_TRANSLATION = Miz3_inline.prove
 (`!a:real^N s t.
        aff_le (IMAGE (\x. a + x) s) (IMAGE (\x. a + x) t) =
        IMAGE (\x. a + x) (aff_le s t)`,
  ("@binding:Multivariate/wlog_examples.ml:462:4:AFF_LE_TRANSLATION:0", {miz|!(a:real^N) s t. (aff_le (IMAGE (\x. a + x) s) (IMAGE (\x. a + x) t) =
IMAGE (\x. a + x) (aff_le s t)) by REWRITE_TAC [aff_le_def; AFFSIGN_TRANSLATION];
|miz}));;

let AFF_LT_TRANSLATION = Miz3_inline.prove
 (`!a:real^N s t.
        aff_lt (IMAGE (\x. a + x) s) (IMAGE (\x. a + x) t) =
        IMAGE (\x. a + x) (aff_lt s t)`,
  ("@binding:Multivariate/wlog_examples.ml:468:4:AFF_LT_TRANSLATION:0", {miz|!(a:real^N) s t. (aff_lt (IMAGE (\x. a + x) s) (IMAGE (\x. a + x) t) =
IMAGE (\x. a + x) (aff_lt s t)) by REWRITE_TAC [aff_lt_def; AFFSIGN_TRANSLATION];
|miz}));;

add_translation_invariants
  [AFFSIGN_TRANSLATION;
   AFF_GE_TRANSLATION;
   AFF_GT_TRANSLATION;
   AFF_LE_TRANSLATION;
   AFF_LT_TRANSLATION];;

(* ------------------------------------------------------------------------- *)
(* Example 3.                                                                *)
(* ------------------------------------------------------------------------- *)

let NOT_COPLANAR_NOT_COLLINEAR = Miz3_inline.prove
 (`!v1 v2 v3 w:real^N. ~coplanar {v1, v2, v3, w} ==> ~collinear {v1, v2, v3}`,
  ("@binding:Multivariate/wlog_examples.ml:485:4:NOT_COPLANAR_NOT_COLLINEAR:0", {miz|!(v1:real^N) v2 v3 w. (~coplanar {v1, v2, v3, w} ==> ~collinear {v1, v2, v3})
proof
  let v1 v2 v3 w be real^N;
  now [sufficient3]
    let x be real^N;
    thus (exists v. {v1, v2, v3} SUBSET affine hull {x, v})
    ==> (exists v w'. {v1, v2, v3, w} SUBSET affine hull {x, v, w'})
    proof
      now [sufficient5]
        let y be real^N;
        thus {v1, v2, v3} SUBSET affine hull {x, y}
        ==> (exists w'. {v1, v2, v3, w} SUBSET affine hull {x, y, w'})
        proof
          v1 IN affine hull {x, y} /\
          v2 IN affine hull {x, y} /\
          v3 IN affine hull {x, y}
          ==> (exists w'.
                   v1 IN affine hull {x, y, w'} /\
                   v2 IN affine hull {x, y, w'} /\
                   v3 IN affine hull {x, y, w'} /\
                   w IN affine hull {x, y, w'}) [sufficient6]
          proof
            assume v1 IN affine hull {x, y} /\
            v2 IN affine hull {x, y} /\
            v3 IN affine hull {x, y} [hyp];
            take w;
            v1 IN affine hull {x, y, w} [branch]
            proof
              exists t. t SUBSET affine hull {x, y, w} /\ v1 IN t [sufficient8]
              proof
                take affine hull {x, y};
                {x, y} SUBSET {x, y, w} [sufficient10] by SET_TAC [], hyp;
                affine hull {x, y} SUBSET affine hull {x, y, w} [sufficient9] by MATCH_MP_TAC HULL_MONO, sufficient10;
              qed by ASM_REWRITE_TAC [], hyp, sufficient9;
            qed by MATCH_MP_TAC (SET_RULE `!t. t SUBSET s /\ x IN t ==> x IN s`), sufficient8;
            v2 IN affine hull {x, y, w} [branch2]
            proof
              exists t. t SUBSET affine hull {x, y, w} /\ v2 IN t [sufficient11]
              proof
                take affine hull {x, y};
                {x, y} SUBSET {x, y, w} [sufficient13] by SET_TAC [], hyp;
                affine hull {x, y} SUBSET affine hull {x, y, w} [sufficient12] by MATCH_MP_TAC HULL_MONO, sufficient13;
              qed by ASM_REWRITE_TAC [], hyp, sufficient12;
            qed by MATCH_MP_TAC (SET_RULE `!t. t SUBSET s /\ x IN t ==> x IN s`), sufficient11;
            v3 IN affine hull {x, y, w} [branch3]
            proof
              exists t. t SUBSET affine hull {x, y, w} /\ v3 IN t [sufficient14]
              proof
                take affine hull {x, y};
                {x, y} SUBSET {x, y, w} [sufficient16] by SET_TAC [], hyp;
                affine hull {x, y} SUBSET affine hull {x, y, w} [sufficient15] by MATCH_MP_TAC HULL_MONO, sufficient16;
              qed by ASM_REWRITE_TAC [], hyp, sufficient15;
            qed by MATCH_MP_TAC (SET_RULE `!t. t SUBSET s /\ x IN t ==> x IN s`), sufficient14;
            v1 IN affine hull {x, y, w} /\
            v2 IN affine hull {x, y, w} /\
            v3 IN affine hull {x, y, w} [sufficient7] by REPEAT CONJ_TAC, hyp, branch, branch2, branch3;
          qed by ASM_SIMP_TAC [HULL_INC; IN_INSERT], hyp, sufficient7;
        qed by REWRITE_TAC [INSERT_SUBSET; EMPTY_SUBSET], sufficient6;
      end;
      forall v.
          {v1, v2, v3} SUBSET affine hull {x, v}
          ==> (exists w'. {v1, v2, v3, w} SUBSET affine hull {x, v, w'}) [sufficient4] by X_GEN_TAC `y:real^N`, sufficient5;
    qed by MATCH_MP_TAC MONO_EXISTS, sufficient4;
  end;
  forall u.
      (exists v. {v1, v2, v3} SUBSET affine hull {u, v})
      ==> (exists v w'. {v1, v2, v3, w} SUBSET affine hull {u, v, w'}) [sufficient2] by X_GEN_TAC `x:real^N`, sufficient3;
  (exists u v. {v1, v2, v3} SUBSET affine hull {u, v})
  ==> (exists u v w'. {v1, v2, v3, w} SUBSET affine hull {u, v, w'}) [sufficient] by MATCH_MP_TAC MONO_EXISTS, sufficient2;
qed by REWRITE_TAC [COLLINEAR_AFFINE_HULL; coplanar; CONTRAPOS_THM], sufficient;
|miz}));;

let AFFSIGN = Miz3_inline.prove
 (`affsign sgn s t =
        {y | ?f. y = vsum (s UNION t) (\v. f v % v) /\
                (!w. w IN t ==> sgn(f w)) /\
                sum (s UNION t) f = &1}`,
  ("@binding:Multivariate/wlog_examples.ml:498:4:AFFSIGN:0", {miz|parameter sgn be real->bool;
parameter s t be real^?908595->bool;
affsign sgn s t =
{y | exists f.
         y = vsum (s UNION t) (\v. f v % v) /\
         (forall w. w IN t ==> sgn (f w)) /\
         sum (s UNION t) f = &1} by REWRITE_TAC [FUN_EQ_THM; affsign; lin_combo; IN_ELIM_THM; IN];
|miz}));;

let IN_AFFSIGN = Miz3_inline.prove
 (`y IN affsign sgn s t <=>
        ?u. (!x. x IN (s UNION t) ==> x IN t ==> sgn(u x)) /\
            sum (s UNION t) u = &1 /\
            vsum (s UNION t) (\x. u(x) % x) = y`,
  ("@binding:Multivariate/wlog_examples.ml:506:4:IN_AFFSIGN:0", {miz|parameter sgn be real->bool;
parameter s t be real^?908663->bool;
parameter y be real^?908663;
y IN affsign sgn s t <=>
(exists u.
     (forall x. x IN s UNION t ==> x IN t ==> sgn (u x)) /\
     sum (s UNION t) u = &1 /\
     vsum (s UNION t) (\x. u x % x) = y) by (REWRITE_TAC [AFFSIGN; IN_ELIM_THM] THEN SET_TAC []);
|miz}));;

let LEMMA = Miz3_inline.prove
 (`!v1 v2 v3 w:real^3 p.
     plane p /\ {v1, v2, v3} SUBSET p /\
     ~coplanar {v1, v2, v3, w}
     ==> (?n n'. norm(n - n') = &1 /\
                (!x. x IN aff_ge {v1, v2, v3} {w} <=>
                     (?xx h.
                          xx IN affine hull {v1, v2, v3} /\
                          &0 <= h /\
                          x - xx = h % (n - n'))) /\
                (!x y.
                     {x, y} SUBSET affine hull {v1, v2, v3}
                     ==> (n - n') dot (x - y) = &0))`,
  ("@binding:Multivariate/wlog_examples.ml:513:4:LEMMA:0", {miz|!v1 v2 v3 w p.
    plane p /\ {v1, v2, v3} SUBSET p /\ ~coplanar {v1, v2, v3, w}
    ==> (?(n :real^3) n'.
             vector_norm (vector_sub (n :real^3) n') = (real_of_num 1) /\
             (!x.
                  (x IN aff_ge {v1, v2, v3} {w}) =
                  (?xx h.
                       xx IN affine hull {v1, v2, v3} /\
                       real_le (real_of_num 0) h /\
                       vector_sub x xx = h % vector_sub (n :real^3) n')) /\
             (!x y.
                  {x, y} SUBSET affine hull {v1, v2, v3}
                  ==> vector_sub (n :real^3) n' dot vector_sub x y =
                      (real_of_num 0))) [1]
proof
  !w v1 v2 v3.
      plane {(z :real^3) | (z :real^3)$3 = (real_of_num 0)} /\
      {v1, v2, v3} SUBSET
      {(z :real^3) | (z :real^3)$3 = (real_of_num 0)} /\
      ~coplanar {v1, v2, v3, w}
      ==> (?n n'.
               vector_norm (vector_sub n n') = (real_of_num 1) /\
               (!x.
                    (x IN aff_ge {v1, v2, v3} {w}) =
                    (?xx h.
                         xx IN affine hull {v1, v2, v3} /\
                         real_le (real_of_num 0) h /\
                         vector_sub x xx = h % vector_sub n n')) /\
               (!x y.
                    {x, y} SUBSET affine hull {v1, v2, v3}
                    ==> vector_sub n n' dot vector_sub x y =
                        (real_of_num 0))) [2]
  proof
    let w v1 v2 v3 be real^3;
    plane {(z :real^3) | (z :real^3)$3 = (real_of_num 0)}
    ==> {v1, v2, v3} SUBSET {(z :real^3) | (z :real^3)$3 = (real_of_num 0)} /\
    ~coplanar {v1, v2, v3, w}
    ==> (?n n'.
    vector_norm (vector_sub n n') = (real_of_num 1) /\
    (!x.
        (x IN aff_ge {v1, v2, v3} {w}) =
        (?xx h.
             xx IN affine hull {v1, v2, v3} /\
             real_le (real_of_num 0) h /\
             vector_sub x xx = h % vector_sub n n')) /\
    (!x y.
        {x, y} SUBSET affine hull {v1, v2, v3}
        ==> vector_sub n n' dot vector_sub x y = (real_of_num 0))) [3]
    proof
      assume (plane :(real^3->bool)->bool) {z | z$3 = (real_of_num 0)} [4];
      ~(v3 = w)
      ==> ~(v2 = w)
      ==> ~(v1 = w)
      ==> ~(v2 = v3)
      ==> ~(v1 = v3)
      ==> ~(v1 = v2)
      ==> (v1$3 = (real_of_num 0) /\
           v2$3 = (real_of_num 0) /\
           v3$3 = (real_of_num 0)) /\
          ~coplanar {v1, v2, v3, w}
      ==> (?n n'.
               vector_norm (vector_sub n n') = (real_of_num 1) /\
               (!x.
                    (x IN aff_ge {v1, v2, v3} {w}) =
                    (?xx h.
                         xx IN affine hull {v1, v2, v3} /\
                         real_le (real_of_num 0) h /\
                         vector_sub x xx = h % vector_sub n n')) /\
               (!x y.
                    x IN affine hull {v1, v2, v3} /\
                    y IN affine hull {v1, v2, v3}
                    ==> vector_sub n n' dot vector_sub x y =
                        (real_of_num 0))) [5]
      proof
        assume ~(v3 = w) [6];
        assume ~(v2 = w) [7];
        assume ~(v1 = w) [8];
        assume ~(v2 = v3) [9];
        assume ~(v1 = v3) [10];
        assume ~(v1 = v2) [11];
        ~coplanar {v1, v2, v3, w}
        ==> v3$3 = (real_of_num 0)
        ==> v2$3 = (real_of_num 0)
        ==> v1$3 = (real_of_num 0)
        ==> (?n n'.
                 vector_norm (vector_sub n n') = (real_of_num 1) /\
                 (!x.
                      (x IN aff_ge {v1, v2, v3} {w}) =
                      (?xx h.
                           xx IN affine hull {v1, v2, v3} /\
                           real_le (real_of_num 0) h /\
                           vector_sub x xx = h % vector_sub n n')) /\
                 (!x y.
                      x IN affine hull {v1, v2, v3} /\
                      y IN affine hull {v1, v2, v3}
                      ==> vector_sub n n' dot vector_sub x y =
                          (real_of_num 0))) [12]
        proof
          assume ~coplanar {v1, v2, v3, w} [13];
          assume v3$3 = (real_of_num 0) [14];
          assume v2$3 = (real_of_num 0) [15];
          assume v1$3 = (real_of_num 0) [16];
          w$3 = (real_of_num 0) ==> F [17]
          proof
            assume w$3 = (real_of_num 0) [18];
            !u v w'.
                ~collinear {u, v, w'} /\
                {z | z$3 = (real_of_num 0)} = affine hull {u, v, w'}
                ==> {v1, v2, v3, w} SUBSET affine hull {u, v, w'} [19]
            proof
              let u v w' be real^3;
              {v1, v2, v3, w} SUBSET {z | z$3 = (real_of_num 0)} [20]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [INSERT_SUBSET; EMPTY_SUBSET; IN_ELIM_THM]),11,10,9,8,7,6,16,15,14,18;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) SUBST1_TAC SYM) CONJUNCT2)),11,10,9,8,7,6,16,15,14,18,20;
            (?(u :real^3) v w.
                 ~collinear {(u :real^3), v, w} /\
                 {z | z$3 = (real_of_num 0)} =
                 affine hull {(u :real^3), v, w})
            ==> (?(u :real^3) v w'.
                     {v1, v2, v3, w} SUBSET
                     affine hull {(u :real^3), v, w'}) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_EXISTS) GEN_TAC)),11,10,9,8,7,6,16,15,14,18,19;
            ?u v w'. {v1, v2, v3, w} SUBSET affine hull {u, v, w'} [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [plane]))),4,11,10,9,8,7,6,16,15,14,18,21;
            ~coplanar {v1, v2, v3, w} ==> F [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [coplanar]),4,11,10,9,8,7,6,16,15,14,18,22;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~coplanar{v1:real^3,v2,v3,w}")),4,11,10,9,8,7,6,16,15,14,13,18,23;
          ~(w$3 = (real_of_num 0)) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,11,10,9,8,7,6,16,15,14,13,17;
          ~(w$3 = (real_of_num 0))
          ==> (?n.
                   vector_norm n = (real_of_num 1) /\
                   (!x.
                        (x IN aff_ge {v1, v2, v3} {w}) =
                        (?xx h.
                             xx IN affine hull {v1, v2, v3} /\
                             real_le (real_of_num 0) h /\
                             vector_sub x xx = h % n)) /\
                   (!x y.
                        x IN affine hull {v1, v2, v3} /\
                        y IN affine hull {v1, v2, v3}
                        ==> n dot vector_sub x y = (real_of_num 0))) [25]
          proof
            assume ~(w$3 = (real_of_num 0)) [26];
            {v1, v2, v3} SUBSET {z | z$3 = (real_of_num 0)} [27]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,11,10,9,8,7,6,16,15,14,13,26;
            (dim :(real^3->bool)->num) {v1, v2, v3} <=
            (dim :(real^3->bool)->num) {z | z$3 = (real_of_num 0)} [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIM_SUBSET),4,11,10,9,8,7,6,16,15,14,13,26,27;
            CARD {v1, v2, v3} <= 2 ==> F [29]
            proof
              assume CARD {v1, v2, v3} <= 2 [30];
              FINITE {v1, v2, v3} /\ CARD {v1, v2, v3} <= 2 [31]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [FINITE_INSERT; FINITE_RULES]),4,11,10,9,8,7,6,16,15,14,13,26,30;
              collinear {v1, v2, v3} [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COLLINEAR_SMALL),4,11,10,9,8,7,6,16,15,14,13,26,30,31;
              ~collinear {v1, v2, v3} ==> F [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),4,11,10,9,8,7,6,16,15,14,13,26,30,32;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP NOT_COPLANAR_NOT_COLLINEAR))),4,11,10,9,8,7,6,16,15,14,13,26,30,33;
            ~(CARD {v1, v2, v3} <= 2) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,11,10,9,8,7,6,16,15,14,13,26,29;
            2 < CARD {v1, v2, v3} [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM NOT_LE]),4,11,10,9,8,7,6,16,15,14,13,26,34;
            (dim :(real^3->bool)->num) {z | z$3 = (real_of_num 0)} <
            CARD {v1, v2, v3} [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [DIM_SPECIAL_HYPERPLANE; DIMINDEX_3; ARITH]),4,11,10,9,8,7,6,16,15,14,13,26,35;
            (dim :(real^3->bool)->num) {v1, v2, v3} <=
            (dim :(real^3->bool)->num) {z | z$3 = (real_of_num 0)} /\
            (dim :(real^3->bool)->num) {z | z$3 = (real_of_num 0)} <
            CARD {v1, v2, v3} [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,11,10,9,8,7,6,16,15,14,13,26,28,36;
            ?n. dim {v1, v2, v3} <= n /\ n < CARD {v1, v2, v3} [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "dim {z:real^3 | z$3 = &0}")),4,11,10,9,8,7,6,16,15,14,13,26,37;
            dim {v1, v2, v3} < CARD {v1, v2, v3} [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LET_TRANS),4,11,10,9,8,7,6,16,15,14,13,26,38;
            CARD {v1, v2, v3} > dim {v1, v2, v3} [40]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GT]),4,11,10,9,8,7,6,16,15,14,13,26,39;
            FINITE {v1, v2, v3}
            ==> CARD {v1, v2, v3} > dim {v1, v2, v3} [41]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),4,11,10,9,8,7,6,16,15,14,13,26,40;
            affine_dependent {v1, v2, v3} \/
            vec 0 IN affine hull {v1, v2, v3}
            ==> vec 0 IN affine hull {v1, v2, v3} [42]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [AFFINE_DEPENDENT_IMP_COLLINEAR_3; NOT_COPLANAR_NOT_COLLINEAR]),4,11,10,9,8,7,6,16,15,14,13,26;
            dependent {v1, v2, v3}
            ==> vec 0 IN affine hull {v1, v2, v3} [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DEPENDENT_AFFINE_DEPENDENT_CASES]),4,11,10,9,8,7,6,16,15,14,13,26,42;
            ((FINITE {v1, v2, v3}
              ==> CARD {v1, v2, v3} > dim {v1, v2, v3})
             ==> dependent {v1, v2, v3})
            ==> vec 0 IN affine hull {v1, v2, v3} [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,11,10,9,8,7,6,16,15,14,13,26,41,43;
            vec 0 IN affine hull {v1, v2, v3} [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "{v1:real^3,v2,v3}") DEPENDENT_BIGGERSET_GENERAL)),4,11,10,9,8,7,6,16,15,14,13,26,44;
            vec 0 IN affine hull {v1, v2, v3}
            ==> (?n.
                     vector_norm n = (real_of_num 1) /\
                     (!x.
                          (x IN aff_ge {v1, v2, v3} {w}) =
                          (?xx h.
                               xx IN affine hull {v1, v2, v3} /\
                               real_le (real_of_num 0) h /\
                               vector_sub x xx = h % n)) /\
                     (!x y.
                          x IN affine hull {v1, v2, v3} /\
                          y IN affine hull {v1, v2, v3}
                          ==> n dot vector_sub x y = (real_of_num 0))) [46]
            proof
              assume vec 0 IN affine hull {v1, v2, v3} [47];
              !x.
                  x IN {v1, v2, v3}
                  ==> x IN {z | z$3 = (real_of_num 0)} [48]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [FORALL_IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM]),4,11,10,9,8,7,6,16,15,14,13,26,47;
              (!x.
                   x IN {v1, v2, v3}
                   ==> x IN {z | z$3 = (real_of_num 0)}) /\
              (subspace :(real^3->bool)->bool)
              {z | z$3 = (real_of_num 0)} [49]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [SUBSPACE_SPECIAL_HYPERPLANE; DIMINDEX_3; ARITH]),4,11,10,9,8,7,6,16,15,14,13,26,47,48;
              (!x.
                   x IN {v1, v2, v3}
                   ==> x IN (\x. x IN {z | z$3 = (real_of_num 0)})) /\
              (subspace :(real^3->bool)->bool)
              (\x. x IN {z | z$3 = (real_of_num 0)}) [50]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "(\\x. x IN s) = s")]),4,11,10,9,8,7,6,16,15,14,13,26,47,49;
              !x.
                  x IN span {v1, v2, v3}
                  ==> x IN {z | z$3 = (real_of_num 0)} [51]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SPAN_INDUCT),4,11,10,9,8,7,6,16,15,14,13,26,47,50;
              span {v1, v2, v3} SUBSET {z | z$3 = (real_of_num 0)} [52]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET]),4,11,10,9,8,7,6,16,15,14,13,26,47,51;
              vector_sub v2 v1 IN span {v1, v2, v3} /\
              vector_sub v3 v1 IN span {v1, v2, v3} [53]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [SPAN_SUB; SPAN_INC; IN_INSERT; SUBSET]),4,11,10,9,8,7,6,16,15,14,13,26,47;
              {vector_sub x v1 | x IN {v2, v3}} SUBSET
              span {v1, v2, v3} [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; FORALL_IN_GSPEC; FORALL_IN_INSERT; NOT_IN_EMPTY]),4,11,10,9,8,7,6,16,15,14,13,26,47,53;
              span {vector_sub x v1 | x IN {v2, v3}} SUBSET
              span (span {v1, v2, v3}) [55]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SPAN_MONO),4,11,10,9,8,7,6,16,15,14,13,26,47,54;
              span {vector_sub x v1 | x IN {v2, v3}} SUBSET
              span {v1, v2, v3} [56]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM SPAN_SPAN]),4,11,10,9,8,7,6,16,15,14,13,26,47,55;
              vector_sub v2 v1$3 = (real_of_num 0) /\
              vector_sub v3 v1$3 = (real_of_num 0) [57]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [VECTOR_SUB_COMPONENT; DIMINDEX_3; ARITH; REAL_SUB_REFL]),4,11,10,9,8,7,6,16,15,14,13,26,47;
              {vector_sub x v1 | x IN {v2, v3}} SUBSET
              {z | z$3 = (real_of_num 0)} [58]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM; FORALL_IN_INSERT; NOT_IN_EMPTY]),4,11,10,9,8,7,6,16,15,14,13,26,47,57;
              ~affine_dependent {v1, v2, v3} [59]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [AFFINE_DEPENDENT_IMP_COLLINEAR_3; NOT_COPLANAR_NOT_COLLINEAR]),4,11,10,9,8,7,6,16,15,14,13,26,47;
              (~(v1 IN {v2, v3}) ==> affine_dependent {v1, v2, v3})
              ==> F [60]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]),4,11,10,9,8,7,6,16,15,14,13,26,47,59;
              ~dependent {vector_sub x v1 | x IN {v2, v3}} [61]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP (REWRITE_RULE [IMP_CONJ] DEPENDENT_IMP_AFFINE_DEPENDENT)))),4,11,10,9,8,7,6,16,15,14,13,26,47,60;
              independent {vector_sub x v1 | x IN {v2, v3}} [62]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [independent]),4,11,10,9,8,7,6,16,15,14,13,26,47,61;
              2 <= CARD {v2, v3} [63]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [CARD_CLAUSES; FINITE_INSERT; FINITE_RULES; IN_INSERT; NOT_IN_EMPTY; ARITH]),4,11,10,9,8,7,6,16,15,14,13,26,47;
              2 <= CARD (IMAGE (\x. vector_sub x v1) {v2, v3}) [64]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [CARD_IMAGE_INJ;
  FINITE_INSERT;
  FINITE_RULES;
  VECTOR_ARITH (parse_term "x - a:real^N = y - a <=> x = y")]),4,11,10,9,8,7,6,16,15,14,13,26,47,63;
              2 <= CARD {vector_sub x v1 | x IN {v2, v3}} [65]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SIMPLE_IMAGE]),4,11,10,9,8,7,6,16,15,14,13,26,47,64;
              (dim :(real^3->bool)->num) {z | z$3 = (real_of_num 0)} <=
              CARD {vector_sub x v1 | x IN {v2, v3}} [66]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [DIM_SPECIAL_HYPERPLANE; DIMINDEX_3; ARITH]),4,11,10,9,8,7,6,16,15,14,13,26,47,65;
              {vector_sub x v1 | x IN {v2, v3}} SUBSET
              {(z :real^3) | (z :real^3)$3 = (real_of_num 0)} /\
              independent {vector_sub x v1 | x IN {v2, v3}} /\
              dim {(z :real^3) | (z :real^3)$3 = (real_of_num 0)} <=
              CARD {vector_sub x v1 | x IN {v2, v3}} [67]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),4,11,10,9,8,7,6,16,15,14,13,26,47,58,62,66;
              {z | z$3 = (real_of_num 0)} SUBSET
              span {vector_sub x v1 | x IN {v2, v3}} [68]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_GE_DIM_INDEPENDENT),4,11,10,9,8,7,6,16,15,14,13,26,47,67;
              span {vector_sub x v1 | x IN {v2, v3}} SUBSET
              span {v1, v2, v3} /\
              {z | z$3 = (real_of_num 0)} SUBSET
              span {vector_sub x v1 | x IN {v2, v3}} [69]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,11,10,9,8,7,6,16,15,14,13,26,47,56,68;
              span {v1, v2, v3} SUBSET {z | z$3 = (real_of_num 0)} /\
              span {vector_sub x v1 | x IN {v2, v3}} SUBSET
              span {v1, v2, v3} /\
              {z | z$3 = (real_of_num 0)} SUBSET
              span {vector_sub x v1 | x IN {v2, v3}} [70]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,11,10,9,8,7,6,16,15,14,13,26,47,52,69;
              ?s.
                  span {v1, v2, v3} SUBSET {z | z$3 = (real_of_num 0)} /\
                  s SUBSET span {v1, v2, v3} /\
                  {z | z$3 = (real_of_num 0)} SUBSET s [71]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "span {x - v1:real^3 | x IN {v2,v3}}")),4,11,10,9,8,7,6,16,15,14,13,26,47,70;
              span {v1, v2, v3} = {z | z$3 = (real_of_num 0)} [72]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term "!s. t SUBSET u /\\ s SUBSET t /\\ u SUBSET s ==> t = u"))),4,11,10,9,8,7,6,16,15,14,13,26,47,71;
              affine hull {v1, v2, v3} = {z | z$3 = (real_of_num 0)} [73]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [AFFINE_HULL_EQ_SPAN]),4,11,10,9,8,7,6,16,15,14,13,26,47,72;
              affine hull {v1, v2, v3} = {z | z$3 = (real_of_num 0)}
              ==> (?n.
                       vector_norm n = (real_of_num 1) /\
                       (!x.
                            (x IN aff_ge {v1, v2, v3} {w}) =
                            (?xx h.
                                 xx IN affine hull {v1, v2, v3} /\
                                 real_le (real_of_num 0) h /\
                                 vector_sub x xx = h % n)) /\
                       (!x y.
                            x IN affine hull {v1, v2, v3} /\
                            y IN affine hull {v1, v2, v3}
                            ==> n dot vector_sub x y = (real_of_num 0))) [74]
              proof
                assume affine hull {v1, v2, v3} =
                       {z | z$3 = (real_of_num 0)} [75];
                real_lt (real_of_num 0) (w$3)
                ==> (?n.
                         vector_norm n = (real_of_num 1) /\
                         (!x.
                              (x IN aff_ge {v1, v2, v3} {w}) =
                              (?xx h.
                                   xx IN affine hull {v1, v2, v3} /\
                                   real_le (real_of_num 0) h /\
                                   vector_sub x xx = h % n)) /\
                         (!x y.
                              x IN affine hull {v1, v2, v3} /\
                              y IN affine hull {v1, v2, v3}
                              ==> n dot vector_sub x y =
                                  (real_of_num 0))) [76]
                proof
                  assume real_lt (real_of_num 0) (w$3) [77];
                  !x.
                      (x IN aff_ge {v1, v2, v3} {w}) =
                      (?xx h.
                           xx$3 = (real_of_num 0) /\
                           real_le (real_of_num 0) h /\
                           vector_sub x xx = h % basis 3) [78]
                  proof
                    let x be real^3;
                    !a b c h.
                        real_le (real_of_num 0) h /\
                        real_add a (real_add b (real_add c h)) =
                        (real_of_num 1) /\
                        x =
                        vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3) (h % w)))
                        ==> (?xx h.
                                 xx$3 = (real_of_num 0) /\
                                 real_le (real_of_num 0) h /\
                                 x = vector_add xx (h % basis 3)) [79]
                    proof
                      let a b c h be real;
                      x =
                      vector_add (a % v1)
                      (vector_add (b % v2)
                      (vector_add (c % v3) (h % w)))
                      ==> real_add a (real_add b (real_add c h)) =
                          (real_of_num 1)
                      ==> real_le (real_of_num 0) h
                      ==> (?xx h.
                               xx$3 = (real_of_num 0) /\
                               real_le (real_of_num 0) h /\
                               x = vector_add xx (h % basis 3)) [80]
                      proof
                        assume x =
                               vector_add (a % v1)
                               (vector_add (b % v2)
                               (vector_add (c % v3) (h % w))) [81];
                        assume real_add a (real_add b (real_add c h)) =
                               (real_of_num 1) [82];
                        assume real_le (real_of_num 0) h [83];
                        (if 1 IN {2, 3}
                         then if 2 IN {3}
                              then if 3 IN {}
                                   then (vec :num->real^3) 0
                                   else vector_add (w$3 % basis 3)
                                        ((vec :num->real^3) 0)
                              else vector_add (w$2 % basis 2)
                                   (if 3 IN {}
                                    then (vec :num->real^3) 0
                                    else vector_add (w$3 % basis 3)
                                         ((vec :num->real^3) 0))
                         else vector_add (w$1 % basis 1)
                              (if 2 IN {3}
                               then if 3 IN {}
                                    then (vec :num->real^3) 0
                                    else vector_add (w$3 % basis 3)
                                         ((vec :num->real^3) 0)
                               else vector_add (w$2 % basis 2)
                                    (if 3 IN {}
                                     then (vec :num->real^3) 0
                                     else vector_add (w$3 % basis 3)
                                          ((vec :num->real^3) 0)))) =
                        vector_add (w$1 % basis 1)
                        (vector_add (w$2 % basis 2) (w$3 % basis 3)) [84]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; ARITH_EQ; VECTOR_ADD_RID]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,83,82,81;
                        (vsum :(num->bool)->(num->real^3)->real^3)
                        {1, 2, 3}
                        (\i. w$i % basis i) =
                        vector_add (w$1 % basis 1)
                        (vector_add (w$2 % basis 2) (w$3 % basis 3)) [85]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [VSUM_CLAUSES; FINITE_INSERT; CONJUNCT1 FINITE_RULES]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,83,82,81,84;
                        (vsum :(num->bool)->(num->real^3)->real^3)
                        (1..3)
                        (\i. w$i % basis i) =
                        vector_add (w$1 % basis 1)
                        (vector_add (w$2 % basis 2) (w$3 % basis 3)) [86]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV NUMSEG_CONV)),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,83,82,81,85;
                        (vsum :(num->bool)->(num->real^3)->real^3)
                        (1..dimindex (:3))
                        (\i. w$i % basis i) =
                        vector_add (w$1 % basis 1)
                        (vector_add (w$2 % basis 2) (w$3 % basis 3)) [87]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DIMINDEX_3]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,83,82,81,86;
                        w =
                        vector_add (w$1 % basis 1)
                        (vector_add (w$2 % basis 2) (w$3 % basis 3)) [88]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM BASIS_EXPANSION]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,83,82,81,87;
                        vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3) (h % w))) =
                        vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3)
                        (h %
                         vector_add (w$1 % basis 1)
                         (vector_add (w$2 % basis 2) (w$3 % basis 3))))) [89]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 4 AP_TERM_TAC),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,83,82,81,88;
                        vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3) (h % w))) =
                        vector_add
                        (vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3)
                        (h %
                         vector_add (w$1 % basis 1) (w$2 % basis 2)))))
                        (real_mul h (w$3) % basis 3) [90]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM VECTOR_MUL_ASSOC; GSYM VECTOR_ADD_LDISTRIB; GSYM VECTOR_ADD_ASSOC]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,83,82,81,89;
                        vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3)
                        (h %
                         vector_add (w$1 % basis 1) (w$2 % basis 2))))$
                        3 =
                        (real_of_num 0) /\
                        vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3) (h % w))) =
                        vector_add
                        (vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3)
                        (h %
                         vector_add (w$1 % basis 1) (w$2 % basis 2)))))
                        (real_mul h (w$3) % basis 3) [91] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  BASIS_COMPONENT;
  DIMINDEX_3;
  ARITH;
  REAL_MUL_RZERO;
  REAL_ADD_RID]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,83,82,81,90;
                        vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3)
                        (h %
                         vector_add (w$1 % basis 1) (w$2 % basis 2))))$
                        3 =
                        (real_of_num 0) /\
                        real_le (real_of_num 0) (real_mul h (w$3)) /\
                        x =
                        vector_add
                        (vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3)
                        (h %
                         vector_add (w$1 % basis 1) (w$2 % basis 2)))))
                        (real_mul h (w$3) % basis 3) [92]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_MUL; REAL_LT_IMP_LE]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,83,82,81,91;
                        ?h'.
                            vector_add (a % v1)
                            (vector_add (b % v2)
                            (vector_add (c % v3)
                            (h %
                             vector_add (w$1 % basis 1) (w$2 % basis 2))))$
                            3 =
                            (real_of_num 0) /\
                            real_le (real_of_num 0) h' /\
                            x =
                            vector_add
                            (vector_add (a % v1)
                            (vector_add (b % v2)
                            (vector_add (c % v3)
                            (h %
                             vector_add (w$1 % basis 1) (w$2 % basis 2)))))
                            (h' % basis 3) [93]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "h * (w:real^3)$3")),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,83,82,81,92;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "a % v1 + b % v2 + c % v3 +\n                h % ((w:real^3)$1 % basis 1 + w$2 % basis 2):real^3")),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,83,82,81,93;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,80;
                    !v v' v'' v'''.
                        real_le (real_of_num 0) v''' /\
                        real_add v (real_add v' (real_add v'' v''')) =
                        (real_of_num 1) /\
                        x =
                        vector_add (v % v1)
                        (vector_add (v' % v2)
                        (vector_add (v'' % v3) (v''' % w)))
                        ==> (?xx h.
                                 xx$3 = (real_of_num 0) /\
                                 real_le (real_of_num 0) h /\
                                 x = vector_add xx (h % basis 3)) [94] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "a:real";
  parse_term "b:real";
  parse_term "c:real";
  parse_term "h:real"]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,79;
                    (?v v' v'' v'''.
                         real_le (real_of_num 0) v''' /\
                         real_add v (real_add v' (real_add v'' v''')) =
                         (real_of_num 1) /\
                         x =
                         vector_add (v % v1)
                         (vector_add (v' % v2)
                         (vector_add (v'' % v3) (v''' % w))))
                    ==> (?xx h.
                             xx$3 = (real_of_num 0) /\
                             real_le (real_of_num 0) h /\
                             x = vector_add xx (h % basis 3)) [95]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,94;
                    !y h.
                        y$3 = (real_of_num 0) /\
                        real_le (real_of_num 0) h /\
                        x = vector_add y (h % basis 3)
                        ==> (?v v' v'' v'''.
                                 real_le (real_of_num 0) v''' /\
                                 real_add v
                                 (real_add v' (real_add v'' v''')) =
                                 (real_of_num 1) /\
                                 x =
                                 vector_add (v % v1)
                                 (vector_add (v' % v2)
                                 (vector_add (v'' % v3) (v''' % w)))) [96]
                    proof
                      let y be real^3;
                      let h be real;
                      x = vector_add y (h % basis 3)
                      ==> real_le (real_of_num 0) h
                      ==> y$3 = (real_of_num 0)
                      ==> (?v v' v'' v'''.
                               real_le (real_of_num 0) v''' /\
                               real_add v
                               (real_add v' (real_add v'' v''')) =
                               (real_of_num 1) /\
                               x =
                               vector_add (v % v1)
                               (vector_add (v' % v2)
                               (vector_add (v'' % v3) (v''' % w)))) [97]
                      proof
                        assume x = vector_add y (h % basis 3) [98];
                        assume real_le (real_of_num 0) h [99];
                        assume y$3 = (real_of_num 0) [100];
                        real_sub (real_of_num 0)
                        (real_mul (real_div h (w$3))
                        (real_add (real_mul (w$1) (real_of_num 0))
                        (real_mul (w$2) (real_of_num 0)))) =
                        (real_of_num 0) [101]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98;
                        vector_sub y
                        (real_div h (w$3) %
                         vector_add (w$1 % basis 1) (w$2 % basis 2)) IN
                        affine hull {v1, v2, v3} [102] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [IN_ELIM_THM;
  VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VECTOR_SUB_COMPONENT;
  BASIS_COMPONENT;
  ARITH;
  DIMINDEX_3]),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,101;
                        !a b c.
                            real_add a (real_add b c) = (real_of_num 1) /\
                            y =
                            vector_add
                            (real_div h (w$3) %
                             vector_add (w$1 % basis 1) (w$2 % basis 2))
                            (vector_add (a % v1)
                            (vector_add (b % v2) (c % v3)))
                            ==> (!v v' v''.
                                     real_add v (real_add v' v'') =
                                     (real_of_num 1) /\
                                     vec 0 =
                                     vector_add (v % v1)
                                     (vector_add (v' % v2) (v'' % v3))
                                     ==> (?v v' v'' v'''.
                                              real_le (real_of_num 0)
                                              v''' /\
                                              real_add v
                                              (real_add v'
                                              (real_add v'' v''')) =
                                              (real_of_num 1) /\
                                              x =
                                              vector_add (v % v1)
                                              (vector_add (v' % v2)
                                              (vector_add (v'' % v3)
                                              (v''' % w))))) [103]
                        proof
                          let a b c be real;
                          y =
                          vector_add
                          (real_div h (w$3) %
                           vector_add (w$1 % basis 1) (w$2 % basis 2))
                          (vector_add (a % v1)
                          (vector_add (b % v2) (c % v3)))
                          ==> real_add a (real_add b c) =
                              (real_of_num 1)
                          ==> (!v v' v''.
                                   real_add v (real_add v' v'') =
                                   (real_of_num 1) /\
                                   vec 0 =
                                   vector_add (v % v1)
                                   (vector_add (v' % v2) (v'' % v3))
                                   ==> (?v v' v'' v'''.
                                            real_le (real_of_num 0)
                                            v''' /\
                                            real_add v
                                            (real_add v'
                                            (real_add v'' v''')) =
                                            (real_of_num 1) /\
                                            x =
                                            vector_add (v % v1)
                                            (vector_add (v' % v2)
                                            (vector_add (v'' % v3)
                                            (v''' % w))))) [104]
                          proof
                            assume y =
                                   vector_add
                                   (real_div h (w$3) %
                                    vector_add (w$1 % basis 1)
                                    (w$2 % basis 2))
                                   (vector_add (a % v1)
                                   (vector_add (b % v2) (c % v3))) [105];
                            assume real_add a (real_add b c) =
                                   (real_of_num 1) [106];
                            !a' b' c'.
                                real_add a' (real_add b' c') =
                                (real_of_num 1) /\
                                vec 0 =
                                vector_add (a' % v1)
                                (vector_add (b' % v2) (c' % v3))
                                ==> (?v v' v'' v'''.
                                         real_le (real_of_num 0) v''' /\
                                         real_add v
                                         (real_add v'
                                         (real_add v'' v''')) =
                                         (real_of_num 1) /\
                                         x =
                                         vector_add (v % v1)
                                         (vector_add (v' % v2)
                                         (vector_add (v'' % v3)
                                         (v''' % w)))) [107]
                            proof
                              let a' b' c' be real;
                              vector_add (a' % v1)
                              (vector_add (b' % v2) (c' % v3)) =
                              vec 0
                              ==> real_add a' (real_add b' c') =
                                  (real_of_num 1)
                              ==> (?v v' v'' v'''.
                                       real_le (real_of_num 0) v''' /\
                                       real_add v
                                       (real_add v'
                                       (real_add v'' v''')) =
                                       (real_of_num 1) /\
                                       x =
                                       vector_add (v % v1)
                                       (vector_add (v' % v2)
                                       (vector_add (v'' % v3)
                                       (v''' % w)))) [108]
                              proof
                                assume vector_add (a' % v1)
                                       (vector_add (b' % v2) (c' % v3)) =
                                       vec 0 [109];
                                assume real_add a' (real_add b' c') =
                                       (real_of_num 1) [110];
                                real_add
                                (real_add a
                                (real_add b
                                (real_add c (real_div h (w$3)))))
                                (real_mul
                                 (real_sub (real_of_num 1)
                                 (real_add a
                                 (real_add b
                                 (real_add c (real_div h (w$3))))))
                                (real_of_num 1)) =
                                (real_of_num 1) [111]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,106,105,110,109;
                                (vector_add :real^3->real^3->real^3)
                                (real_div h (w$3) % w$1 % basis 1)
                                ((vector_add :real^3->real^3->real^3)
                                 (real_div h (w$3) % w$2 % basis 2)
                                (h % basis 3)) =
                                (vector_add :real^3->real^3->real^3)
                                (real_div h (w$3) % w$1 % basis 1)
                                ((vector_add :real^3->real^3->real^3)
                                 (real_div h (w$3) % w$2 % basis 2)
                                (real_div h (w$3) % w$3 % basis 3)) [112]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [VECTOR_MUL_ASSOC; REAL_DIV_RMUL; REAL_LT_IMP_NZ]),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,106,105,110,109;
                                (vector_add :real^3->real^3->real^3)
                                (real_div h (w$3) %
                                 (vector_add :real^3->real^3->real^3)
                                 (w$1 % basis 1)
                                 (w$2 % basis 2))
                                (h % basis 3) =
                                real_div h (w$3) %
                                (vector_add :real^3->real^3->real^3)
                                (w$1 % basis 1)
                                ((vector_add :real^3->real^3->real^3)
                                 (w$2 % basis 2)
                                (w$3 % basis 3)) [113]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_ADD_LDISTRIB; GSYM VECTOR_ADD_ASSOC]),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,106,105,110,109,112;
                                (vector_add :real^3->real^3->real^3)
                                (real_div h (w$3) %
                                 (vector_add :real^3->real^3->real^3)
                                 (w$1 % basis 1)
                                 (w$2 % basis 2))
                                (h % basis 3) =
                                real_div h (w$3) %
                                (if 1 IN {2, 3}
                                 then if 2 IN {3}
                                      then if 3 IN {}
                                           then vec 0
                                           else (vector_add :real^3->real^3->real^3)
                                                (w$3 % basis 3)
                                                (vec 0)
                                      else (vector_add :real^3->real^3->real^3)
                                           (w$2 % basis 2)
                                           (if 3 IN {}
                                            then vec 0
                                            else (vector_add :real^3->real^3->real^3)
                                                 (w$3 % basis 3)
                                                 (vec 0))
                                 else (vector_add :real^3->real^3->real^3)
                                      (w$1 % basis 1)
                                      (if 2 IN {3}
                                       then if 3 IN {}
                                            then vec 0
                                            else (vector_add :real^3->real^3->real^3)
                                                 (w$3 % basis 3)
                                                 (vec 0)
                                       else (vector_add :real^3->real^3->real^3)
                                            (w$2 % basis 2)
                                            (if 3 IN {}
                                             then vec 0
                                             else (vector_add :real^3->real^3->real^3)
                                                  (w$3 % basis 3)
                                                  (vec 0)))) [114]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; ARITH_EQ; VECTOR_ADD_RID]),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,106,105,110,109,113;
                                (vector_add :real^3->real^3->real^3)
                                (real_div h (w$3) %
                                 (vector_add :real^3->real^3->real^3)
                                 (w$1 % basis 1)
                                 (w$2 % basis 2))
                                (h % basis 3) =
                                real_div h (w$3) %
                                vsum {1, 2, 3} (\i. w$i % basis i) [115]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [VSUM_CLAUSES; FINITE_INSERT; CONJUNCT1 FINITE_RULES]),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,106,105,110,109,114;
                                (vector_add :real^3->real^3->real^3)
                                (real_div h (w$3) %
                                 (vector_add :real^3->real^3->real^3)
                                 (w$1 % basis 1)
                                 (w$2 % basis 2))
                                (h % basis 3) =
                                real_div h (w$3) %
                                vsum (1..3) (\i. w$i % basis i) [116]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV NUMSEG_CONV)),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,106,105,110,109,115;
                                (vector_add :real^3->real^3->real^3)
                                (real_div h (w$3) %
                                 (vector_add :real^3->real^3->real^3)
                                 (w$1 % basis 1)
                                 (w$2 % basis 2))
                                (h % basis 3) =
                                real_div h (w$3) %
                                vsum (1..dimindex (:3))
                                (\i. w$i % basis i) [117]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DIMINDEX_3]),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,106,105,110,109,116;
                                vector_add
                                (real_div h (w$3) %
                                 vector_add (w$1 % basis 1)
                                 (w$2 % basis 2))
                                (h % basis 3) =
                                real_div h (w$3) % w [118]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM BASIS_EXPANSION]),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,106,105,110,109,117;
                                vector_add
                                (vector_add
                                 (real_div h (w$3) %
                                  vector_add (w$1 % basis 1)
                                  (w$2 % basis 2))
                                (vector_add (a % v1)
                                (vector_add (b % v2) (c % v3))))
                                (h % basis 3) =
                                vector_add
                                (vector_add (a % v1)
                                (vector_add (b % v2) (c % v3)))
                                (real_div h (w$3) % w) [119]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH (parse_term "(x + a) + y:real^3 = a + z <=> x + y = z")]),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,106,105,110,109,118;
                                vector_add
                                (vector_add
                                 (real_div h (w$3) %
                                  vector_add (w$1 % basis 1)
                                  (w$2 % basis 2))
                                (vector_add (a % v1)
                                (vector_add (b % v2) (c % v3))))
                                (h % basis 3) =
                                vector_add
                                (vector_add (a % v1)
                                (vector_add (b % v2) (c % v3)))
                                (vector_add
                                 (real_sub (real_of_num 1)
                                  (real_add a
                                  (real_add b
                                  (real_add c (real_div h (w$3))))) %
                                  vector_add (a' % v1)
                                  (vector_add (b' % v2) (c' % v3)))
                                (real_div h (w$3) % w)) [120]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_MUL_RZERO; VECTOR_ADD_LID]),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,106,105,110,109,119;
                                vector_add
                                (vector_add
                                 (real_div h (w$3) %
                                  vector_add (w$1 % basis 1)
                                  (w$2 % basis 2))
                                (vector_add (a % v1)
                                (vector_add (b % v2) (c % v3))))
                                (h % basis 3) =
                                vector_add
                                (real_add a
                                 (real_mul
                                  (real_sub (real_of_num 1)
                                  (real_add a
                                  (real_add b
                                  (real_add c (real_div h (w$3))))))
                                 a') %
                                 v1)
                                (vector_add
                                 (real_add b
                                  (real_mul
                                   (real_sub (real_of_num 1)
                                   (real_add a
                                   (real_add b
                                   (real_add c (real_div h (w$3))))))
                                  b') %
                                  v2)
                                (vector_add
                                 (real_add c
                                  (real_mul
                                   (real_sub (real_of_num 1)
                                   (real_add a
                                   (real_add b
                                   (real_add c (real_div h (w$3))))))
                                  c') %
                                  v3)
                                (real_div h (w$3) % w))) [121]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH
     (parse_term
        "(a + x * a') % v1 + (b + x * b') % v2 + (c + x * c') % v3 + h:real^N =\n      (a % v1 + b % v2 + c % v3) + x % (a' % v1 + b' % v2 + c' % v3) + h")]),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,106,105,110,109,120;
                                real_add
                                (real_add a
                                (real_add b
                                (real_add c (real_div h (w$3)))))
                                (real_mul
                                 (real_sub (real_of_num 1)
                                 (real_add a
                                 (real_add b
                                 (real_add c (real_div h (w$3))))))
                                (real_of_num 1)) =
                                (real_of_num 1) /\
                                vector_add
                                (vector_add
                                 (real_div h (w$3) %
                                  vector_add (w$1 % basis 1)
                                  (w$2 % basis 2))
                                (vector_add (a % v1)
                                (vector_add (b % v2) (c % v3))))
                                (h % basis 3) =
                                vector_add
                                (real_add a
                                 (real_mul
                                  (real_sub (real_of_num 1)
                                  (real_add a
                                  (real_add b
                                  (real_add c (real_div h (w$3))))))
                                 a') %
                                 v1)
                                (vector_add
                                 (real_add b
                                  (real_mul
                                   (real_sub (real_of_num 1)
                                   (real_add a
                                   (real_add b
                                   (real_add c (real_div h (w$3))))))
                                  b') %
                                  v2)
                                (vector_add
                                 (real_add c
                                  (real_mul
                                   (real_sub (real_of_num 1)
                                   (real_add a
                                   (real_add b
                                   (real_add c (real_div h (w$3))))))
                                  c') %
                                  v3)
                                (real_div h (w$3) % w))) [122]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,106,105,110,109,111,121;
                                real_le (real_of_num 0)
                                (real_div h (w$3)) /\
                                real_add
                                (real_add a
                                (real_add b
                                (real_add c (real_div h (w$3)))))
                                (real_mul
                                 (real_sub (real_of_num 1)
                                 (real_add a
                                 (real_add b
                                 (real_add c (real_div h (w$3))))))
                                (real_of_num 1)) =
                                (real_of_num 1) /\
                                vector_add
                                (vector_add
                                 (real_div h (w$3) %
                                  vector_add (w$1 % basis 1)
                                  (w$2 % basis 2))
                                (vector_add (a % v1)
                                (vector_add (b % v2) (c % v3))))
                                (h % basis 3) =
                                vector_add
                                (real_add a
                                 (real_mul
                                  (real_sub (real_of_num 1)
                                  (real_add a
                                  (real_add b
                                  (real_add c (real_div h (w$3))))))
                                 a') %
                                 v1)
                                (vector_add
                                 (real_add b
                                  (real_mul
                                   (real_sub (real_of_num 1)
                                   (real_add a
                                   (real_add b
                                   (real_add c (real_div h (w$3))))))
                                  b') %
                                  v2)
                                (vector_add
                                 (real_add c
                                  (real_mul
                                   (real_sub (real_of_num 1)
                                   (real_add a
                                   (real_add b
                                   (real_add c (real_div h (w$3))))))
                                  c') %
                                  v3)
                                (real_div h (w$3) % w))) [123]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_DIV; REAL_LT_IMP_LE]),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,106,105,110,109,122;
                                real_le (real_of_num 0)
                                (real_div h (w$3)) /\
                                real_add
                                (real_add a
                                (real_mul
                                 (real_sub (real_of_num 1)
                                 (real_add a
                                 (real_add b
                                 (real_add c (real_div h (w$3))))))
                                a'))
                                (real_add
                                 (real_add b
                                 (real_mul
                                  (real_sub (real_of_num 1)
                                  (real_add a
                                  (real_add b
                                  (real_add c (real_div h (w$3))))))
                                 b'))
                                (real_add
                                 (real_add c
                                 (real_mul
                                  (real_sub (real_of_num 1)
                                  (real_add a
                                  (real_add b
                                  (real_add c (real_div h (w$3))))))
                                 c'))
                                (real_div h (w$3)))) =
                                (real_of_num 1) /\
                                x =
                                vector_add
                                (real_add a
                                 (real_mul
                                  (real_sub (real_of_num 1)
                                  (real_add a
                                  (real_add b
                                  (real_add c (real_div h (w$3))))))
                                 a') %
                                 v1)
                                (vector_add
                                 (real_add b
                                  (real_mul
                                   (real_sub (real_of_num 1)
                                   (real_add a
                                   (real_add b
                                   (real_add c (real_div h (w$3))))))
                                  b') %
                                  v2)
                                (vector_add
                                 (real_add c
                                  (real_mul
                                   (real_sub (real_of_num 1)
                                   (real_add a
                                   (real_add b
                                   (real_add c (real_div h (w$3))))))
                                  c') %
                                  v3)
                                (real_div h (w$3) % w))) [124]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(a + x * a') + (b + x * b') + (c + x * c') + h:real =\n      (a + b + c + h) + x * (a' + b' + c')")]),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,106,105,110,109,123;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "a + (&1 - (a + b + c + h / (w:real^3)$3)) * a'";
  parse_term "b + (&1 - (a + b + c + h / (w:real^3)$3)) * b'";
  parse_term "c + (&1 - (a + b + c + h / (w:real^3)$3)) * c'";
  parse_term "h / (w:real^3)$3"]),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,106,105,110,109,124;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ((o) ASSUME_TAC SYM))),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,106,105,108;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "a':real"; parse_term "b':real"; parse_term "c':real"]),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,106,105,107;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,104;
                        !v v' v''.
                            real_add v (real_add v' v'') =
                            (real_of_num 1) /\
                            y =
                            vector_add
                            (real_div h (w$3) %
                             vector_add (w$1 % basis 1) (w$2 % basis 2))
                            (vector_add (v % v1)
                            (vector_add (v' % v2) (v'' % v3)))
                            ==> (!v v' v''.
                                     real_add v (real_add v' v'') =
                                     (real_of_num 1) /\
                                     vec 0 =
                                     vector_add (v % v1)
                                     (vector_add (v' % v2) (v'' % v3))
                                     ==> (?v v' v'' v'''.
                                              real_le (real_of_num 0)
                                              v''' /\
                                              real_add v
                                              (real_add v'
                                              (real_add v'' v''')) =
                                              (real_of_num 1) /\
                                              x =
                                              vector_add (v % v1)
                                              (vector_add (v' % v2)
                                              (vector_add (v'' % v3)
                                              (v''' % w))))) [125]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "a:real"; parse_term "b:real"; parse_term "c:real"]),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,103;
                        !v v' v''.
                            (real_of_num 1) =
                            real_add v (real_add v' v'') /\
                            y =
                            vector_add
                            (real_div h (w$3) %
                             vector_add (w$1 % basis 1) (w$2 % basis 2))
                            (vector_add (v % v1)
                            (vector_add (v' % v2) (v'' % v3)))
                            ==> (!v v' v''.
                                     (real_of_num 1) =
                                     real_add v (real_add v' v'') /\
                                     vec 0 =
                                     vector_add (v % v1)
                                     (vector_add (v' % v2) (v'' % v3))
                                     ==> (?v v' v'' v'''.
                                              real_le (real_of_num 0)
                                              v''' /\
                                              real_add v
                                              (real_add v'
                                              (real_add v'' v''')) =
                                              (real_of_num 1) /\
                                              x =
                                              vector_add (v % v1)
                                              (vector_add (v' % v2)
                                              (vector_add (v'' % v3)
                                              (v''' % w))))) [126]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "&1 = x + y <=> x + y = &1")]),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,125;
                        (?v v' v''.
                             (real_of_num 1) =
                             real_add v
                             (real_add v'
                             (real_add v'' (real_of_num 0))) /\
                             y =
                             vector_add
                             (real_div h (w$3) %
                              vector_add (w$1 % basis 1)
                              (w$2 % basis 2))
                             (vector_add (v % v1)
                             (vector_add (v' % v2)
                             (vector_add (v'' % v3) (vec 0)))))
                        ==> (?v v' v''.
                                 (real_of_num 1) =
                                 real_add v
                                 (real_add v'
                                 (real_add v'' (real_of_num 0))) /\
                                 vec 0 =
                                 vector_add (v % v1)
                                 (vector_add (v' % v2)
                                 (vector_add (v'' % v3) (vec 0))))
                        ==> (?v v' v'' v'''.
                                 real_le (real_of_num 0) v''' /\
                                 real_add v
                                 (real_add v' (real_add v'' v''')) =
                                 (real_of_num 1) /\
                                 x =
                                 vector_add (v % v1)
                                 (vector_add (v' % v2)
                                 (vector_add (v'' % v3) (v''' % w)))) [127]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_ADD_RID; REAL_ADD_RID; LEFT_IMP_EXISTS_THM]),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,126;
                        (?v v' v''.
                             (real_of_num 1) =
                             real_add v
                             (real_add v'
                             (real_add v'' (real_of_num 0))) /\
                             vector_sub
                             (vector_sub
                              (vector_sub
                               (vector_sub y
                               (real_div h (w$3) %
                                vector_add (w$1 % basis 1)
                                (w$2 % basis 2)))
                              (v % v1))
                             (v' % v2))
                             (v'' % v3) =
                             vec 0)
                        ==> (?v v' v''.
                                 (real_of_num 1) =
                                 real_add v
                                 (real_add v'
                                 (real_add v'' (real_of_num 0))) /\
                                 vector_sub
                                 (vector_sub
                                  (vector_sub (vec 0) (v % v1))
                                 (v' % v2))
                                 (v'' % v3) =
                                 vec 0)
                        ==> (?v v' v'' v'''.
                                 real_le (real_of_num 0) v''' /\
                                 real_add v
                                 (real_add v' (real_add v'' v''')) =
                                 (real_of_num 1) /\
                                 x =
                                 vector_add (v % v1)
                                 (vector_add (v' % v2)
                                 (vector_add (v'' % v3) (v''' % w)))) [128]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_ARITH (parse_term "x - y:real^3 = z <=> x = y + z")]),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,127;
                        (?v v' v''.
                             real_sub
                             (real_sub (real_sub (real_of_num 1) v) v')
                             v'' =
                             (real_of_num 0) /\
                             vector_sub
                             (vector_sub
                              (vector_sub
                               (vector_sub y
                               (real_div h (w$3) %
                                vector_add (w$1 % basis 1)
                                (w$2 % basis 2)))
                              (v % v1))
                             (v' % v2))
                             (v'' % v3) =
                             vec 0)
                        ==> (?v v' v''.
                                 real_sub
                                 (real_sub (real_sub (real_of_num 1) v)
                                 v')
                                 v'' =
                                 (real_of_num 0) /\
                                 vector_sub
                                 (vector_sub
                                  (vector_sub (vec 0) (v % v1))
                                 (v' % v2))
                                 (v'' % v3) =
                                 vec 0)
                        ==> (?v v' v'' v'''.
                                 real_le (real_of_num 0) v''' /\
                                 real_add v
                                 (real_add v' (real_add v'' v''')) =
                                 (real_of_num 1) /\
                                 x =
                                 vector_add (v % v1)
                                 (vector_add (v' % v2)
                                 (vector_add (v'' % v3) (v''' % w)))) [129]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "x - y:real = z <=> x = y + z")]),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,128;
                        vector_sub y
                        (real_div h (w$3) %
                         vector_add (w$1 % basis 1) (w$2 % basis 2)) IN
                        affine hull {v1, v2, v3}
                        ==> vec 0 IN affine hull {v1, v2, v3}
                        ==> (?v v' v'' v'''.
                                 real_le (real_of_num 0) v''' /\
                                 real_add v
                                 (real_add v' (real_add v'' v''')) =
                                 (real_of_num 1) /\
                                 x =
                                 vector_add (v % v1)
                                 (vector_add (v' % v2)
                                 (vector_add (v'' % v3) (v''' % w)))) [130] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [AFFINE_HULL_FINITE;
  FINITE_INSERT;
  CONJUNCT1 FINITE_RULES;
  AFFINE_HULL_FINITE_STEP;
  IN_ELIM_THM]),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,129;
                        vec 0 IN affine hull {v1, v2, v3}
                        ==> (?v v' v'' v'''.
                                 real_le (real_of_num 0) v''' /\
                                 real_add v
                                 (real_add v' (real_add v'' v''')) =
                                 (real_of_num 1) /\
                                 x =
                                 vector_add (v % v1)
                                 (vector_add (v' % v2)
                                 (vector_add (v'' % v3) (v''' % w)))) [131] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(y - h / (w:real^3)$3 % (w$1 % basis 1 + w$2 % basis 2))\n                  IN affine hull {v1:real^3,v2,v3}")
  MP_TAC),4,11,10,9,8,7,6,16,15,14,13,26,75,77,100,99,98,102,130;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(vec 0:real^3) IN affine hull {v1,v2,v3}")),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,100,99,98,131;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,97;
                    !xx h.
                        xx$3 = (real_of_num 0) /\
                        real_le (real_of_num 0) h /\
                        x = vector_add xx (h % basis 3)
                        ==> (?v v' v'' v'''.
                                 real_le (real_of_num 0) v''' /\
                                 real_add v
                                 (real_add v' (real_add v'' v''')) =
                                 (real_of_num 1) /\
                                 x =
                                 vector_add (v % v1)
                                 (vector_add (v' % v2)
                                 (vector_add (v'' % v3) (v''' % w)))) [132]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "y:real^3"; parse_term "h:real"]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,96;
                    (?xx h.
                         xx$3 = (real_of_num 0) /\
                         real_le (real_of_num 0) h /\
                         x = vector_add xx (h % basis 3))
                    ==> (?v v' v'' v'''.
                             real_le (real_of_num 0) v''' /\
                             real_add v
                             (real_add v' (real_add v'' v''')) =
                             (real_of_num 1) /\
                             x =
                             vector_add (v % v1)
                             (vector_add (v' % v2)
                             (vector_add (v'' % v3) (v''' % w)))) [133]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,132;
                    (?v v' v'' v'''.
                         real_le (real_of_num 0) v''' /\
                         real_add v (real_add v' (real_add v'' v''')) =
                         (real_of_num 1) /\
                         x =
                         vector_add (v % v1)
                         (vector_add (v' % v2)
                         (vector_add (v'' % v3) (v''' % w)))) =
                    (?xx h.
                         xx$3 = (real_of_num 0) /\
                         real_le (real_of_num 0) h /\
                         x = vector_add xx (h % basis 3)) [134]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (EQ_TAC),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,95,133;
                    (?v v' v'' v'''.
                         real_le (real_of_num 0) v''' /\
                         (real_of_num 1) =
                         real_add v (real_add v' (real_add v'' v''')) /\
                         x =
                         vector_add (v % v1)
                         (vector_add (v' % v2)
                         (vector_add (v'' % v3) (v''' % w)))) =
                    (?xx h.
                         xx$3 = (real_of_num 0) /\
                         real_le (real_of_num 0) h /\
                         x = vector_add xx (h % basis 3)) [135]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "&1 = x + y <=> x + y = &1")]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,134;
                    (?v v' v'' v'''.
                         real_le (real_of_num 0) v''' /\
                         (real_of_num 1) =
                         real_add v
                         (real_add v'
                         (real_add v'' (real_add v''' (real_of_num 0)))) /\
                         x =
                         vector_add (v % v1)
                         (vector_add (v' % v2)
                         (vector_add (v'' % v3)
                         (vector_add (v''' % w) (vec 0))))) =
                    (?xx h.
                         xx$3 = (real_of_num 0) /\
                         real_le (real_of_num 0) h /\
                         x = vector_add xx (h % basis 3)) [136]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_ADD_RID; REAL_ADD_RID]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,135;
                    (?v v' v'' v'''.
                         real_le (real_of_num 0) v''' /\
                         (real_of_num 1) =
                         real_add v
                         (real_add v'
                         (real_add v'' (real_add v''' (real_of_num 0)))) /\
                         vector_sub
                         (vector_sub
                          (vector_sub (vector_sub x (v % v1))
                          (v' % v2))
                         (v'' % v3))
                         (v''' % w) =
                         vec 0) =
                    (?xx h.
                         xx$3 = (real_of_num 0) /\
                         real_le (real_of_num 0) h /\
                         vector_sub x xx = h % basis 3) [137]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_ARITH (parse_term "x - y:real^3 = z <=> x = y + z")]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,136;
                    (?v v' v'' v'''.
                         real_le (real_of_num 0) v''' /\
                         real_sub
                         (real_sub
                          (real_sub (real_sub (real_of_num 1) v) v')
                         v'')
                         v''' =
                         (real_of_num 0) /\
                         vector_sub
                         (vector_sub
                          (vector_sub (vector_sub x (v % v1))
                          (v' % v2))
                         (v'' % v3))
                         (v''' % w) =
                         vec 0) =
                    (?xx h.
                         xx$3 = (real_of_num 0) /\
                         real_le (real_of_num 0) h /\
                         vector_sub x xx = h % basis 3) [138]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "x - y:real = z <=> x = y + z")]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,137;
                    (?v.
                         (w = v1 ==> real_le (real_of_num 0) v) /\
                         (?v'.
                              (w = v2 ==> real_le (real_of_num 0) v') /\
                              (?v''.
                                   (w = v3
                                    ==> real_le (real_of_num 0) v'') /\
                                   (?v'''.
                                        real_le (real_of_num 0) v''' /\
                                        real_sub
                                        (real_sub
                                         (real_sub
                                          (real_sub (real_of_num 1) v)
                                         v')
                                        v'')
                                        v''' =
                                        (real_of_num 0) /\
                                        vector_sub
                                        (vector_sub
                                         (vector_sub
                                          (vector_sub x (v % v1))
                                         (v' % v2))
                                        (v'' % v3))
                                        (v''' % w) =
                                        vec 0)))) =
                    (?xx.
                         xx$3 = (real_of_num 0) /\
                         (?h.
                              real_le (real_of_num 0) h /\
                              vector_sub x xx = h % basis 3)) [139]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [RIGHT_AND_EXISTS_THM]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,138;
                    (?u.
                         (!x.
                              x IN {v1, v2, v3, w}
                              ==> w = x
                              ==> real_le (real_of_num 0) (u x)) /\
                         sum {v1, v2, v3, w} u = (real_of_num 1) /\
                         vsum {v1, v2, v3, w} (\x. u x % x) = x) =
                    (?xx h.
                         xx$3 = (real_of_num 0) /\
                         real_le (real_of_num 0) h /\
                         vector_sub x xx = h % basis 3) [140] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [AFFINE_HULL_FINITE_STEP_GEN;
  REAL_LE_ADD;
  FINITE_INSERT;
  CONJUNCT1 FINITE_RULES;
  REAL_ARITH (parse_term "&0 <= x / &2 <=> &0 <= x");
  RIGHT_EXISTS_AND_THM]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,139;
                    (?u.
                         (!x.
                              x IN {v1, v2, v3, w}
                              ==> x IN {w}
                              ==> real_le (real_of_num 0) (u x)) /\
                         sum {v1, v2, v3, w} u = (real_of_num 1) /\
                         vsum {v1, v2, v3, w} (\x. u x % x) = x) =
                    (?xx h.
                         xx$3 = (real_of_num 0) /\
                         real_le (real_of_num 0) h /\
                         vector_sub x xx = h % basis 3) [141]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "x IN {a} <=> a = x")]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,140;
                    (?u.
                         (!x.
                              x IN {v1, v2, v3} UNION {w}
                              ==> x IN {w}
                              ==> real_le (real_of_num 0) (u x)) /\
                         sum ({v1, v2, v3} UNION {w}) u =
                         (real_of_num 1) /\
                         vsum ({v1, v2, v3} UNION {w}) (\x. u x % x) =
                         x) =
                    (?xx h.
                         xx$3 = (real_of_num 0) /\
                         real_le (real_of_num 0) h /\
                         vector_sub x xx = h % basis 3) [142]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "{a,b,c} UNION {d} = {a,b,c,d}")]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,141;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [aff_ge_def; IN_AFFSIGN; sgn_ge]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,142;
                  vector_norm (basis 3 :real^3) = (real_of_num 1) /\
                  (!x.
                       (x IN aff_ge {v1, v2, v3} {w}) =
                       (?xx h.
                            xx IN affine hull {v1, v2, v3} /\
                            real_le (real_of_num 0) h /\
                            vector_sub x xx = h % (basis 3 :real^3))) /\
                  (!x y.
                       x IN affine hull {v1, v2, v3} /\
                       y IN affine hull {v1, v2, v3}
                       ==> (basis 3 :real^3) dot vector_sub x y =
                           (real_of_num 0)) [143] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [NORM_BASIS;
  DIMINDEX_3;
  ARITH;
  IN_ELIM_THM;
  DOT_BASIS;
  NORM_NEG;
  DOT_LNEG;
  DIMINDEX_3;
  ARITH;
  VECTOR_SUB_COMPONENT;
  REAL_SUB_REFL;
  REAL_NEG_0]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,78;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "basis 3:real^3")),4,11,10,9,8,7,6,16,15,14,13,26,47,75,77,143;
                real_lt (real_of_num 0) (real_neg (w$3))
                ==> (?n.
                         vector_norm n = (real_of_num 1) /\
                         (!x.
                              (x IN aff_ge {v1, v2, v3} {w}) =
                              (?xx h.
                                   xx IN affine hull {v1, v2, v3} /\
                                   real_le (real_of_num 0) h /\
                                   vector_sub x xx = h % n)) /\
                         (!x y.
                              x IN affine hull {v1, v2, v3} /\
                              y IN affine hull {v1, v2, v3}
                              ==> n dot vector_sub x y =
                                  (real_of_num 0))) [144]
                proof
                  assume real_lt (real_of_num 0) (real_neg (w$3)) [145];
                  !x.
                      (x IN aff_ge {v1, v2, v3} {w}) =
                      (?xx h.
                           xx$3 = (real_of_num 0) /\
                           real_le (real_of_num 0) h /\
                           vector_sub x xx = h % vector_neg (basis 3)) [146]
                  proof
                    let x be real^3;
                    !a b c h.
                        real_le (real_of_num 0) h /\
                        real_add a (real_add b (real_add c h)) =
                        (real_of_num 1) /\
                        x =
                        vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3) (h % w)))
                        ==> (?xx h.
                                 xx$3 = (real_of_num 0) /\
                                 real_le (real_of_num 0) h /\
                                 x =
                                 vector_add xx
                                 (h % vector_neg (basis 3))) [147]
                    proof
                      let a b c h be real;
                      x =
                      vector_add (a % v1)
                      (vector_add (b % v2)
                      (vector_add (c % v3) (h % w)))
                      ==> real_add a (real_add b (real_add c h)) =
                          (real_of_num 1)
                      ==> real_le (real_of_num 0) h
                      ==> (?xx h.
                               xx$3 = (real_of_num 0) /\
                               real_le (real_of_num 0) h /\
                               x =
                               vector_add xx (h % vector_neg (basis 3))) [148]
                      proof
                        assume x =
                               vector_add (a % v1)
                               (vector_add (b % v2)
                               (vector_add (c % v3) (h % w))) [149];
                        assume real_add a (real_add b (real_add c h)) =
                               (real_of_num 1) [150];
                        assume real_le (real_of_num 0) h [151];
                        (if 1 IN {2, 3}
                         then if 2 IN {3}
                              then if 3 IN {}
                                   then (vec :num->real^3) 0
                                   else vector_add (w$3 % basis 3)
                                        ((vec :num->real^3) 0)
                              else vector_add (w$2 % basis 2)
                                   (if 3 IN {}
                                    then (vec :num->real^3) 0
                                    else vector_add (w$3 % basis 3)
                                         ((vec :num->real^3) 0))
                         else vector_add (w$1 % basis 1)
                              (if 2 IN {3}
                               then if 3 IN {}
                                    then (vec :num->real^3) 0
                                    else vector_add (w$3 % basis 3)
                                         ((vec :num->real^3) 0)
                               else vector_add (w$2 % basis 2)
                                    (if 3 IN {}
                                     then (vec :num->real^3) 0
                                     else vector_add (w$3 % basis 3)
                                          ((vec :num->real^3) 0)))) =
                        vector_add (w$1 % basis 1)
                        (vector_add (w$2 % basis 2) (w$3 % basis 3)) [152]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; ARITH_EQ; VECTOR_ADD_RID]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,151,150,149;
                        (vsum :(num->bool)->(num->real^3)->real^3)
                        {1, 2, 3}
                        (\i. w$i % basis i) =
                        vector_add (w$1 % basis 1)
                        (vector_add (w$2 % basis 2) (w$3 % basis 3)) [153]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [VSUM_CLAUSES; FINITE_INSERT; CONJUNCT1 FINITE_RULES]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,151,150,149,152;
                        (vsum :(num->bool)->(num->real^3)->real^3)
                        (1..3)
                        (\i. w$i % basis i) =
                        vector_add (w$1 % basis 1)
                        (vector_add (w$2 % basis 2) (w$3 % basis 3)) [154]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV NUMSEG_CONV)),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,151,150,149,153;
                        (vsum :(num->bool)->(num->real^3)->real^3)
                        (1..dimindex (:3))
                        (\i. w$i % basis i) =
                        vector_add (w$1 % basis 1)
                        (vector_add (w$2 % basis 2) (w$3 % basis 3)) [155]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DIMINDEX_3]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,151,150,149,154;
                        w =
                        vector_add (w$1 % basis 1)
                        (vector_add (w$2 % basis 2) (w$3 % basis 3)) [156]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM BASIS_EXPANSION]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,151,150,149,155;
                        vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3) (h % w))) =
                        vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3)
                        (h %
                         vector_add (w$1 % basis 1)
                         (vector_add (w$2 % basis 2) (w$3 % basis 3))))) [157]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 4 AP_TERM_TAC),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,151,150,149,156;
                        vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3) (h % w))) =
                        vector_add
                        (vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3)
                        (h %
                         vector_add (w$1 % basis 1) (w$2 % basis 2)))))
                        (real_mul h (w$3) % basis 3) [158]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM VECTOR_MUL_ASSOC; GSYM VECTOR_ADD_LDISTRIB; GSYM VECTOR_ADD_ASSOC]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,151,150,149,157;
                        vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3)
                        (h %
                         vector_add (w$1 % basis 1) (w$2 % basis 2))))$
                        3 =
                        (real_of_num 0) /\
                        vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3) (h % w))) =
                        vector_add
                        (vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3)
                        (h %
                         vector_add (w$1 % basis 1) (w$2 % basis 2)))))
                        (real_mul h (w$3) % basis 3) [159]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  BASIS_COMPONENT;
  DIMINDEX_3;
  ARITH;
  REAL_MUL_RZERO;
  REAL_ADD_RID]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,151,150,149,158;
                        vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3)
                        (h %
                         vector_add (w$1 % basis 1) (w$2 % basis 2))))$
                        3 =
                        (real_of_num 0) /\
                        vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3) (h % w))) =
                        vector_add
                        (vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3)
                        (h %
                         vector_add (w$1 % basis 1) (w$2 % basis 2)))))
                        (real_mul h (real_neg (w$3)) %
                         vector_neg (basis 3)) [160]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH (parse_term "(x * --y) % --z:real^N = (x * y) % z")]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,151,150,149,159;
                        vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3)
                        (h %
                         vector_add (w$1 % basis 1) (w$2 % basis 2))))$
                        3 =
                        (real_of_num 0) /\
                        real_le (real_of_num 0)
                        (real_mul h (real_neg (w$3))) /\
                        x =
                        vector_add
                        (vector_add (a % v1)
                        (vector_add (b % v2)
                        (vector_add (c % v3)
                        (h %
                         vector_add (w$1 % basis 1) (w$2 % basis 2)))))
                        (real_mul h (real_neg (w$3)) %
                         vector_neg (basis 3)) [161]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_MUL; REAL_LT_IMP_LE]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,151,150,149,160;
                        ?h'.
                            vector_add (a % v1)
                            (vector_add (b % v2)
                            (vector_add (c % v3)
                            (h %
                             vector_add (w$1 % basis 1) (w$2 % basis 2))))$
                            3 =
                            (real_of_num 0) /\
                            real_le (real_of_num 0) h' /\
                            x =
                            vector_add
                            (vector_add (a % v1)
                            (vector_add (b % v2)
                            (vector_add (c % v3)
                            (h %
                             vector_add (w$1 % basis 1) (w$2 % basis 2)))))
                            (h' % vector_neg (basis 3)) [162]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "h * --((w:real^3)$3)")),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,151,150,149,161;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "a % v1 + b % v2 + c % v3 +\n                h % ((w:real^3)$1 % basis 1 + w$2 % basis 2):real^3")),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,151,150,149,162;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,148;
                    !v v' v'' v'''.
                        real_le (real_of_num 0) v''' /\
                        real_add v (real_add v' (real_add v'' v''')) =
                        (real_of_num 1) /\
                        x =
                        vector_add (v % v1)
                        (vector_add (v' % v2)
                        (vector_add (v'' % v3) (v''' % w)))
                        ==> (?xx h.
                                 xx$3 = (real_of_num 0) /\
                                 real_le (real_of_num 0) h /\
                                 x =
                                 vector_add xx
                                 (h % vector_neg (basis 3))) [163] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "a:real";
  parse_term "b:real";
  parse_term "c:real";
  parse_term "h:real"]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,147;
                    (?v v' v'' v'''.
                         real_le (real_of_num 0) v''' /\
                         real_add v (real_add v' (real_add v'' v''')) =
                         (real_of_num 1) /\
                         x =
                         vector_add (v % v1)
                         (vector_add (v' % v2)
                         (vector_add (v'' % v3) (v''' % w))))
                    ==> (?xx h.
                             xx$3 = (real_of_num 0) /\
                             real_le (real_of_num 0) h /\
                             x =
                             vector_add xx (h % vector_neg (basis 3))) [164]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,163;
                    !y h.
                        y$3 = (real_of_num 0) /\
                        real_le (real_of_num 0) h /\
                        x = vector_add y (h % vector_neg (basis 3))
                        ==> (?v v' v'' v'''.
                                 real_le (real_of_num 0) v''' /\
                                 real_add v
                                 (real_add v' (real_add v'' v''')) =
                                 (real_of_num 1) /\
                                 x =
                                 vector_add (v % v1)
                                 (vector_add (v' % v2)
                                 (vector_add (v'' % v3) (v''' % w)))) [165]
                    proof
                      let y be real^3;
                      let h be real;
                      x = vector_add y (h % vector_neg (basis 3))
                      ==> real_le (real_of_num 0) h
                      ==> y$3 = (real_of_num 0)
                      ==> (?v v' v'' v'''.
                               real_le (real_of_num 0) v''' /\
                               real_add v
                               (real_add v' (real_add v'' v''')) =
                               (real_of_num 1) /\
                               x =
                               vector_add (v % v1)
                               (vector_add (v' % v2)
                               (vector_add (v'' % v3) (v''' % w)))) [166]
                      proof
                        assume x =
                               vector_add y (h % vector_neg (basis 3)) [167];
                        assume real_le (real_of_num 0) h [168];
                        assume y$3 = (real_of_num 0) [169];
                        real_sub (real_of_num 0)
                        (real_mul (real_div h (real_neg (w$3)))
                        (real_add (real_mul (w$1) (real_of_num 0))
                        (real_mul (w$2) (real_of_num 0)))) =
                        (real_of_num 0) [170]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167;
                        vector_sub y
                        (real_div h (real_neg (w$3)) %
                         vector_add (w$1 % basis 1) (w$2 % basis 2)) IN
                        affine hull {v1, v2, v3} [171] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [IN_ELIM_THM;
  VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VECTOR_SUB_COMPONENT;
  BASIS_COMPONENT;
  ARITH;
  DIMINDEX_3]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,170;
                        !a b c.
                            real_add a (real_add b c) = (real_of_num 1) /\
                            y =
                            vector_add
                            (real_div h (real_neg (w$3)) %
                             vector_add (w$1 % basis 1) (w$2 % basis 2))
                            (vector_add (a % v1)
                            (vector_add (b % v2) (c % v3)))
                            ==> (!v v' v''.
                                     real_add v (real_add v' v'') =
                                     (real_of_num 1) /\
                                     vec 0 =
                                     vector_add (v % v1)
                                     (vector_add (v' % v2) (v'' % v3))
                                     ==> (?v v' v'' v'''.
                                              real_le (real_of_num 0)
                                              v''' /\
                                              real_add v
                                              (real_add v'
                                              (real_add v'' v''')) =
                                              (real_of_num 1) /\
                                              x =
                                              vector_add (v % v1)
                                              (vector_add (v' % v2)
                                              (vector_add (v'' % v3)
                                              (v''' % w))))) [172]
                        proof
                          let a b c be real;
                          y =
                          vector_add
                          (real_div h (real_neg (w$3)) %
                           vector_add (w$1 % basis 1) (w$2 % basis 2))
                          (vector_add (a % v1)
                          (vector_add (b % v2) (c % v3)))
                          ==> real_add a (real_add b c) =
                              (real_of_num 1)
                          ==> (!v v' v''.
                                   real_add v (real_add v' v'') =
                                   (real_of_num 1) /\
                                   vec 0 =
                                   vector_add (v % v1)
                                   (vector_add (v' % v2) (v'' % v3))
                                   ==> (?v v' v'' v'''.
                                            real_le (real_of_num 0)
                                            v''' /\
                                            real_add v
                                            (real_add v'
                                            (real_add v'' v''')) =
                                            (real_of_num 1) /\
                                            x =
                                            vector_add (v % v1)
                                            (vector_add (v' % v2)
                                            (vector_add (v'' % v3)
                                            (v''' % w))))) [173]
                          proof
                            assume y =
                                   vector_add
                                   (real_div h (real_neg (w$3)) %
                                    vector_add (w$1 % basis 1)
                                    (w$2 % basis 2))
                                   (vector_add (a % v1)
                                   (vector_add (b % v2) (c % v3))) [174];
                            assume real_add a (real_add b c) =
                                   (real_of_num 1) [175];
                            !a' b' c'.
                                real_add a' (real_add b' c') =
                                (real_of_num 1) /\
                                vec 0 =
                                vector_add (a' % v1)
                                (vector_add (b' % v2) (c' % v3))
                                ==> (?v v' v'' v'''.
                                         real_le (real_of_num 0) v''' /\
                                         real_add v
                                         (real_add v'
                                         (real_add v'' v''')) =
                                         (real_of_num 1) /\
                                         x =
                                         vector_add (v % v1)
                                         (vector_add (v' % v2)
                                         (vector_add (v'' % v3)
                                         (v''' % w)))) [176]
                            proof
                              let a' b' c' be real;
                              vector_add (a' % v1)
                              (vector_add (b' % v2) (c' % v3)) =
                              vec 0
                              ==> real_add a' (real_add b' c') =
                                  (real_of_num 1)
                              ==> (?v v' v'' v'''.
                                       real_le (real_of_num 0) v''' /\
                                       real_add v
                                       (real_add v'
                                       (real_add v'' v''')) =
                                       (real_of_num 1) /\
                                       x =
                                       vector_add (v % v1)
                                       (vector_add (v' % v2)
                                       (vector_add (v'' % v3)
                                       (v''' % w)))) [177]
                              proof
                                assume vector_add (a' % v1)
                                       (vector_add (b' % v2) (c' % v3)) =
                                       vec 0 [178];
                                assume real_add a' (real_add b' c') =
                                       (real_of_num 1) [179];
                                real_add
                                (real_add a
                                (real_add b
                                (real_add c
                                (real_div h (real_neg (w$3))))))
                                (real_mul
                                 (real_sub (real_of_num 1)
                                 (real_add a
                                 (real_add b
                                 (real_add c
                                 (real_div h (real_neg (w$3)))))))
                                (real_of_num 1)) =
                                (real_of_num 1) [180]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,175,174,179,178;
                                (vector_add :real^3->real^3->real^3)
                                (vector_neg
                                (real_div h (w$3) % w$1 % basis 1))
                                ((vector_add :real^3->real^3->real^3)
                                 (vector_neg
                                 (real_div h (w$3) % w$2 % basis 2))
                                (vector_neg (h % basis 3))) =
                                (vector_add :real^3->real^3->real^3)
                                (vector_neg
                                (real_div h (w$3) % w$1 % basis 1))
                                ((vector_add :real^3->real^3->real^3)
                                 (vector_neg
                                 (real_div h (w$3) % w$2 % basis 2))
                                (vector_neg
                                (real_div h (w$3) % w$3 % basis 3))) [181]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [VECTOR_MUL_ASSOC; REAL_DIV_RMUL; REAL_LT_IMP_NZ]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,175,174,179,178;
                                (vector_add :real^3->real^3->real^3)
                                (real_neg (real_mul h (real_inv (w$3))) %
                                 w$1 %
                                 basis 1)
                                ((vector_add :real^3->real^3->real^3)
                                 (real_neg
                                  (real_mul h (real_inv (w$3))) %
                                  w$2 %
                                  basis 2)
                                (h % vector_neg (basis 3))) =
                                (vector_add :real^3->real^3->real^3)
                                (real_neg (real_mul h (real_inv (w$3))) %
                                 w$1 %
                                 basis 1)
                                ((vector_add :real^3->real^3->real^3)
                                 (real_neg
                                  (real_mul h (real_inv (w$3))) %
                                  w$2 %
                                  basis 2)
                                (real_neg (real_mul h (real_inv (w$3))) %
                                 w$3 %
                                 basis 3)) [182]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_MUL_RNEG; VECTOR_MUL_LNEG; GSYM real_div]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,175,174,179,178,181;
                                (vector_add :real^3->real^3->real^3)
                                (real_div h (real_neg (w$3)) %
                                 w$1 %
                                 basis 1)
                                ((vector_add :real^3->real^3->real^3)
                                 (real_div h (real_neg (w$3)) %
                                  w$2 %
                                  basis 2)
                                (h % vector_neg (basis 3))) =
                                (vector_add :real^3->real^3->real^3)
                                (real_div h (real_neg (w$3)) %
                                 w$1 %
                                 basis 1)
                                ((vector_add :real^3->real^3->real^3)
                                 (real_div h (real_neg (w$3)) %
                                  w$2 %
                                  basis 2)
                                (real_div h (real_neg (w$3)) %
                                 w$3 %
                                 basis 3)) [183]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_INV_NEG; REAL_MUL_RNEG]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,175,174,179,178,182;
                                (vector_add :real^3->real^3->real^3)
                                (real_div h (real_neg (w$3)) %
                                 (vector_add :real^3->real^3->real^3)
                                 (w$1 % basis 1)
                                 (w$2 % basis 2))
                                (h % vector_neg (basis 3)) =
                                real_div h (real_neg (w$3)) %
                                (vector_add :real^3->real^3->real^3)
                                (w$1 % basis 1)
                                ((vector_add :real^3->real^3->real^3)
                                 (w$2 % basis 2)
                                (w$3 % basis 3)) [184]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_ADD_LDISTRIB; GSYM VECTOR_ADD_ASSOC]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,175,174,179,178,183;
                                (vector_add :real^3->real^3->real^3)
                                (real_div h (real_neg (w$3)) %
                                 (vector_add :real^3->real^3->real^3)
                                 (w$1 % basis 1)
                                 (w$2 % basis 2))
                                (h % vector_neg (basis 3)) =
                                real_div h (real_neg (w$3)) %
                                (if 1 IN {2, 3}
                                 then if 2 IN {3}
                                      then if 3 IN {}
                                           then vec 0
                                           else (vector_add :real^3->real^3->real^3)
                                                (w$3 % basis 3)
                                                (vec 0)
                                      else (vector_add :real^3->real^3->real^3)
                                           (w$2 % basis 2)
                                           (if 3 IN {}
                                            then vec 0
                                            else (vector_add :real^3->real^3->real^3)
                                                 (w$3 % basis 3)
                                                 (vec 0))
                                 else (vector_add :real^3->real^3->real^3)
                                      (w$1 % basis 1)
                                      (if 2 IN {3}
                                       then if 3 IN {}
                                            then vec 0
                                            else (vector_add :real^3->real^3->real^3)
                                                 (w$3 % basis 3)
                                                 (vec 0)
                                       else (vector_add :real^3->real^3->real^3)
                                            (w$2 % basis 2)
                                            (if 3 IN {}
                                             then vec 0
                                             else (vector_add :real^3->real^3->real^3)
                                                  (w$3 % basis 3)
                                                  (vec 0)))) [185]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; ARITH_EQ; VECTOR_ADD_RID]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,175,174,179,178,184;
                                (vector_add :real^3->real^3->real^3)
                                (real_div h (real_neg (w$3)) %
                                 (vector_add :real^3->real^3->real^3)
                                 (w$1 % basis 1)
                                 (w$2 % basis 2))
                                (h % vector_neg (basis 3)) =
                                real_div h (real_neg (w$3)) %
                                vsum {1, 2, 3} (\i. w$i % basis i) [186]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [VSUM_CLAUSES; FINITE_INSERT; CONJUNCT1 FINITE_RULES]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,175,174,179,178,185;
                                (vector_add :real^3->real^3->real^3)
                                (real_div h (real_neg (w$3)) %
                                 (vector_add :real^3->real^3->real^3)
                                 (w$1 % basis 1)
                                 (w$2 % basis 2))
                                (h % vector_neg (basis 3)) =
                                real_div h (real_neg (w$3)) %
                                vsum (1..3) (\i. w$i % basis i) [187]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV NUMSEG_CONV)),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,175,174,179,178,186;
                                (vector_add :real^3->real^3->real^3)
                                (real_div h (real_neg (w$3)) %
                                 (vector_add :real^3->real^3->real^3)
                                 (w$1 % basis 1)
                                 (w$2 % basis 2))
                                (h % vector_neg (basis 3)) =
                                real_div h (real_neg (w$3)) %
                                vsum (1..dimindex (:3))
                                (\i. w$i % basis i) [188]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DIMINDEX_3]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,175,174,179,178,187;
                                vector_add
                                (real_div h (real_neg (w$3)) %
                                 vector_add (w$1 % basis 1)
                                 (w$2 % basis 2))
                                (h % vector_neg (basis 3)) =
                                real_div h (real_neg (w$3)) % w [189]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM BASIS_EXPANSION]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,175,174,179,178,188;
                                vector_add
                                (vector_add
                                 (real_div h (real_neg (w$3)) %
                                  vector_add (w$1 % basis 1)
                                  (w$2 % basis 2))
                                (vector_add (a % v1)
                                (vector_add (b % v2) (c % v3))))
                                (h % vector_neg (basis 3)) =
                                vector_add
                                (vector_add (a % v1)
                                (vector_add (b % v2) (c % v3)))
                                (real_div h (real_neg (w$3)) % w) [190]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH (parse_term "(x + a) + y:real^3 = a + z <=> x + y = z")]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,175,174,179,178,189;
                                vector_add
                                (vector_add
                                 (real_div h (real_neg (w$3)) %
                                  vector_add (w$1 % basis 1)
                                  (w$2 % basis 2))
                                (vector_add (a % v1)
                                (vector_add (b % v2) (c % v3))))
                                (h % vector_neg (basis 3)) =
                                vector_add
                                (vector_add (a % v1)
                                (vector_add (b % v2) (c % v3)))
                                (vector_add
                                 (real_sub (real_of_num 1)
                                  (real_add a
                                  (real_add b
                                  (real_add c
                                  (real_div h (real_neg (w$3)))))) %
                                  vector_add (a' % v1)
                                  (vector_add (b' % v2) (c' % v3)))
                                (real_div h (real_neg (w$3)) % w)) [191]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_MUL_RZERO; VECTOR_ADD_LID]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,175,174,179,178,190;
                                vector_add
                                (vector_add
                                 (real_div h (real_neg (w$3)) %
                                  vector_add (w$1 % basis 1)
                                  (w$2 % basis 2))
                                (vector_add (a % v1)
                                (vector_add (b % v2) (c % v3))))
                                (h % vector_neg (basis 3)) =
                                vector_add
                                (real_add a
                                 (real_mul
                                  (real_sub (real_of_num 1)
                                  (real_add a
                                  (real_add b
                                  (real_add c
                                  (real_div h (real_neg (w$3)))))))
                                 a') %
                                 v1)
                                (vector_add
                                 (real_add b
                                  (real_mul
                                   (real_sub (real_of_num 1)
                                   (real_add a
                                   (real_add b
                                   (real_add c
                                   (real_div h (real_neg (w$3)))))))
                                  b') %
                                  v2)
                                (vector_add
                                 (real_add c
                                  (real_mul
                                   (real_sub (real_of_num 1)
                                   (real_add a
                                   (real_add b
                                   (real_add c
                                   (real_div h (real_neg (w$3)))))))
                                  c') %
                                  v3)
                                (real_div h (real_neg (w$3)) % w))) [192]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH
     (parse_term
        "(a + x * a') % v1 + (b + x * b') % v2 + (c + x * c') % v3 + h:real^N =\n      (a % v1 + b % v2 + c % v3) + x % (a' % v1 + b' % v2 + c' % v3) + h")]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,175,174,179,178,191;
                                real_add
                                (real_add a
                                (real_add b
                                (real_add c
                                (real_div h (real_neg (w$3))))))
                                (real_mul
                                 (real_sub (real_of_num 1)
                                 (real_add a
                                 (real_add b
                                 (real_add c
                                 (real_div h (real_neg (w$3)))))))
                                (real_of_num 1)) =
                                (real_of_num 1) /\
                                vector_add
                                (vector_add
                                 (real_div h (real_neg (w$3)) %
                                  vector_add (w$1 % basis 1)
                                  (w$2 % basis 2))
                                (vector_add (a % v1)
                                (vector_add (b % v2) (c % v3))))
                                (h % vector_neg (basis 3)) =
                                vector_add
                                (real_add a
                                 (real_mul
                                  (real_sub (real_of_num 1)
                                  (real_add a
                                  (real_add b
                                  (real_add c
                                  (real_div h (real_neg (w$3)))))))
                                 a') %
                                 v1)
                                (vector_add
                                 (real_add b
                                  (real_mul
                                   (real_sub (real_of_num 1)
                                   (real_add a
                                   (real_add b
                                   (real_add c
                                   (real_div h (real_neg (w$3)))))))
                                  b') %
                                  v2)
                                (vector_add
                                 (real_add c
                                  (real_mul
                                   (real_sub (real_of_num 1)
                                   (real_add a
                                   (real_add b
                                   (real_add c
                                   (real_div h (real_neg (w$3)))))))
                                  c') %
                                  v3)
                                (real_div h (real_neg (w$3)) % w))) [193]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,175,174,179,178,180,192;
                                real_le (real_of_num 0)
                                (real_div h (real_neg (w$3))) /\
                                real_add
                                (real_add a
                                (real_add b
                                (real_add c
                                (real_div h (real_neg (w$3))))))
                                (real_mul
                                 (real_sub (real_of_num 1)
                                 (real_add a
                                 (real_add b
                                 (real_add c
                                 (real_div h (real_neg (w$3)))))))
                                (real_of_num 1)) =
                                (real_of_num 1) /\
                                vector_add
                                (vector_add
                                 (real_div h (real_neg (w$3)) %
                                  vector_add (w$1 % basis 1)
                                  (w$2 % basis 2))
                                (vector_add (a % v1)
                                (vector_add (b % v2) (c % v3))))
                                (h % vector_neg (basis 3)) =
                                vector_add
                                (real_add a
                                 (real_mul
                                  (real_sub (real_of_num 1)
                                  (real_add a
                                  (real_add b
                                  (real_add c
                                  (real_div h (real_neg (w$3)))))))
                                 a') %
                                 v1)
                                (vector_add
                                 (real_add b
                                  (real_mul
                                   (real_sub (real_of_num 1)
                                   (real_add a
                                   (real_add b
                                   (real_add c
                                   (real_div h (real_neg (w$3)))))))
                                  b') %
                                  v2)
                                (vector_add
                                 (real_add c
                                  (real_mul
                                   (real_sub (real_of_num 1)
                                   (real_add a
                                   (real_add b
                                   (real_add c
                                   (real_div h (real_neg (w$3)))))))
                                  c') %
                                  v3)
                                (real_div h (real_neg (w$3)) % w))) [194]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_DIV; REAL_LT_IMP_LE]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,175,174,179,178,193;
                                real_le (real_of_num 0)
                                (real_div h (real_neg (w$3))) /\
                                real_add
                                (real_add a
                                (real_mul
                                 (real_sub (real_of_num 1)
                                 (real_add a
                                 (real_add b
                                 (real_add c
                                 (real_div h (real_neg (w$3)))))))
                                a'))
                                (real_add
                                 (real_add b
                                 (real_mul
                                  (real_sub (real_of_num 1)
                                  (real_add a
                                  (real_add b
                                  (real_add c
                                  (real_div h (real_neg (w$3)))))))
                                 b'))
                                (real_add
                                 (real_add c
                                 (real_mul
                                  (real_sub (real_of_num 1)
                                  (real_add a
                                  (real_add b
                                  (real_add c
                                  (real_div h (real_neg (w$3)))))))
                                 c'))
                                (real_div h (real_neg (w$3))))) =
                                (real_of_num 1) /\
                                x =
                                vector_add
                                (real_add a
                                 (real_mul
                                  (real_sub (real_of_num 1)
                                  (real_add a
                                  (real_add b
                                  (real_add c
                                  (real_div h (real_neg (w$3)))))))
                                 a') %
                                 v1)
                                (vector_add
                                 (real_add b
                                  (real_mul
                                   (real_sub (real_of_num 1)
                                   (real_add a
                                   (real_add b
                                   (real_add c
                                   (real_div h (real_neg (w$3)))))))
                                  b') %
                                  v2)
                                (vector_add
                                 (real_add c
                                  (real_mul
                                   (real_sub (real_of_num 1)
                                   (real_add a
                                   (real_add b
                                   (real_add c
                                   (real_div h (real_neg (w$3)))))))
                                  c') %
                                  v3)
                                (real_div h (real_neg (w$3)) % w))) [195]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(a + x * a') + (b + x * b') + (c + x * c') + h:real =\n      (a + b + c + h) + x * (a' + b' + c')")]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,175,174,179,178,194;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "a + (&1 - (a + b + c + h / --((w:real^3)$3))) * a'";
  parse_term "b + (&1 - (a + b + c + h / --((w:real^3)$3))) * b'";
  parse_term "c + (&1 - (a + b + c + h / --((w:real^3)$3))) * c'";
  parse_term "h / --((w:real^3)$3)"]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,175,174,179,178,195;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ((o) ASSUME_TAC SYM))),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,175,174,177;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "a':real"; parse_term "b':real"; parse_term "c':real"]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,175,174,176;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,173;
                        !v v' v''.
                            real_add v (real_add v' v'') =
                            (real_of_num 1) /\
                            y =
                            vector_add
                            (real_div h (real_neg (w$3)) %
                             vector_add (w$1 % basis 1) (w$2 % basis 2))
                            (vector_add (v % v1)
                            (vector_add (v' % v2) (v'' % v3)))
                            ==> (!v v' v''.
                                     real_add v (real_add v' v'') =
                                     (real_of_num 1) /\
                                     vec 0 =
                                     vector_add (v % v1)
                                     (vector_add (v' % v2) (v'' % v3))
                                     ==> (?v v' v'' v'''.
                                              real_le (real_of_num 0)
                                              v''' /\
                                              real_add v
                                              (real_add v'
                                              (real_add v'' v''')) =
                                              (real_of_num 1) /\
                                              x =
                                              vector_add (v % v1)
                                              (vector_add (v' % v2)
                                              (vector_add (v'' % v3)
                                              (v''' % w))))) [196]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "a:real"; parse_term "b:real"; parse_term "c:real"]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,172;
                        !v v' v''.
                            (real_of_num 1) =
                            real_add v (real_add v' v'') /\
                            y =
                            vector_add
                            (real_div h (real_neg (w$3)) %
                             vector_add (w$1 % basis 1) (w$2 % basis 2))
                            (vector_add (v % v1)
                            (vector_add (v' % v2) (v'' % v3)))
                            ==> (!v v' v''.
                                     (real_of_num 1) =
                                     real_add v (real_add v' v'') /\
                                     vec 0 =
                                     vector_add (v % v1)
                                     (vector_add (v' % v2) (v'' % v3))
                                     ==> (?v v' v'' v'''.
                                              real_le (real_of_num 0)
                                              v''' /\
                                              real_add v
                                              (real_add v'
                                              (real_add v'' v''')) =
                                              (real_of_num 1) /\
                                              x =
                                              vector_add (v % v1)
                                              (vector_add (v' % v2)
                                              (vector_add (v'' % v3)
                                              (v''' % w))))) [197]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "&1 = x + y <=> x + y = &1")]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,196;
                        (?v v' v''.
                             (real_of_num 1) =
                             real_add v
                             (real_add v'
                             (real_add v'' (real_of_num 0))) /\
                             y =
                             vector_add
                             (real_div h (real_neg (w$3)) %
                              vector_add (w$1 % basis 1)
                              (w$2 % basis 2))
                             (vector_add (v % v1)
                             (vector_add (v' % v2)
                             (vector_add (v'' % v3) (vec 0)))))
                        ==> (?v v' v''.
                                 (real_of_num 1) =
                                 real_add v
                                 (real_add v'
                                 (real_add v'' (real_of_num 0))) /\
                                 vec 0 =
                                 vector_add (v % v1)
                                 (vector_add (v' % v2)
                                 (vector_add (v'' % v3) (vec 0))))
                        ==> (?v v' v'' v'''.
                                 real_le (real_of_num 0) v''' /\
                                 real_add v
                                 (real_add v' (real_add v'' v''')) =
                                 (real_of_num 1) /\
                                 x =
                                 vector_add (v % v1)
                                 (vector_add (v' % v2)
                                 (vector_add (v'' % v3) (v''' % w)))) [198]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_ADD_RID; REAL_ADD_RID; LEFT_IMP_EXISTS_THM]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,197;
                        (?v v' v''.
                             (real_of_num 1) =
                             real_add v
                             (real_add v'
                             (real_add v'' (real_of_num 0))) /\
                             vector_sub
                             (vector_sub
                              (vector_sub
                               (vector_sub y
                               (real_div h (real_neg (w$3)) %
                                vector_add (w$1 % basis 1)
                                (w$2 % basis 2)))
                              (v % v1))
                             (v' % v2))
                             (v'' % v3) =
                             vec 0)
                        ==> (?v v' v''.
                                 (real_of_num 1) =
                                 real_add v
                                 (real_add v'
                                 (real_add v'' (real_of_num 0))) /\
                                 vector_sub
                                 (vector_sub
                                  (vector_sub (vec 0) (v % v1))
                                 (v' % v2))
                                 (v'' % v3) =
                                 vec 0)
                        ==> (?v v' v'' v'''.
                                 real_le (real_of_num 0) v''' /\
                                 real_add v
                                 (real_add v' (real_add v'' v''')) =
                                 (real_of_num 1) /\
                                 x =
                                 vector_add (v % v1)
                                 (vector_add (v' % v2)
                                 (vector_add (v'' % v3) (v''' % w)))) [199]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_ARITH (parse_term "x - y:real^3 = z <=> x = y + z")]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,198;
                        (?v v' v''.
                             real_sub
                             (real_sub (real_sub (real_of_num 1) v) v')
                             v'' =
                             (real_of_num 0) /\
                             vector_sub
                             (vector_sub
                              (vector_sub
                               (vector_sub y
                               (real_div h (real_neg (w$3)) %
                                vector_add (w$1 % basis 1)
                                (w$2 % basis 2)))
                              (v % v1))
                             (v' % v2))
                             (v'' % v3) =
                             vec 0)
                        ==> (?v v' v''.
                                 real_sub
                                 (real_sub (real_sub (real_of_num 1) v)
                                 v')
                                 v'' =
                                 (real_of_num 0) /\
                                 vector_sub
                                 (vector_sub
                                  (vector_sub (vec 0) (v % v1))
                                 (v' % v2))
                                 (v'' % v3) =
                                 vec 0)
                        ==> (?v v' v'' v'''.
                                 real_le (real_of_num 0) v''' /\
                                 real_add v
                                 (real_add v' (real_add v'' v''')) =
                                 (real_of_num 1) /\
                                 x =
                                 vector_add (v % v1)
                                 (vector_add (v' % v2)
                                 (vector_add (v'' % v3) (v''' % w)))) [200]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "x - y:real = z <=> x = y + z")]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,199;
                        vector_sub y
                        (real_div h (real_neg (w$3)) %
                         vector_add (w$1 % basis 1) (w$2 % basis 2)) IN
                        affine hull {v1, v2, v3}
                        ==> vec 0 IN affine hull {v1, v2, v3}
                        ==> (?v v' v'' v'''.
                                 real_le (real_of_num 0) v''' /\
                                 real_add v
                                 (real_add v' (real_add v'' v''')) =
                                 (real_of_num 1) /\
                                 x =
                                 vector_add (v % v1)
                                 (vector_add (v' % v2)
                                 (vector_add (v'' % v3) (v''' % w)))) [201] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [AFFINE_HULL_FINITE;
  FINITE_INSERT;
  CONJUNCT1 FINITE_RULES;
  AFFINE_HULL_FINITE_STEP;
  IN_ELIM_THM]),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,200;
                        vec 0 IN affine hull {v1, v2, v3}
                        ==> (?v v' v'' v'''.
                                 real_le (real_of_num 0) v''' /\
                                 real_add v
                                 (real_add v' (real_add v'' v''')) =
                                 (real_of_num 1) /\
                                 x =
                                 vector_add (v % v1)
                                 (vector_add (v' % v2)
                                 (vector_add (v'' % v3) (v''' % w)))) [202] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(y - h / --((w:real^3)$3) % (w$1 % basis 1 + w$2 % basis 2))\n                  IN affine hull {v1:real^3,v2,v3}")
  MP_TAC),4,11,10,9,8,7,6,16,15,14,13,26,75,145,169,168,167,171,201;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(vec 0:real^3) IN affine hull {v1,v2,v3}")),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,169,168,167,202;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,166;
                    !xx h.
                        xx$3 = (real_of_num 0) /\
                        real_le (real_of_num 0) h /\
                        x = vector_add xx (h % vector_neg (basis 3))
                        ==> (?v v' v'' v'''.
                                 real_le (real_of_num 0) v''' /\
                                 real_add v
                                 (real_add v' (real_add v'' v''')) =
                                 (real_of_num 1) /\
                                 x =
                                 vector_add (v % v1)
                                 (vector_add (v' % v2)
                                 (vector_add (v'' % v3) (v''' % w)))) [203]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "y:real^3"; parse_term "h:real"]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,165;
                    (?xx h.
                         xx$3 = (real_of_num 0) /\
                         real_le (real_of_num 0) h /\
                         x = vector_add xx (h % vector_neg (basis 3)))
                    ==> (?v v' v'' v'''.
                             real_le (real_of_num 0) v''' /\
                             real_add v
                             (real_add v' (real_add v'' v''')) =
                             (real_of_num 1) /\
                             x =
                             vector_add (v % v1)
                             (vector_add (v' % v2)
                             (vector_add (v'' % v3) (v''' % w)))) [204]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,203;
                    (?v v' v'' v'''.
                         real_le (real_of_num 0) v''' /\
                         real_add v (real_add v' (real_add v'' v''')) =
                         (real_of_num 1) /\
                         x =
                         vector_add (v % v1)
                         (vector_add (v' % v2)
                         (vector_add (v'' % v3) (v''' % w)))) =
                    (?xx h.
                         xx$3 = (real_of_num 0) /\
                         real_le (real_of_num 0) h /\
                         x = vector_add xx (h % vector_neg (basis 3))) [205]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (EQ_TAC),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,164,204;
                    (?v v' v'' v'''.
                         real_le (real_of_num 0) v''' /\
                         (real_of_num 1) =
                         real_add v (real_add v' (real_add v'' v''')) /\
                         x =
                         vector_add (v % v1)
                         (vector_add (v' % v2)
                         (vector_add (v'' % v3) (v''' % w)))) =
                    (?xx h.
                         xx$3 = (real_of_num 0) /\
                         real_le (real_of_num 0) h /\
                         x = vector_add xx (h % vector_neg (basis 3))) [206]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "&1 = x + y <=> x + y = &1")]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,205;
                    (?v v' v'' v'''.
                         real_le (real_of_num 0) v''' /\
                         (real_of_num 1) =
                         real_add v
                         (real_add v'
                         (real_add v'' (real_add v''' (real_of_num 0)))) /\
                         x =
                         vector_add (v % v1)
                         (vector_add (v' % v2)
                         (vector_add (v'' % v3)
                         (vector_add (v''' % w) (vec 0))))) =
                    (?xx h.
                         xx$3 = (real_of_num 0) /\
                         real_le (real_of_num 0) h /\
                         x = vector_add xx (h % vector_neg (basis 3))) [207]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_ADD_RID; REAL_ADD_RID]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,206;
                    (?v v' v'' v'''.
                         real_le (real_of_num 0) v''' /\
                         (real_of_num 1) =
                         real_add v
                         (real_add v'
                         (real_add v'' (real_add v''' (real_of_num 0)))) /\
                         vector_sub
                         (vector_sub
                          (vector_sub (vector_sub x (v % v1))
                          (v' % v2))
                         (v'' % v3))
                         (v''' % w) =
                         vec 0) =
                    (?xx h.
                         xx$3 = (real_of_num 0) /\
                         real_le (real_of_num 0) h /\
                         vector_sub x xx = h % vector_neg (basis 3)) [208]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_ARITH (parse_term "x - y:real^3 = z <=> x = y + z")]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,207;
                    (?v v' v'' v'''.
                         real_le (real_of_num 0) v''' /\
                         real_sub
                         (real_sub
                          (real_sub (real_sub (real_of_num 1) v) v')
                         v'')
                         v''' =
                         (real_of_num 0) /\
                         vector_sub
                         (vector_sub
                          (vector_sub (vector_sub x (v % v1))
                          (v' % v2))
                         (v'' % v3))
                         (v''' % w) =
                         vec 0) =
                    (?xx h.
                         xx$3 = (real_of_num 0) /\
                         real_le (real_of_num 0) h /\
                         vector_sub x xx = h % vector_neg (basis 3)) [209]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "x - y:real = z <=> x = y + z")]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,208;
                    (?v.
                         (w = v1 ==> real_le (real_of_num 0) v) /\
                         (?v'.
                              (w = v2 ==> real_le (real_of_num 0) v') /\
                              (?v''.
                                   (w = v3
                                    ==> real_le (real_of_num 0) v'') /\
                                   (?v'''.
                                        real_le (real_of_num 0) v''' /\
                                        real_sub
                                        (real_sub
                                         (real_sub
                                          (real_sub (real_of_num 1) v)
                                         v')
                                        v'')
                                        v''' =
                                        (real_of_num 0) /\
                                        vector_sub
                                        (vector_sub
                                         (vector_sub
                                          (vector_sub x (v % v1))
                                         (v' % v2))
                                        (v'' % v3))
                                        (v''' % w) =
                                        vec 0)))) =
                    (?xx.
                         xx$3 = (real_of_num 0) /\
                         (?h.
                              real_le (real_of_num 0) h /\
                              vector_sub x xx =
                              h % vector_neg (basis 3))) [210]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [RIGHT_AND_EXISTS_THM]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,209;
                    (?u.
                         (!x.
                              x IN {v1, v2, v3, w}
                              ==> w = x
                              ==> real_le (real_of_num 0) (u x)) /\
                         sum {v1, v2, v3, w} u = (real_of_num 1) /\
                         vsum {v1, v2, v3, w} (\x. u x % x) = x) =
                    (?xx h.
                         xx$3 = (real_of_num 0) /\
                         real_le (real_of_num 0) h /\
                         vector_sub x xx = h % vector_neg (basis 3)) [211] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [AFFINE_HULL_FINITE_STEP_GEN;
  REAL_LE_ADD;
  FINITE_INSERT;
  CONJUNCT1 FINITE_RULES;
  REAL_ARITH (parse_term "&0 <= x / &2 <=> &0 <= x");
  RIGHT_EXISTS_AND_THM]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,210;
                    (?u.
                         (!x.
                              x IN {v1, v2, v3, w}
                              ==> x IN {w}
                              ==> real_le (real_of_num 0) (u x)) /\
                         sum {v1, v2, v3, w} u = (real_of_num 1) /\
                         vsum {v1, v2, v3, w} (\x. u x % x) = x) =
                    (?xx h.
                         xx$3 = (real_of_num 0) /\
                         real_le (real_of_num 0) h /\
                         vector_sub x xx = h % vector_neg (basis 3)) [212]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "x IN {a} <=> a = x")]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,211;
                    (?u.
                         (!x.
                              x IN {v1, v2, v3} UNION {w}
                              ==> x IN {w}
                              ==> real_le (real_of_num 0) (u x)) /\
                         sum ({v1, v2, v3} UNION {w}) u =
                         (real_of_num 1) /\
                         vsum ({v1, v2, v3} UNION {w}) (\x. u x % x) =
                         x) =
                    (?xx h.
                         xx$3 = (real_of_num 0) /\
                         real_le (real_of_num 0) h /\
                         vector_sub x xx = h % vector_neg (basis 3)) [213]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "{a,b,c} UNION {d} = {a,b,c,d}")]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,212;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [aff_ge_def; IN_AFFSIGN; sgn_ge]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,213;
                  vector_norm (vector_neg (basis 3 :real^3)) =
                  (real_of_num 1) /\
                  (!x.
                       (x IN aff_ge {v1, v2, v3} {w}) =
                       (?xx h.
                            xx IN affine hull {v1, v2, v3} /\
                            real_le (real_of_num 0) h /\
                            vector_sub x xx =
                            h % vector_neg (basis 3 :real^3))) /\
                  (!x y.
                       x IN affine hull {v1, v2, v3} /\
                       y IN affine hull {v1, v2, v3}
                       ==> vector_neg (basis 3 :real^3) dot
                           vector_sub x y =
                           (real_of_num 0)) [214] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [NORM_BASIS;
  DIMINDEX_3;
  ARITH;
  IN_ELIM_THM;
  DOT_BASIS;
  NORM_NEG;
  DOT_LNEG;
  DIMINDEX_3;
  ARITH;
  VECTOR_SUB_COMPONENT;
  REAL_SUB_REFL;
  REAL_NEG_0]),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,146;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "--(basis 3):real^3")),4,11,10,9,8,7,6,16,15,14,13,26,47,75,145,214;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_ASSUM
  ((o) DISJ_CASES_TAC
     (MATCH_MP (REAL_ARITH (parse_term "~(x = &0) ==> &0 < x \\/ &0 < --x"))))),4,11,10,9,8,7,6,16,15,14,13,26,47,75,76,144;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "affine hull {v1,v2,v3} = {z:real^3 | z$3 = &0}")
  ASSUME_TAC),4,11,10,9,8,7,6,16,15,14,13,26,47,73,74;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(vec 0:real^3) IN affine hull {v1,v2,v3}")
  ASSUME_TAC),4,11,10,9,8,7,6,16,15,14,13,26,45,46;
          ?n.
              vector_norm n = (real_of_num 1) /\
              (!x.
                   (x IN aff_ge {v1, v2, v3} {w}) =
                   (?xx h.
                        xx IN affine hull {v1, v2, v3} /\
                        real_le (real_of_num 0) h /\
                        vector_sub x xx = h % n)) /\
              (!x y.
                   x IN affine hull {v1, v2, v3} /\
                   y IN affine hull {v1, v2, v3}
                   ==> n dot vector_sub x y = (real_of_num 0)) [215]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~((w:real^3)$3 = &0)") ASSUME_TAC),4,11,10,9,8,7,6,16,15,14,13,24,25;
          ?n.
              vector_norm (vector_sub n (vec 0)) = (real_of_num 1) /\
              (!x.
                   (x IN aff_ge {v1, v2, v3} {w}) =
                   (?xx h.
                        xx IN affine hull {v1, v2, v3} /\
                        real_le (real_of_num 0) h /\
                        vector_sub x xx = h % vector_sub n (vec 0))) /\
              (!x y.
                   x IN affine hull {v1, v2, v3} /\
                   y IN affine hull {v1, v2, v3}
                   ==> vector_sub n (vec 0) dot vector_sub x y =
                       (real_of_num 0)) [216]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_SUB_RZERO]),4,11,10,9,8,7,6,16,15,14,13,215;
          ?n' n.
              vector_norm (vector_sub n n') = (real_of_num 1) /\
              (!x.
                   (x IN aff_ge {v1, v2, v3} {w}) =
                   (?xx h.
                        xx IN affine hull {v1, v2, v3} /\
                        real_le (real_of_num 0) h /\
                        vector_sub x xx = h % vector_sub n n')) /\
              (!x y.
                   x IN affine hull {v1, v2, v3} /\
                   y IN affine hull {v1, v2, v3}
                   ==> vector_sub n n' dot vector_sub x y =
                       (real_of_num 0)) [217]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "vec 0:real^3")),4,11,10,9,8,7,6,16,15,14,13,216;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),4,11,10,9,8,7,6,16,15,14,13,217;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,11,10,9,8,7,6,12;
      (v1$3 = (real_of_num 0) /\
       v2$3 = (real_of_num 0) /\
       v3$3 = (real_of_num 0)) /\
      ~coplanar {v1, v2, v3, w}
      ==> (?n n'.
               vector_norm (vector_sub n n') = (real_of_num 1) /\
               (!x.
                    (x IN aff_ge {v1, v2, v3} {w}) =
                    (?xx h.
                         xx IN affine hull {v1, v2, v3} /\
                         real_le (real_of_num 0) h /\
                         vector_sub x xx = h % vector_sub n n')) /\
               (!x y.
                    x IN affine hull {v1, v2, v3} /\
                    y IN affine hull {v1, v2, v3}
                    ==> vector_sub n n' dot vector_sub x y =
                        (real_of_num 0))) [218] by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY
  (fun t ->
     thenl_ (ASM_CASES_TAC t)
       [ASM_REWRITE_TAC [INSERT_AC; COPLANAR_3]; ALL_TAC])
  [parse_term "v1:real^3 = v2";
  parse_term "v1:real^3 = v3";
  parse_term "v2:real^3 = v3";
  parse_term "v1:real^3 = w";
  parse_term "v2:real^3 = w";
  parse_term "v3:real^3 = w"]),4,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INSERT_SUBSET; EMPTY_SUBSET; IN_ELIM_THM]),4,218;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3;
  !v1 v2 v3 w.
      plane {(z :real^3) | (z :real^3)$3 = (real_of_num 0)} /\
      {v1, v2, v3} SUBSET
      {(z :real^3) | (z :real^3)$3 = (real_of_num 0)} /\
      ~coplanar {v1, v2, v3, w}
      ==> (?n n'.
               vector_norm (vector_sub n n') = (real_of_num 1) /\
               (!x.
                    (x IN aff_ge {v1, v2, v3} {w}) =
                    (?xx h.
                         xx IN affine hull {v1, v2, v3} /\
                         real_le (real_of_num 0) h /\
                         vector_sub x xx = h % vector_sub n n')) /\
               (!x y.
                    {x, y} SUBSET affine hull {v1, v2, v3}
                    ==> vector_sub n n' dot vector_sub x y =
                        (real_of_num 0))) [219]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEOM_HORIZONTAL_PLANE_TAC (parse_term "p:real^3->bool")),219;
|miz}));;

let THEOREM = Miz3_inline.prove
 (`!v1 v2 v3 w:real^3.
     ~coplanar {v1, v2, v3, w}
     ==> (?nor. norm nor = &1 /\
                (!x. x IN aff_ge {v1, v2, v3} {w} <=>
                     (?xx h.
                          xx IN affine hull {v1, v2, v3} /\
                          &0 <= h /\
                          x = xx + h % nor)) /\
                (!x y.
                     {x, y} SUBSET affine hull {v1, v2, v3}
                     ==> nor dot (x - y) = &0))`,
  ("@binding:Multivariate/wlog_examples.ml:726:4:THEOREM:0", {miz|!(v1:real^3) v2 v3 w. (~coplanar {v1, v2, v3, w}
==> (exists nor.
         norm nor = &1 /\
         (forall x.
              x IN aff_ge {v1, v2, v3} {w} <=>
              (exists xx h.
                   xx IN affine hull {v1, v2, v3} /\
                   &0 <= h /\
                   x = xx + h % nor)) /\
         (forall x y.
              {x, y} SUBSET affine hull {v1, v2, v3}
              ==> nor dot (x - y) = &0)))
proof
  let v1 v2 v3 w be real^3;
  assume ~coplanar {v1, v2, v3, w} [hyp];
  exists p. plane p /\ {v1, v2, v3} SUBSET p [sufficient4]
  proof
    take affine hull {v1, v2, v3};
  qed by (REWRITE_TAC [HULL_SUBSET; plane] THEN ASM_MESON_TAC [NOT_COPLANAR_NOT_COLLINEAR]), hyp;
  exists p. plane p /\ {v1, v2, v3} SUBSET p /\ ~coplanar {v1, v2, v3, w} [sufficient3] by ASM_REWRITE_TAC [], hyp, sufficient4;
  exists nor b.
      norm (nor - b) = &1 /\
      (forall x.
           x IN aff_ge {v1, v2, v3} {w} <=>
           (exists xx h.
                xx IN affine hull {v1, v2, v3} /\
                &0 <= h /\
                x - xx = h % (nor - b))) /\
      (forall x y.
           {x, y} SUBSET affine hull {v1, v2, v3}
           ==> (nor - b) dot (x - y) = &0) [sufficient2] by MATCH_MP_TAC LEMMA, sufficient3;
  exists nor.
      norm nor = &1 /\
      (forall x.
           x IN aff_ge {v1, v2, v3} {w} <=>
           (exists xx h.
                xx IN affine hull {v1, v2, v3} /\
                &0 <= h /\
                x - xx = h % nor)) /\
      (forall x y.
           {x, y} SUBSET affine hull {v1, v2, v3}
           ==> nor dot (x - y) = &0) [sufficient] by MATCH_MP_TAC (MESON [] `(?a b. P(a - b)) ==> ?a:real^3. P a`), sufficient2;
qed by ONCE_REWRITE_TAC
  [VECTOR_ARITH `x:real^3 = y + h % z <=> x - y = h % z`], sufficient;
|miz}));;

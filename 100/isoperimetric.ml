(* ========================================================================= *)
(* The isoperimetric inequality.                                             *)
(* ========================================================================= *)

needs "Multivariate/cauchy.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/green.ml";;

(* ------------------------------------------------------------------------- *)
(* A few lemmas to switch between views of a convex curve.                   *)
(* ------------------------------------------------------------------------- *)

let lemma1 = Miz3_inline.prove
 (`!g:real^1->real^2.
        simple_path g /\ pathfinish g = pathstart g /\
        convex(inside(path_image g))
        ==> convex hull (path_image g) = closure(inside(path_image g))`,
  ("@binding:100/isoperimetric.ml:13:4:lemma1:0", {miz|!(g:real^1->real^2). (simple_path g /\
pathfinish g = pathstart g /\
convex (inside (path_image g))
==> convex hull path_image g = closure (inside (path_image g)))
proof
  let g be real^1->real^2;
  assume simple_path g /\
  pathfinish g = pathstart g /\
  convex (inside (path_image g)) [hyp];
  convex hull path_image g SUBSET closure (inside (path_image g)) /\
  closure (inside (path_image g)) SUBSET convex hull path_image g [sufficient]
  proof
    thus convex hull path_image g SUBSET closure (inside (path_image g))
    proof
      path_image g SUBSET
      frontier (inside (path_image g)) UNION interior (inside (path_image g)) [sufficient7] by (ASM_SIMP_TAC [JORDAN_INSIDE_OUTSIDE] THEN SET_TAC []), hyp;
      path_image g SUBSET closure (inside (path_image g)) [sufficient6] by REWRITE_TAC [GSYM FRONTIER_UNION_INTERIOR], sufficient7;
      path_image g SUBSET closure (inside (path_image g)) /\
      convex (closure (inside (path_image g))) [sufficient5] by ASM_SIMP_TAC [CONVEX_CLOSURE], hyp, sufficient6;
    qed by MATCH_MP_TAC HULL_MINIMAL, sufficient5;
    thus closure (inside (path_image g)) SUBSET convex hull path_image g
    proof
      compact (convex hull path_image g) [sufficient4] by ASM_SIMP_TAC [COMPACT_CONVEX_HULL; COMPACT_PATH_IMAGE; SIMPLE_PATH_IMP_PATH], hyp;
      closed (convex hull path_image g) [sufficient3] by MATCH_MP_TAC COMPACT_IMP_CLOSED, sufficient4;
      inside (path_image g) SUBSET convex hull path_image g /\
      closed (convex hull path_image g) [sufficient2] by REWRITE_TAC [INSIDE_SUBSET_CONVEX_HULL], sufficient3;
    qed by MATCH_MP_TAC CLOSURE_MINIMAL, sufficient2;
  end;
qed by MATCH_MP_TAC SUBSET_ANTISYM, sufficient;
|miz}));;

let lemma2 = Miz3_inline.prove
 (`!g:real^1->real^2.
        simple_path g /\ pathfinish g = pathstart g /\
        convex(inside(path_image g))
        ==> frontier(convex hull (path_image g)) = path_image g`,
  ("@binding:100/isoperimetric.ml:28:4:lemma2:0", {miz|!(g:real^1->real^2). (simple_path g /\
pathfinish g = pathstart g /\
convex (inside (path_image g))
==> frontier (convex hull path_image g) = path_image g)
proof
  let g be real^1->real^2;
  assume simple_path g /\
  pathfinish g = pathstart g /\
  convex (inside (path_image g)) [hyp];
qed by ASM_SIMP_TAC [lemma1; FRONTIER_CLOSURE_CONVEX; JORDAN_INSIDE_OUTSIDE], hyp;
|miz}));;

let lemma3 = Miz3_inline.prove
 (`!g:real^1->real^2.
        simple_path g /\
        pathfinish g = pathstart g /\
        path_image g SUBSET frontier (convex hull path_image g)
        ==> frontier (convex hull path_image g) = path_image g`,
  ("@binding:100/isoperimetric.ml:36:4:lemma3:0", {miz|!(g:real^1->real^2). (simple_path g /\
pathfinish g = pathstart g /\
path_image g SUBSET frontier (convex hull path_image g)
==> frontier (convex hull path_image g) = path_image g)
proof
  let g be real^1->real^2;
  assume simple_path g /\
  pathfinish g = pathstart g /\
  path_image g SUBSET frontier (convex hull path_image g) [hyp];
  now [sufficient2]
    assume path_image g PSUBSET frontier (convex hull path_image g) [hyp2];
    thus false
    proof
      ~(inside (path_image g) = {}) [first] by ASM_MESON_TAC [JORDAN_INSIDE_OUTSIDE], hyp, hyp2;
      ~(inside (path_image g) = {}) ==> false [second]
      proof
        exists s. convex s /\ path_image g PSUBSET frontier s [sufficient4] by ASM_MESON_TAC [CONVEX_CONVEX_HULL], hyp, hyp2;
        inside (path_image g) = {} [sufficient3] by MATCH_MP_TAC EMPTY_INSIDE_PSUBSET_CONVEX_FRONTIER, sufficient4;
      qed by REWRITE_TAC [], sufficient3;
    qed by SUBGOAL_THEN `~(inside(path_image g):real^2->bool = {})` MP_TAC, hyp, hyp2, first, second;
  end;
  ~(path_image g PSUBSET frontier (convex hull path_image g)) [sufficient] by DISCH_TAC, hyp, sufficient2;
qed by ASM_REWRITE_TAC
  [SET_RULE `t = s <=> s SUBSET t /\ ~(s PSUBSET t)`], hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Part 1: The Wirtinger inequality.                                         *)
(* ------------------------------------------------------------------------- *)

let REAL_HOELDER_BOUND_2 = Miz3_inline.prove
 (`!f s. real_measurable s /\
         f real_measurable_on s /\
         (\x. f x pow 2) real_integrable_on s
         ==> (real_integral s f) pow 2
             <= real_measure s * real_integral s (\x. f x pow 2)`,
  ("@binding:100/isoperimetric.ml:54:4:REAL_HOELDER_BOUND_2:0", {miz|forall f s.
    real_measurable s /\
    f real_measurable_on s /\
    (\x. f x pow 2) real_integrable_on s
    ==> real_integral s f pow 2 <=
        real_measure s * real_integral s (\x. f x pow 2)
proof
  let f be real->real;
  let s be real->bool;
  assume real_measurable s /\
  f real_measurable_on s /\
  (\x. f x pow 2) real_integrable_on s [hyp];
  real_measurable s [part] by MESON_TAC, hyp;
  f real_measurable_on s [part2] by MESON_TAC, hyp;
  (\x. f x pow 2) real_integrable_on s [part3] by MESON_TAC, hyp;
  (\x. lift (f (drop x) pow 2)) integrable_on IMAGE lift s
  ==> f absolutely_real_integrable_on s /\
      drop (integral (IMAGE lift s) (\x. lift (f (drop x)))) pow 2 <=
      measure (IMAGE lift s) *
      abs (drop (integral (IMAGE lift s) (\x. lift (f (drop x) pow 2))))
  ==> real_integral s f pow 2 <=
      real_measure s * real_integral s (\x. f x pow 2) [sufficient6]
  proof
    assume (\x. lift (f (drop x) pow 2)) integrable_on IMAGE lift s [hyp2];
    now [sufficient7]
      assume f absolutely_real_integrable_on s [hyp3];
      thus drop (integral (IMAGE lift s) (\x. lift (f (drop x)))) pow 2 <=
      measure (IMAGE lift s) *
      abs (drop (integral (IMAGE lift s) (\x. lift (f (drop x) pow 2))))
      ==> real_integral s f pow 2 <=
          real_measure s * real_integral s (\x. f x pow 2)
      proof
        (\x. lift (f (drop x) pow 2)) integrable_on IMAGE lift s /\
        (forall x.
             x IN IMAGE lift s ==> &0 <= drop ((\x. lift (f (drop x) pow 2)) x)) [sufficient15] by ASM_REWRITE_TAC [LIFT_DROP; REAL_LE_POW_2], hyp2;
        &0 <= drop (integral (IMAGE lift s) (\x. lift (f (drop x) pow 2))) [sufficient14] by MATCH_MP_TAC INTEGRAL_DROP_POS, sufficient15;
        abs (drop (integral (IMAGE lift s) (\x. lift (f (drop x) pow 2)))) <=
        drop (integral (IMAGE lift s) (\x. lift (f (drop x) pow 2))) [sufficient13] by REWRITE_TAC [REAL_ARITH `abs x <= x <=> &0 <= x`], sufficient14;
        &0 <= real_measure s /\
        abs (drop (integral (IMAGE lift s) (\x. lift (f (drop x) pow 2)))) <=
        drop (integral (IMAGE lift s) (\x. lift (f (drop x) pow 2))) [sufficient12] by ASM_SIMP_TAC [REAL_MEASURE_POS_LE], part, part2, hyp2, hyp3, sufficient13;
        real_measure s *
        abs (drop (integral (IMAGE lift s) (\x. lift (f (drop x) pow 2)))) <=
        real_measure s *
        drop (integral (IMAGE lift s) (\x. lift (f (drop x) pow 2))) [sufficient11] by MATCH_MP_TAC REAL_LE_LMUL, sufficient12;
        drop (integral (IMAGE lift s) (\x. lift (f (drop x)))) pow 2 <=
        real_measure s *
        abs (drop (integral (IMAGE lift s) (\x. lift (f (drop x) pow 2))))
        ==> drop (integral (IMAGE lift s) (\x. lift (f (drop x)))) pow 2 <=
            real_measure s *
            drop (integral (IMAGE lift s) (\x. lift (f (drop x) pow 2))) [sufficient10] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] REAL_LE_TRANS), sufficient11;
        drop (integral (IMAGE lift s) (\x. lift (f (drop x)))) pow 2 <=
        measure (IMAGE lift s) *
        abs (drop (integral (IMAGE lift s) (\x. lift (f (drop x) pow 2))))
        ==> drop (integral (IMAGE lift s) (\x. lift (f (drop x)))) pow 2 <=
            real_measure s *
            drop (integral (IMAGE lift s) (\x. lift (f (drop x) pow 2))) [sufficient9] by REWRITE_TAC [GSYM REAL_MEASURE_MEASURE], sufficient10;
        drop (integral (IMAGE lift s) (\x. lift (f (drop x)))) pow 2 <=
        measure (IMAGE lift s) *
        abs (drop (integral (IMAGE lift s) (\x. lift (f (drop x) pow 2))))
        ==> drop (integral (IMAGE lift s) (lift o f o drop)) pow 2 <=
            real_measure s * real_integral s (\x. f x pow 2) [sufficient8] by ASM_SIMP_TAC [REAL_INTEGRAL; REAL_INTEGRABLE_ON; o_DEF], part, part2, hyp2, hyp3, sufficient9;
      qed by ASM_SIMP_TAC [REAL_INTEGRAL; ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE], part, part2, hyp2, hyp3, sufficient8;
    end;
  qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), part, part2, hyp2, sufficient7;
  lift o (\x. f x pow 2) o drop integrable_on IMAGE lift s
  ==> ((\x. lift (norm ((lift o f o drop) x) pow 2)) integrable_on
       IMAGE lift s
       ==> f absolutely_real_integrable_on s /\
           norm (integral (IMAGE lift s) (lift o f o drop)) pow 2 <=
           measure (IMAGE lift s) *
           norm
           (integral (IMAGE lift s)
           (\x. lift (norm ((lift o f o drop) x) pow 2))))
  ==> real_integral s f pow 2 <=
      real_measure s * real_integral s (\x. f x pow 2) [sufficient5] by SIMP_TAC [o_DEF; NORM_1; LIFT_DROP; REAL_POW2_ABS], part, part2, sufficient6;
  ((\x. lift (norm ((lift o f o drop) x) pow 2)) integrable_on
   IMAGE lift s
   ==> f absolutely_real_integrable_on s /\
       norm (integral (IMAGE lift s) (lift o f o drop)) pow 2 <=
       measure (IMAGE lift s) *
       norm
       (integral (IMAGE lift s)
       (\x. lift (norm ((lift o f o drop) x) pow 2))))
  ==> real_integral s f pow 2 <=
      real_measure s * real_integral s (\x. f x pow 2) [sufficient4] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [REAL_INTEGRABLE_ON])), part, part2, part3, sufficient5;
  (measurable (IMAGE lift s) /\
   lift o f o drop measurable_on IMAGE lift s /\
   (\x. lift (norm ((lift o f o drop) x) pow 2)) integrable_on
   IMAGE lift s
   ==> lift o f o drop absolutely_integrable_on IMAGE lift s /\
       norm (integral (IMAGE lift s) (lift o f o drop)) pow 2 <=
       measure (IMAGE lift s) *
       norm
       (integral (IMAGE lift s)
       (\x. lift (norm ((lift o f o drop) x) pow 2))))
  ==> real_integral s f pow 2 <=
      real_measure s * real_integral s (\x. f x pow 2) [sufficient3] by ASM_REWRITE_TAC
    [GSYM real_measurable_on;
    GSYM REAL_MEASURABLE_MEASURABLE;
    GSYM ABSOLUTELY_REAL_INTEGRABLE_ON], part, part2, part3, sufficient4;
  (measurable (IMAGE lift s) /\
   lift o f o drop IN lspace (IMAGE lift s) (&2)
   ==> lift o f o drop absolutely_integrable_on IMAGE lift s /\
       norm (integral (IMAGE lift s) (lift o f o drop)) rpow &2 <=
       measure (IMAGE lift s) rpow &1 *
       norm
       (integral (IMAGE lift s)
       (\x. lift (norm ((lift o f o drop) x) rpow &2))))
  ==> real_integral s f pow 2 <=
      real_measure s * real_integral s (\x. f x pow 2) [sufficient2] by ASM_REWRITE_TAC [lspace; IN_ELIM_THM; RPOW_POW; REAL_POW_1], part, part2, part3, sufficient3;
  (&1 <= &2 /\
   measurable (IMAGE lift s) /\
   lift o f o drop IN lspace (IMAGE lift s) (&2)
   ==> lift o f o drop absolutely_integrable_on IMAGE lift s /\
       norm (integral (IMAGE lift s) (lift o f o drop)) rpow &2 <=
       measure (IMAGE lift s) rpow (&2 - &1) *
       norm
       (integral (IMAGE lift s)
       (\x. lift (norm ((lift o f o drop) x) rpow &2))))
  ==> real_integral s f pow 2 <=
      real_measure s * real_integral s (\x. f x pow 2) [sufficient] by CONV_TAC REAL_RAT_REDUCE_CONV, part, part2, part3, sufficient2;
qed by MP_TAC
  (ISPECL
     [`lift o f o drop`;
     `IMAGE lift s`;
     `&2`] HOELDER_BOUND), part, part2, part3, sufficient;
|miz}));;

let WIRTINGER_INEQUALITY = Miz3_inline.prove
 (`!f f'.
        (!x. x IN real_interval[&0,&2 * pi]
             ==> (f' has_real_integral (f x - f(&0))) (real_interval[&0,x])) /\
        f(&2 * pi) = f(&0) /\
        (f has_real_integral &0) (real_interval[&0,&2 * pi]) /\
        (\x. f'(x) pow 2) real_integrable_on real_interval[&0,&2 * pi]
        ==> (\x. f(x) pow 2) real_integrable_on real_interval[&0,&2 * pi] /\
            real_integral (real_interval[&0,&2 * pi]) (\x. f(x) pow 2) <=
            real_integral (real_interval[&0,&2 * pi]) (\x. f'(x) pow 2) /\
            (real_integral (real_interval[&0,&2 * pi]) (\x. f(x) pow 2) =
             real_integral (real_interval[&0,&2 * pi]) (\x. f'(x) pow 2)
             ==> ?c a. !x. x IN real_interval[&0,&2 * pi]
                           ==> f x = c * sin(x - a))`,
  ("@binding:100/isoperimetric.ml:80:4:WIRTINGER_INEQUALITY:0", {miz|!f f'. ((forall x.
     x IN real_interval [&0,&2 * pi]
     ==> (f' has_real_integral f x - f (&0)) (real_interval [&0,x])) /\
f (&2 * pi) = f (&0) /\
(f has_real_integral &0) (real_interval [&0,&2 * pi]) /\
(\x. f' x pow 2) real_integrable_on real_interval [&0,&2 * pi]
==> (\x. f x pow 2) real_integrable_on real_interval [&0,&2 * pi] /\
    real_integral (real_interval [&0,&2 * pi]) (\x. f x pow 2) <=
    real_integral (real_interval [&0,&2 * pi]) (\x. f' x pow 2) /\
    (real_integral (real_interval [&0,&2 * pi]) (\x. f x pow 2) =
     real_integral (real_interval [&0,&2 * pi]) (\x. f' x pow 2)
     ==> (exists c a.
              forall x.
                  x IN real_interval [&0,&2 * pi]
                  ==> f x = c * sin (x - a)))) by then_
  (then_
     (then_
        (then_
           (thenl_
              (then_
                 (thenl_
                    (then_
                       (then_
                          (then_
                             (then_
                                (then_
                                   (thenl_
                                      (then_
                                         (thenl_
                                            (then_
                                               (thenl_
                                                  (then_
                                                     (then_
                                                        (then_
                                                           (then_
                                                              (thenl_
                                                                 (then_
                                                                    (
                                                                    thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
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
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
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
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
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
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (REPEAT
                                                                    GEN_TAC)
                                                                    STRIP_TAC)
                                                                    (SUBGOAL_THEN
                                                                    `f' real_integrable_on real_interval[&0,&2 * pi]`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    thenl_
                                                                    (then_
                                                                    (then_
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `&2 * pi`)))
                                                                    (REWRITE_TAC
                                                                    [HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL;
                                                                    IN_REAL_INTERVAL]))
                                                                    ANTS_TAC)
                                                                    [
                                                                    then_
                                                                    (MP_TAC
                                                                    PI_POS)
                                                                    REAL_ARITH_TAC;
                                                                    SIMP_TAC
                                                                    []];
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `f' absolutely_real_integrable_on real_interval[&0,&2 * pi]`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    ABSOLUTELY_REAL_INTEGRABLE_INTEGRABLE_BOUND)
                                                                    (EXISTS_TAC
                                                                    `\x. &1 + (f':real->real) x pow 2`))
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_INTEGRABLE_ADD;
                                                                    REAL_INTEGRABLE_CONST]))
                                                                    (X_GEN_TAC
                                                                    `x:real`))
                                                                    STRIP_TAC)
                                                                    (MP_TAC
                                                                    (SPEC
                                                                    `&1 - (f':real->real) x`
                                                                    REAL_LE_POW_2)))
                                                                    (MP_TAC
                                                                    (SPEC
                                                                    `&1 + (f':real->real) x`
                                                                    REAL_LE_POW_2)))
                                                                    REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `f real_continuous_on real_interval[&0,&2 * pi]`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    REAL_CONTINUOUS_ON_EQ)
                                                                    (EXISTS_TAC
                                                                    `\x. real_integral (real_interval [&0,x]) f' + f(&0)`))
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_INDEFINITE_INTEGRAL_CONTINUOUS_RIGHT;
                                                                    REAL_CONTINUOUS_ON_ADD;
                                                                    REAL_CONTINUOUS_ON_CONST]))
                                                                    (RULE_ASSUM_TAC
                                                                    (REWRITE_RULE
                                                                    [HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL])))
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_SUB_ADD]);
                                                                    ALL_TAC])
                                                                    (MATCH_MP_TAC
                                                                    (TAUT
                                                                    `p /\ (p ==> q) ==> p /\ q`)))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    REAL_INTEGRABLE_CONTINUOUS)
                                                                    (MATCH_MP_TAC
                                                                    REAL_CONTINUOUS_ON_POW))
                                                                    (ASM_REWRITE_TAC
                                                                    []);
                                                                    DISCH_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `?a. &0 <= a /\ a < pi /\ f (a + pi):real = f(a)`
                                                                    STRIP_ASSUME_TAC))
                                                                    [
                                                                    thenl_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `\x. (f:real->real)(x + pi) - f x`;
                                                                    `&0`;
                                                                    `pi`;
                                                                    `&0`]
                                                                    REAL_IVT_INCREASING))
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `\x. (f:real->real)(x + pi) - f x`;
                                                                    `&0`;
                                                                    `pi`;
                                                                    `&0`]
                                                                    REAL_IVT_DECREASING)))
                                                                    (ASM_SIMP_TAC
                                                                    [PI_POS_LE;
                                                                    REAL_ADD_LID;
                                                                    GSYM
                                                                    REAL_MUL_2]))
                                                                    (REWRITE_TAC
                                                                    [REAL_SUB_LE;
                                                                    REAL_ARITH
                                                                    `a - b <= &0 <=> a <= b`]))
                                                                    (MATCH_MP_TAC
                                                                    (TAUT
                                                                    `(q1 \/ q2) /\ p /\ (r ==> s)
      ==> (p /\ q1 ==> r) ==> (p /\ q2 ==> r) ==> s`)))
                                                                    (REWRITE_TAC
                                                                    [REAL_LE_TOTAL]))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    REAL_CONTINUOUS_ON_SUB)
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (GEN_REWRITE_TAC
                                                                    LAND_CONV
                                                                    [
                                                                    GSYM
                                                                    o_DEF])
                                                                    (MATCH_MP_TAC
                                                                    REAL_CONTINUOUS_ON_COMPOSE))
                                                                    (SIMP_TAC
                                                                    [REAL_CONTINUOUS_ON_ADD;
                                                                    REAL_CONTINUOUS_ON_ID;
                                                                    REAL_CONTINUOUS_ON_CONST]))
                                                                    (ONCE_REWRITE_TAC
                                                                    [REAL_ADD_SYM]))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    REAL_INTERVAL_TRANSLATION]);
                                                                    ALL_TAC])
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    REAL_CONTINUOUS_ON_SUBSET)))))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    (MP_TAC
                                                                    PI_POS))
                                                                    REAL_ARITH_TAC;
                                                                    REWRITE_TAC
                                                                    [IN_REAL_INTERVAL;
                                                                    LEFT_IMP_EXISTS_THM;
                                                                    REAL_SUB_0]])
                                                                    (X_GEN_TAC
                                                                    `a:real`))
                                                                    (ASM_CASES_TAC
                                                                    `a = pi`))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (ASM_REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    REAL_MUL_2])
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    ((o)
                                                                    ((o)
                                                                    ASSUME_TAC
                                                                    SYM) last)
                                                                    CONJUNCTS)))
                                                                    (EXISTS_TAC
                                                                    `&0:real`))
                                                                    (ASM_REWRITE_TAC
                                                                    [REAL_ADD_LID]))
                                                                    (REWRITE_TAC
                                                                    [REAL_LE_REFL;
                                                                    PI_POS]);
                                                                    then_
                                                                    (ASM_REWRITE_TAC
                                                                    [
                                                                    REAL_ARITH
                                                                    `a < pi <=> a <= pi /\ ~(a = pi)`])
                                                                    (ASM_MESON_TAC
                                                                    [])];
                                                                    ALL_TAC])
                                                                    (MAP_EVERY
                                                                    ABBREV_TAC
                                                                    [
                                                                    `g = \x. (f(x) - f(a)) pow 2 / tan(x - a)`;
                                                                    `g' = \x. f'(x) pow 2 - (f(x) - f(a)) pow 2 -
              (f'(x) - (f(x) - f(a)) / tan(x - a)) pow 2`]))
                                                                    (SUBGOAL_THEN
                                                                    `!c d. c <= d /\
          real_interval[c,d] SUBSET real_interval[&0,&2 * pi] /\
          (!x. x IN real_interval[c,d] ==> ~(sin(x - a) = &0))
          ==> (g' has_real_integral g d - g c) (real_interval[c,d])`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL;
                                                                    IN_REAL_INTERVAL])
                                                                    (REPEAT
                                                                    GEN_TAC))
                                                                    (DISCH_THEN
                                                                    (CONJUNCTS_THEN2
                                                                    ASSUME_TAC
                                                                    MP_TAC)))
                                                                    (ASM_REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    REAL_NOT_LE]))
                                                                    STRIP_TAC)
                                                                    (MAP_EVERY
                                                                    EXPAND_TAC
                                                                    ["g";
                                                                    "g'"]))
                                                                    (REWRITE_TAC
                                                                    [real_div]))
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `\x. ((f:real->real) x - f a) pow 2`;
                                                                    `\x. inv(tan(x - a))`;
                                                                    `\x. &2 * ((f:real->real) x - f a) * f' x`;
                                                                    `\x. --(inv(sin(x - a) pow 2))`;
                                                                    `c:real`;
                                                                    `d:real`]
                                                                    ABSOLUTE_REAL_INTEGRATION_BY_PARTS_SUM)))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    ANTS_TAC)
                                                                    [
                                                                    thenl_
                                                                    CONJ_TAC
                                                                    [
                                                                    thenl_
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
                                                                    (REWRITE_TAC
                                                                    [REAL_POW_2;
                                                                    REAL_ARITH
                                                                    `&2 * a * b = a * b + b * a`])
                                                                    (MATCH_MP_TAC
                                                                    ABSOLUTE_REAL_INTEGRATION_BY_PARTS_SUM))
                                                                    (ASM_REWRITE_TAC
                                                                    [
                                                                    REAL_ARITH
                                                                    `x - a - (c - a):real = x - c`]))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    ABSOLUTELY_REAL_INTEGRABLE_ON_SUBINTERVAL))))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    then_
                                                                    (then_
                                                                    (X_GEN_TAC
                                                                    `x:real`)
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    STRIP_TAC])
                                                                    (REWRITE_TAC
                                                                    [HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL]))
                                                                    (MATCH_MP_TAC
                                                                    (TAUT
                                                                    `p /\ (p ==> q) ==> p /\ q`)))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    REAL_INTEGRABLE_ON_SUBINTERVAL))))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    DISCH_TAC])
                                                                    (MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `f':real->real`;
                                                                    `&0:real`;
                                                                    `x:real`;
                                                                    `c:real`]
                                                                    REAL_INTEGRAL_COMBINE)))
                                                                    (SUBGOAL_THEN
                                                                    `(f' has_real_integral f c - f(&0)) (real_interval [&0,c]) /\
          (f' has_real_integral f x - f(&0)) (real_interval [&0,x])`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    CONJ_TAC
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC))
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    then_
                                                                    (SIMP_TAC
                                                                    [HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL])
                                                                    ASM_REAL_ARITH_TAC];
                                                                    thenl_
                                                                    (then_
                                                                    (then_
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
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [absolutely_real_integrable_on;
                                                                    REAL_ABS_NEG])
                                                                    (REWRITE_TAC
                                                                    [REAL_ABS_INV;
                                                                    REAL_ABS_POW;
                                                                    REAL_POW2_ABS]))
                                                                    (REWRITE_TAC
                                                                    [REAL_INTEGRABLE_NEG_EQ;
                                                                    CONJ_ASSOC]))
                                                                    (ONCE_REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    REAL_INTEGRABLE_NEG_EQ]))
                                                                    (REWRITE_TAC
                                                                    []))
                                                                    (MATCH_MP_TAC
                                                                    (TAUT
                                                                    `(q ==> p) /\ q ==> p /\ q`)))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `d:real`)))
                                                                    (ASM_REWRITE_TAC
                                                                    [IN_REAL_INTERVAL;
                                                                    REAL_LE_REFL]))
                                                                    (SIMP_TAC
                                                                    [HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL]);
                                                                    ALL_TAC])
                                                                    (X_GEN_TAC
                                                                    `x:real`))
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    STRIP_TAC)
                                                                    (MATCH_MP_TAC
                                                                    REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS))
                                                                    (ASM_REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    (X_GEN_TAC
                                                                    `y:real`))
                                                                    STRIP_TAC)
                                                                    (REWRITE_TAC
                                                                    [tan;
                                                                    REAL_INV_DIV;
                                                                    REAL_INV_INV]))
                                                                    REAL_DIFF_TAC)
                                                                    (MATCH_MP_TAC
                                                                    (TAUT
                                                                    `p /\ (p ==> q) ==> p /\ q`)))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC)
                                                                    ASM_REAL_ARITH_TAC;
                                                                    then_
                                                                    (MP_TAC
                                                                    (SPEC
                                                                    `y - a:real`
                                                                    SIN_CIRCLE))
                                                                    (CONV_TAC
                                                                    REAL_FIELD)]];
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `d:real`))
                                                                    CONJUNCT2))
                                                                    (ASM_REWRITE_TAC
                                                                    [IN_REAL_INTERVAL;
                                                                    REAL_LE_REFL]))
                                                                    (MATCH_MP_TAC
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    HAS_REAL_INTEGRAL_EQ)))
                                                                    (X_GEN_TAC
                                                                    `x:real`))
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    STRIP_TAC)
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `x:real`))))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (REWRITE_TAC
                                                                    [tan;
                                                                    real_div;
                                                                    REAL_INV_MUL;
                                                                    REAL_INV_INV]))
                                                                    (MP_TAC
                                                                    (SPEC
                                                                    `x - a:real`
                                                                    SIN_CIRCLE)))
                                                                    (CONV_TAC
                                                                    REAL_FIELD)];
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `g real_continuous_on real_interval[&0,&2 * pi]`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    thenl_
                                                                    (then_
                                                                    (then_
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
                                                                    (then_
                                                                    (then_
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
                                                                    (REWRITE_TAC
                                                                    [REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN])
                                                                    (X_GEN_TAC
                                                                    `c:real`))
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    STRIP_TAC)
                                                                    (EXPAND_TAC
                                                                    "g"))
                                                                    (REWRITE_TAC
                                                                    [tan;
                                                                    real_div;
                                                                    REAL_INV_MUL;
                                                                    REAL_INV_INV;
                                                                    REAL_MUL_ASSOC]))
                                                                    (MATCH_MP_TAC
                                                                    REAL_CONTINUOUS_MUL))
                                                                    CONJ_TAC)
                                                                    [ALL_TAC;
                                                                    then_
                                                                    (MATCH_MP_TAC
                                                                    REAL_DIFFERENTIABLE_IMP_CONTINUOUS_WITHINREAL)
                                                                    REAL_DIFFERENTIABLE_TAC])
                                                                    (ASM_CASES_TAC
                                                                    `sin(c - a) = &0`))
                                                                    [
                                                                    REWRITE_TAC
                                                                    [REAL_CONTINUOUS_WITHINREAL];
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    REAL_CONTINUOUS_MUL)
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    REAL_CONTINUOUS_POW)
                                                                    (MATCH_MP_TAC
                                                                    REAL_CONTINUOUS_SUB))
                                                                    (REWRITE_TAC
                                                                    [REAL_CONTINUOUS_CONST]))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (GEN_REWRITE_RULE
                                                                    I
                                                                    [REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN]))))
                                                                    (ASM_REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]);
                                                                    ALL_TAC])
                                                                    (MATCH_MP_TAC
                                                                    REAL_CONTINUOUS_INV_WITHINREAL))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (MATCH_MP_TAC
                                                                    REAL_DIFFERENTIABLE_IMP_CONTINUOUS_WITHINREAL))
                                                                    REAL_DIFFERENTIABLE_TAC])
                                                                    (ASM_REWRITE_TAC
                                                                    [REAL_INV_0;
                                                                    REAL_MUL_LZERO;
                                                                    REAL_MUL_RZERO]))
                                                                    (ONCE_REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    REALLIM_NULL_ABS]))
                                                                    (MATCH_MP_TAC
                                                                    REALLIM_TRANSFORM_EVENTUALLY))
                                                                    (EXISTS_TAC
                                                                    `\x. abs((f x - f c) pow 2 * inv(sin(x - c)))`))
                                                                    (REWRITE_TAC
                                                                    []))
                                                                    CONJ_TAC)
                                                                    [
                                                                    thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [EVENTUALLY_WITHINREAL])
                                                                    (EXISTS_TAC
                                                                    `&1:real`))
                                                                    (REWRITE_TAC
                                                                    [REAL_LT_01]))
                                                                    (X_GEN_TAC
                                                                    `x:real`))
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL;
                                                                    REAL_ABS_MUL]))
                                                                    STRIP_TAC)
                                                                    BINOP_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    AP_TERM_TAC
                                                                    (SUBGOAL_THEN
                                                                    `c = a \/ c = a + pi \/ a = &0 /\ c = &2 * pi`
                                                                    MP_TAC))
                                                                    [ALL_TAC;
                                                                    then_
                                                                    STRIP_TAC
                                                                    (ASM_REWRITE_TAC
                                                                    [])])
                                                                    (MATCH_MP_TAC
                                                                    (TAUT
                                                                    `(~p ==> F) ==> p`)))
                                                                    DISCH_TAC)
                                                                    (SUBGOAL_THEN
                                                                    `&0 < abs(c - a) /\ abs(c - a) < pi \/
          &0 < abs(--(c - a) + pi) /\ abs(--(c - a) + pi) < pi`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
                                                                    (MP_TAC
                                                                    PI_POS)
                                                                    ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (DISCH_THEN
                                                                    (DISJ_CASES_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (MATCH_MP
                                                                    SIN_POS_PI)))))
                                                                    (REWRITE_TAC
                                                                    [real_abs]))
                                                                    COND_CASES_TAC)
                                                                    (ASM_REWRITE_TAC
                                                                    [SIN_NEG;
                                                                    REAL_NEG_0;
                                                                    SIN_PERIODIC_PI;
                                                                    REAL_LT_REFL]);
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [REAL_ABS_INV])
                                                                    AP_TERM_TAC)
                                                                    (SUBST1_TAC
                                                                    (REAL_ARITH
                                                                    `x - a:real = (x - c) + (c - a)`)))
                                                                    (ASM_REWRITE_TAC
                                                                    [SIN_ADD;
                                                                    REAL_MUL_RZERO;
                                                                    REAL_ADD_RID]))
                                                                    (REWRITE_TAC
                                                                    [REAL_EQ_SQUARE_ABS]))
                                                                    (MP_TAC
                                                                    (SPEC
                                                                    `c - a:real`
                                                                    SIN_CIRCLE)))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (CONV_TAC
                                                                    REAL_RING)];
                                                                    ALL_TAC])
                                                                    (REWRITE_TAC
                                                                    [REALLIM_NULL_ABS]))
                                                                    (MATCH_MP_TAC
                                                                    REALLIM_NULL_COMPARISON))
                                                                    (EXISTS_TAC
                                                                    `\x. real_integral (real_segment[c,x]) (\x. f' x pow 2) *
          abs((x - c) / sin(x - c))`))
                                                                    (REWRITE_TAC
                                                                    []))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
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
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [EVENTUALLY_WITHINREAL])
                                                                    (EXISTS_TAC
                                                                    `&1:real`))
                                                                    (REWRITE_TAC
                                                                    [REAL_LT_01]))
                                                                    (X_GEN_TAC
                                                                    `x:real`))
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL;
                                                                    REAL_ABS_MUL;
                                                                    real_div]))
                                                                    STRIP_TAC)
                                                                    (REWRITE_TAC
                                                                    [REAL_MUL_ASSOC]))
                                                                    (MATCH_MP_TAC
                                                                    REAL_LE_RMUL))
                                                                    (REWRITE_TAC
                                                                    [REAL_ABS_POS]))
                                                                    (REWRITE_TAC
                                                                    [REAL_ABS_POW;
                                                                    REAL_POW2_ABS]))
                                                                    (MATCH_MP_TAC
                                                                    REAL_LE_TRANS))
                                                                    (EXISTS_TAC
                                                                    `(real_integral (real_interval[&0,x]) f' -
                   real_integral (real_interval[&0,c]) f') pow 2`))
                                                                    CONJ_TAC)
                                                                    [
                                                                    thenl_
                                                                    (SUBGOAL_THEN
                                                                    `(f' has_real_integral f c - f(&0)) (real_interval [&0,c]) /\
          (f' has_real_integral f x - f(&0)) (real_interval [&0,x])`
                                                                    MP_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    CONJ_TAC
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC))
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    then_
                                                                    (SIMP_TAC
                                                                    [HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL])
                                                                    ASM_REAL_ARITH_TAC];
                                                                    ALL_TAC])
                                                                    (MATCH_MP_TAC
                                                                    REAL_LE_TRANS))
                                                                    (EXISTS_TAC
                                                                    `(real_integral (real_segment[c,x]) f') pow 2`))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    REAL_LE_SQUARE_ABS])
                                                                    (REWRITE_TAC
                                                                    [REAL_SEGMENT_INTERVAL]))
                                                                    COND_CASES_TAC)
                                                                    [
                                                                    MATCH_MP_TAC
                                                                    (REAL_ARITH
                                                                    `y + z:real = x ==> abs(x - y) <= abs z`);
                                                                    MATCH_MP_TAC
                                                                    (REAL_ARITH
                                                                    `x + z:real = y ==> abs(x - y) <= abs z`)])
                                                                    (MATCH_MP_TAC
                                                                    REAL_INTEGRAL_COMBINE))
                                                                    (REPEAT
                                                                    (thenl_
                                                                    CONJ_TAC
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    REAL_INTEGRABLE_SUBINTERVAL)))))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (GEN_REWRITE_TAC
                                                                    RAND_CONV
                                                                    [REAL_MUL_SYM]))
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `f':real->real`;
                                                                    `real_segment[c,x]`]
                                                                    REAL_HOELDER_BOUND_2)))
                                                                    (REWRITE_TAC
                                                                    [REAL_MEASURABLE_REAL_SEGMENT]))
                                                                    (REWRITE_TAC
                                                                    [REAL_MEASURE_REAL_SEGMENT]))
                                                                    (DISCH_THEN
                                                                    MATCH_MP_TAC))
                                                                    CONJ_TAC)
                                                                    [
                                                                    MATCH_MP_TAC
                                                                    INTEGRABLE_IMP_REAL_MEASURABLE;
                                                                    ALL_TAC])
                                                                    (REWRITE_TAC
                                                                    [REAL_SEGMENT_INTERVAL]))
                                                                    COND_CASES_TAC)
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    REAL_INTEGRABLE_SUBINTERVAL)))))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (GEN_REWRITE_TAC
                                                                    LAND_CONV
                                                                    [
                                                                    REAL_ARITH
                                                                    `&0 = &0 * abs(inv(&1))`]))
                                                                    (MATCH_MP_TAC
                                                                    REALLIM_MUL))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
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
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [REALLIM_WITHINREAL])
                                                                    (X_GEN_TAC
                                                                    `e:real`))
                                                                    DISCH_TAC)
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `\x. (f':real->real) x pow 2`;
                                                                    `&0:real`;
                                                                    `&2 * pi`;
                                                                    `c:real`;
                                                                    `c:real`;
                                                                    `e:real`]
                                                                    REAL_INDEFINITE_INTEGRAL_CONTINUOUS)))
                                                                    (ASM_REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    (MATCH_MP_TAC
                                                                    MONO_EXISTS))
                                                                    (X_GEN_TAC
                                                                    `d:real`))
                                                                    STRIP_TAC)
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (X_GEN_TAC
                                                                    `x:real`))
                                                                    STRIP_TAC)
                                                                    (REWRITE_TAC
                                                                    [REAL_SUB_RZERO;
                                                                    REAL_SEGMENT_INTERVAL]))
                                                                    COND_CASES_TAC)
                                                                    [
                                                                    FIRST_X_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `c:real`;
                                                                    `x:real`]));
                                                                    FIRST_X_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `x:real`;
                                                                    `c:real`]))])
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_LT_IMP_LE;
                                                                    REAL_INTEGRAL_NULL;
                                                                    REAL_LE_REFL;
                                                                    REAL_SUB_REFL;
                                                                    REAL_ABS_0;
                                                                    REAL_SUB_RZERO]);
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    REALLIM_ABS)
                                                                    (ONCE_REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    REAL_INV_DIV]))
                                                                    (MATCH_MP_TAC
                                                                    REALLIM_INV))
                                                                    (CONV_TAC
                                                                    REAL_RAT_REDUCE_CONV))
                                                                    (MATCH_MP_TAC
                                                                    REALLIM_ATREAL_WITHINREAL))
                                                                    (MP_TAC
                                                                    REALLIM_SIN_OVER_X))
                                                                    (REWRITE_TAC
                                                                    [REALLIM_ATREAL;
                                                                    REAL_SUB_RZERO]))
                                                                    (MESON_TAC
                                                                    [])];
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `!c d. c <= d /\
          real_interval[c,d] SUBSET real_interval[&0,&2 * pi] /\
          (!x. x IN real_interval(c,d) ==> ~(sin(x - a) = &0))
          ==> (g' has_real_integral g d - g c) (real_interval[c,d])`
                                                                    MP_TAC))
                                                                    [
                                                                    thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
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
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL;
                                                                    IN_REAL_INTERVAL])
                                                                    (REPEAT
                                                                    GEN_TAC))
                                                                    (DISCH_THEN
                                                                    (CONJUNCTS_THEN2
                                                                    ASSUME_TAC
                                                                    MP_TAC)))
                                                                    (ASM_REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    REAL_NOT_LE]))
                                                                    STRIP_TAC)
                                                                    (SUBGOAL_THEN
                                                                    `g' absolutely_real_integrable_on real_interval[c,d]`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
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
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    ABSOLUTELY_REAL_INTEGRABLE_IMPROPER_SIMPLE)
                                                                    (SUBGOAL_THEN
                                                                    `(\x. f' x pow 2) absolutely_real_integrable_on
        real_interval[&0,&2 * pi] /\
        (\x. (f x - f a) pow 2) absolutely_real_integrable_on
        real_interval[&0,&2 * pi]`
                                                                    STRIP_ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    CONJ_TAC
                                                                    (MATCH_MP_TAC
                                                                    NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE))
                                                                    (ASM_REWRITE_TAC
                                                                    [REAL_LE_POW_2]))
                                                                    (MATCH_MP_TAC
                                                                    REAL_INTEGRABLE_CONTINUOUS))
                                                                    (MATCH_MP_TAC
                                                                    REAL_CONTINUOUS_ON_POW))
                                                                    (MATCH_MP_TAC
                                                                    REAL_CONTINUOUS_ON_SUB))
                                                                    (ASM_REWRITE_TAC
                                                                    [REAL_CONTINUOUS_ON_CONST]);
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `!u v. real_interval[u,v] SUBSET real_interval(c,d)
              ==> g' real_integrable_on real_interval[u,v]`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    `u:real`;
                                                                    `v:real`])
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    STRIP_TAC)
                                                                    [
                                                                    ASM_MESON_TAC
                                                                    [REAL_INTERVAL_EQ_EMPTY;
                                                                    REAL_INTEGRABLE_ON_EMPTY];
                                                                    ALL_TAC])
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `u:real`;
                                                                    `v:real`]))))
                                                                    (ASM_REWRITE_TAC
                                                                    [IN_REAL_INTERVAL;
                                                                    SUBSET_REAL_INTERVAL]))
                                                                    (REWRITE_TAC
                                                                    [HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL]))
                                                                    ANTS_TAC)
                                                                    [ALL_TAC;
                                                                    SIMP_TAC
                                                                    []])
                                                                    CONJ_TAC)
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    GEN_TAC)
                                                                    STRIP_TAC)
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (MATCH_MP_TAC
                                                                    (TAUT
                                                                    `p /\ (p ==> q) ==> p /\ q`)))
                                                                    CONJ_TAC)
                                                                    [
                                                                    thenl_
                                                                    (then_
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
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    `u:real`;
                                                                    `v:real`])
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    STRIP_TAC)
                                                                    [
                                                                    ASM_MESON_TAC
                                                                    [REAL_INTERVAL_EQ_EMPTY;
                                                                    ABSOLUTELY_REAL_INTEGRABLE_ON_EMPTY];
                                                                    ALL_TAC])
                                                                    (EXPAND_TAC
                                                                    "g'"))
                                                                    (REWRITE_TAC
                                                                    []))
                                                                    (MATCH_MP_TAC
                                                                    ABSOLUTELY_REAL_INTEGRABLE_SUB))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    ABSOLUTELY_REAL_INTEGRABLE_SUB)
                                                                    CONJ_TAC)
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    ABSOLUTELY_REAL_INTEGRABLE_ON_SUBINTERVAL)))))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    then_
                                                                    (MATCH_MP_TAC
                                                                    NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE)
                                                                    (ASM_REWRITE_TAC
                                                                    [REAL_LE_POW_2])])
                                                                    (MATCH_MP_TAC
                                                                    REAL_INTEGRABLE_EQ))
                                                                    (EXISTS_TAC
                                                                    `\x. (f':real->real) x pow 2 - (f x - f a) pow 2 - g' x`))
                                                                    (REWRITE_TAC
                                                                    []))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (EXPAND_TAC
                                                                    "g'")
                                                                    (REWRITE_TAC
                                                                    []))
                                                                    REAL_ARITH_TAC;
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REPEAT
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    REAL_INTEGRABLE_SUB)
                                                                    CONJ_TAC))
                                                                    (ASM_SIMP_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    (MATCH_MP_TAC
                                                                    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    ABSOLUTELY_REAL_INTEGRABLE_ON_SUBINTERVAL)))))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC];
                                                                    DISCH_TAC])
                                                                    (REWRITE_TAC
                                                                    [real_bounded;
                                                                    FORALL_IN_GSPEC]))
                                                                    (MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `\x. abs((g:real->real) x)`;
                                                                    `real_interval[&0,&2 * pi]`]
                                                                    REAL_CONTINUOUS_ATTAINS_SUP)))
                                                                    (ASM_REWRITE_TAC
                                                                    [REAL_COMPACT_INTERVAL;
                                                                    REAL_INTERVAL_EQ_EMPTY]))
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_CONTINUOUS_ON_ABS]))
                                                                    ANTS_TAC)
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (DISCH_THEN
                                                                    (X_CHOOSE_THEN
                                                                    `w:real`
                                                                    STRIP_ASSUME_TAC)))
                                                                    (EXISTS_TAC
                                                                    `&2 * abs(abs((g:real->real) w) +
                 real_integral (real_interval[&0,&2 * pi])
                               (\x. f' x pow 2))`))
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    `u:real`;
                                                                    `v:real`]))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    STRIP_TAC)
                                                                    [
                                                                    ASM_MESON_TAC
                                                                    [REAL_INTERVAL_EQ_EMPTY;
                                                                    REAL_INTEGRAL_EMPTY;
                                                                    REAL_ARITH
                                                                    `abs(&0):real <= &2 * abs x`];
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `(\x. f' x pow 2) absolutely_real_integrable_on
         real_interval[u,v] /\
         (\x. (f x - f a) pow 2) absolutely_real_integrable_on
         real_interval[u,v] /\
         g' absolutely_real_integrable_on real_interval[u,v]`
                                                                    STRIP_ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (ASM_SIMP_TAC
                                                                    [SUBSET_REAL_INTERVAL])
                                                                    CONJ_TAC)
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    ABSOLUTELY_REAL_INTEGRABLE_ON_SUBINTERVAL)))))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (MATCH_MP_TAC
                                                                    (REAL_ARITH
                                                                    `&0 <= x /\ x <= y ==> abs x <= y`)))
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_INTEGRAL_POS;
                                                                    REAL_ABS_POS;
                                                                    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE;
                                                                    ABSOLUTELY_REAL_INTEGRABLE_ABS]))
                                                                    (TRANS_TAC
                                                                    REAL_LE_TRANS
                                                                    `real_integral (real_interval [u,v]) (\x. &2 * f' x pow 2 - g' x)`))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    REAL_INTEGRAL_LE)
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_ABS_POS;
                                                                    ABSOLUTELY_REAL_INTEGRABLE_ABS;
                                                                    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE;
                                                                    ABSOLUTELY_REAL_INTEGRABLE_SUB;
                                                                    ABSOLUTELY_REAL_INTEGRABLE_LMUL]))
                                                                    (EXPAND_TAC
                                                                    "g'"))
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    (REPEAT
                                                                    STRIP_TAC))
                                                                    (MATCH_MP_TAC
                                                                    (REAL_ARITH
                                                                    `&0 <= x /\ &0 <= y /\ &0 <= z
          ==> abs(x - y - z) <= &2 * x - (x - y - z)`)))
                                                                    (REWRITE_TAC
                                                                    [REAL_LE_POW_2]);
                                                                    ALL_TAC])
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_INTEGRAL_SUB;
                                                                    REAL_INTEGRAL_LMUL;
                                                                    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE;
                                                                    ABSOLUTELY_REAL_INTEGRABLE_SUB;
                                                                    ABSOLUTELY_REAL_INTEGRABLE_LMUL]))
                                                                    (MATCH_MP_TAC
                                                                    (REAL_ARITH
                                                                    `x <= x' /\ abs(g) <= &2 * abs b
        ==> &2 * x - g <= &2 * abs(abs b + x')`)))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    REAL_INTEGRAL_SUBSET_LE)
                                                                    (ASM_SIMP_TAC
                                                                    [SUBSET_REAL_INTERVAL;
                                                                    REAL_LE_POW_2;
                                                                    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `(g' has_real_integral g v - g u) (real_interval[u,v])`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC)
                                                                    (ASM_REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    CONJ_TAC)
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    GEN_TAC)
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    STRIP_TAC)
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL])
                                                                    STRIP_TAC)
                                                                    (ASM_REWRITE_TAC
                                                                    [])])
                                                                    (MATCH_MP_TAC
                                                                    (REAL_ARITH
                                                                    `abs(x) <= a /\ abs(y) <= a ==> abs(x - y) <= &2 * a`)))
                                                                    CONJ_TAC)
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC))
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    then_
                                                                    (ASM_REWRITE_TAC
                                                                    [HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL])
                                                                    (ASM_SIMP_TAC
                                                                    [ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE])])
                                                                    (ASM_CASES_TAC
                                                                    `c:real = d`))
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_INTEGRAL_NULL;
                                                                    REAL_LE_REFL;
                                                                    REAL_SUB_REFL]))
                                                                    (SUBGOAL_THEN
                                                                    `c:real < d`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    ASM_REWRITE_TAC
                                                                    [REAL_LT_LE];
                                                                    ALL_TAC])
                                                                    (TRANS_TAC
                                                                    EQ_TRANS
                                                                    `real_integral (real_interval[c,(c+d) / &2]) g' +
      real_integral (real_interval[(c+d) / &2,d]) g'`))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (CONV_TAC
                                                                    SYM_CONV)
                                                                    (MATCH_MP_TAC
                                                                    REAL_INTEGRAL_COMBINE))
                                                                    (ASM_SIMP_TAC
                                                                    [ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (SUBST1_TAC
                                                                    (REAL_ARITH
                                                                    `(g:real->real) d - g c =
      (g((c + d) / &2) - g c) + (g d - g((c + d) / &2))`)))
                                                                    BINOP_TAC)
                                                                    (ONCE_REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    REAL_SUB_0]))
                                                                    [
                                                                    thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (SUBGOAL_THEN
                                                                    `(\x. real_integral(real_interval[x,(c + d) / &2]) g' -
             (g ((c + d) / &2) - g x))
         real_continuous_on (real_interval [c,(c + d) / &2])`
                                                                    MP_TAC)
                                                                    [
                                                                    thenl_
                                                                    (then_
                                                                    (REPEAT
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    REAL_CONTINUOUS_ON_SUB)
                                                                    CONJ_TAC))
                                                                    (REWRITE_TAC
                                                                    [REAL_CONTINUOUS_ON_CONST]))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    REAL_INDEFINITE_INTEGRAL_CONTINUOUS_LEFT)
                                                                    (MATCH_MP_TAC
                                                                    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    ABSOLUTELY_REAL_INTEGRABLE_ON_SUBINTERVAL)))))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    then_
                                                                    (then_
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    REAL_CONTINUOUS_ON_SUBSET))))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC];
                                                                    REWRITE_TAC
                                                                    [REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN]])
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `c:real`))))
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    ANTS_TAC)
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (REWRITE_TAC
                                                                    [REAL_CONTINUOUS_WITHINREAL]))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [
                                                                    TAUT
                                                                    `p /\ q /\ r ==> s <=> q ==> p /\ r ==> s`]
                                                                    REALLIM_UNIQUE)))))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (W
                                                                    ((o)
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (PART_MATCH
                                                                    ((o)
                                                                    lhand
                                                                    rand)
                                                                    TRIVIAL_LIMIT_WITHIN_REALINTERVAL))
                                                                    rand) snd))
                                                                    (REWRITE_TAC
                                                                    [IS_REALINTERVAL_INTERVAL;
                                                                    IN_REAL_INTERVAL]))
                                                                    ANTS_TAC)
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    DISCH_THEN
                                                                    SUBST1_TAC])
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (AP_TERM
                                                                    `(IN) ((c + d) / &2)`))))
                                                                    (REWRITE_TAC
                                                                    [IN_SING;
                                                                    IN_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    then_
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
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    REALLIM_EVENTUALLY)
                                                                    (REWRITE_TAC
                                                                    [EVENTUALLY_WITHINREAL]))
                                                                    (EXISTS_TAC
                                                                    `&1`))
                                                                    (REWRITE_TAC
                                                                    [REAL_LT_01]))
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    (X_GEN_TAC
                                                                    `x:real`))
                                                                    STRIP_TAC)
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `x:real`;
                                                                    `(c + d) / &2`]))))
                                                                    (REWRITE_TAC
                                                                    [HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL]))
                                                                    ANTS_TAC)
                                                                    [ALL_TAC;
                                                                    SIMP_TAC
                                                                    [REAL_SUB_REFL]])
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL;
                                                                    IN_REAL_INTERVAL]))
                                                                    (REPEAT
                                                                    (thenl_
                                                                    CONJ_TAC
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])))
                                                                    GEN_TAC)
                                                                    STRIP_TAC)
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC))
                                                                    ASM_REAL_ARITH_TAC];
                                                                    thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (SUBGOAL_THEN
                                                                    `(\x. real_integral(real_interval[(c + d) / &2,x]) g' -
             (g x - g((c + d) / &2)))
         real_continuous_on (real_interval [(c + d) / &2,d])`
                                                                    MP_TAC)
                                                                    [
                                                                    thenl_
                                                                    (then_
                                                                    (REPEAT
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    REAL_CONTINUOUS_ON_SUB)
                                                                    CONJ_TAC))
                                                                    (REWRITE_TAC
                                                                    [REAL_CONTINUOUS_ON_CONST]))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    REAL_INDEFINITE_INTEGRAL_CONTINUOUS_RIGHT)
                                                                    (MATCH_MP_TAC
                                                                    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    ABSOLUTELY_REAL_INTEGRABLE_ON_SUBINTERVAL)))))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    then_
                                                                    (then_
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    REAL_CONTINUOUS_ON_SUBSET))))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC];
                                                                    REWRITE_TAC
                                                                    [REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN]])
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `d:real`))))
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    ANTS_TAC)
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (REWRITE_TAC
                                                                    [REAL_CONTINUOUS_WITHINREAL]))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [
                                                                    TAUT
                                                                    `p /\ q /\ r ==> s <=> q ==> p /\ r ==> s`]
                                                                    REALLIM_UNIQUE)))))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (W
                                                                    ((o)
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (PART_MATCH
                                                                    ((o)
                                                                    lhand
                                                                    rand)
                                                                    TRIVIAL_LIMIT_WITHIN_REALINTERVAL))
                                                                    rand) snd))
                                                                    (REWRITE_TAC
                                                                    [IS_REALINTERVAL_INTERVAL;
                                                                    IN_REAL_INTERVAL]))
                                                                    ANTS_TAC)
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    DISCH_THEN
                                                                    SUBST1_TAC])
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (AP_TERM
                                                                    `(IN) ((c + d) / &2)`))))
                                                                    (REWRITE_TAC
                                                                    [IN_SING;
                                                                    IN_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    then_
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
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    REALLIM_EVENTUALLY)
                                                                    (REWRITE_TAC
                                                                    [EVENTUALLY_WITHINREAL]))
                                                                    (EXISTS_TAC
                                                                    `&1`))
                                                                    (REWRITE_TAC
                                                                    [REAL_LT_01]))
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    (X_GEN_TAC
                                                                    `x:real`))
                                                                    STRIP_TAC)
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `(c + d) / &2`;
                                                                    `x:real`]))))
                                                                    (REWRITE_TAC
                                                                    [HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL]))
                                                                    ANTS_TAC)
                                                                    [ALL_TAC;
                                                                    SIMP_TAC
                                                                    [REAL_SUB_REFL]])
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL;
                                                                    IN_REAL_INTERVAL]))
                                                                    (REPEAT
                                                                    (thenl_
                                                                    CONJ_TAC
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])))
                                                                    GEN_TAC)
                                                                    STRIP_TAC)
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC))
                                                                    ASM_REAL_ARITH_TAC]];
                                                                    ALL_TAC])
                                                                    (DISCH_THEN
                                                                    (fun th
                                                                    ->
                                                                    then_
                                                                    (then_
                                                                    (MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `a + pi`;
                                                                    `&2 * pi`]
                                                                    th))
                                                                    (MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `a:real`;
                                                                    `a + pi`]
                                                                    th)))
                                                                    (MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `&0:real`;
                                                                    `a:real`]
                                                                    th)))))
                                                                    (MATCH_MP_TAC
                                                                    (TAUT
                                                                    `p1 /\ p2 /\ p3 /\ (q1 /\ q2 /\ q3 ==> r)
    ==> (p1 ==> q1) ==> (p2 ==> q2) ==> (p3 ==> q3) ==> r`)))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL;
                                                                    IN_REAL_INTERVAL]))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REPEAT
                                                                    (thenl_
                                                                    CONJ_TAC
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC]))
                                                                    GEN_TAC)
                                                                    STRIP_TAC)
                                                                    (ONCE_REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    REAL_NEG_SUB]))
                                                                    (REWRITE_TAC
                                                                    [SIN_NEG;
                                                                    REAL_NEG_EQ_0]))
                                                                    (MATCH_MP_TAC
                                                                    REAL_LT_IMP_NZ))
                                                                    (MATCH_MP_TAC
                                                                    SIN_POS_PI))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REPEAT
                                                                    (thenl_
                                                                    CONJ_TAC
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC]))
                                                                    GEN_TAC)
                                                                    STRIP_TAC)
                                                                    (MATCH_MP_TAC
                                                                    REAL_LT_IMP_NZ))
                                                                    (MATCH_MP_TAC
                                                                    SIN_POS_PI))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REPEAT
                                                                    (thenl_
                                                                    CONJ_TAC
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC]))
                                                                    GEN_TAC)
                                                                    STRIP_TAC)
                                                                    (ONCE_REWRITE_TAC
                                                                    [
                                                                    REAL_ARITH
                                                                    `x - a = (x - (a + pi)) + pi`]))
                                                                    (REWRITE_TAC
                                                                    [SIN_PERIODIC_PI;
                                                                    REAL_NEG_EQ_0]))
                                                                    (MATCH_MP_TAC
                                                                    REAL_LT_IMP_NZ))
                                                                    (MATCH_MP_TAC
                                                                    SIN_POS_PI))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (DISCH_THEN
                                                                    (CONJUNCTS_THEN2
                                                                    MP_TAC
                                                                    ((o)
                                                                    MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [
                                                                    TAUT
                                                                    `p /\ q /\ r /\ s ==> t <=>
                        r /\ s ==> p /\ q ==> t`]
                                                                    HAS_REAL_INTEGRAL_COMBINE))))))
                                                                    ANTS_TAC)
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    IMP_CONJ_ALT]])
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [
                                                                    TAUT
                                                                    `p /\ q /\ r /\ s ==> t <=>
                        r /\ s ==> p /\ q ==> t`]
                                                                    HAS_REAL_INTEGRAL_COMBINE)))))
                                                                    ANTS_TAC)
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (REWRITE_TAC
                                                                    [
                                                                    REAL_ARITH
                                                                    `(a1 - a0) + (a2 - a1) + (a3 - a2):real = a3 - a0`]))
                                                                    (EXPAND_TAC
                                                                    "g"))
                                                                    (REWRITE_TAC
                                                                    []))
                                                                    (ASM_REWRITE_TAC
                                                                    [
                                                                    REAL_ARITH
                                                                    `&2 * pi - a = &0 - a + &2 * pi`]))
                                                                    (REWRITE_TAC
                                                                    [TAN_PERIODIC_NPI;
                                                                    REAL_SUB_REFL]))
                                                                    (MAP_EVERY
                                                                    UNDISCH_TAC
                                                                    [
                                                                    `(\x. f x pow 2) real_integrable_on real_interval[&0,&2 * pi]`;
                                                                    `(\x. f' x pow 2) real_integrable_on real_interval[&0,&2 * pi]`]))
                                                                    (REWRITE_TAC
                                                                    [real_integrable_on;
                                                                    LEFT_IMP_EXISTS_THM]))
                                                                    (REWRITE_TAC
                                                                    [RIGHT_IMP_FORALL_THM]))
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    `i':real`;
                                                                    `i:real`]))
                                                                    (GEN_REWRITE_TAC
                                                                    I
                                                                    [
                                                                    TAUT
                                                                    `p ==> q ==> r <=> p /\ q ==> p /\ q ==> r`]))
                                                                    (GEN_REWRITE_TAC
                                                                    ((o)
                                                                    LAND_CONV
                                                                    ONCE_DEPTH_CONV)
                                                                    [HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL]))
                                                                    STRIP_TAC)
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (MATCH_MP
                                                                    HAS_REAL_INTEGRAL_SUB))))
                                                                    (REWRITE_TAC
                                                                    [IMP_IMP]))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (MATCH_MP
                                                                    HAS_REAL_INTEGRAL_SUB))))
                                                                    (EXPAND_TAC
                                                                    "g'"))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    REAL_ARITH
                                                                    `x' pow 2 - x pow 2 - (x' pow 2 - (x - a) pow 2 - b):real =
    (a pow 2 + b) - (&2 * a) * x`]))
                                                                    (MP_TAC
                                                                    (ASSUME
                                                                    `(f has_real_integral &0) (real_interval [&0,&2 * pi])`)))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `&2 * (f:real->real) a`))
                                                                    (MATCH_MP
                                                                    HAS_REAL_INTEGRAL_LMUL))))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    IMP_CONJ_ALT]))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (MATCH_MP
                                                                    HAS_REAL_INTEGRAL_ADD))))
                                                                    (REWRITE_TAC
                                                                    [REAL_SUB_ADD;
                                                                    REAL_MUL_RZERO]))
                                                                    (DISCH_THEN
                                                                    (fun th
                                                                    ->
                                                                    then_
                                                                    CONJ_TAC
                                                                    (MP_TAC
                                                                    th))))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (GEN_REWRITE_TAC
                                                                    RAND_CONV
                                                                    [
                                                                    GSYM
                                                                    REAL_SUB_LE])
                                                                    (MATCH_MP_TAC
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ_ALT]
                                                                    HAS_REAL_INTEGRAL_POS)))
                                                                    (SIMP_TAC
                                                                    [REAL_LE_ADD;
                                                                    REAL_LE_POW_2]);
                                                                    ALL_TAC])
                                                                    (ASM_CASES_TAC
                                                                    `i':real = i`))
                                                                    (ASM_REWRITE_TAC
                                                                    [REAL_SUB_REFL]))
                                                                    (W
                                                                    ((o)
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (PART_MATCH
                                                                    ((o)
                                                                    lhand
                                                                    rand)
                                                                    HAS_REAL_INTEGRAL_NEGLIGIBLE_EQ))
                                                                    lhand)
                                                                    snd)))
                                                                    (SIMP_TAC
                                                                    [REAL_LE_ADD;
                                                                    REAL_LE_POW_2]))
                                                                    (DISCH_THEN
                                                                    SUBST1_TAC))
                                                                    (REWRITE_TAC
                                                                    [REAL_SOS_EQ_0]))
                                                                    (ASM_CASES_TAC
                                                                    `(f:real->real) a = &0`))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    [
                                                                    then_
                                                                    (POP_ASSUM
                                                                    SUBST_ALL_TAC)
                                                                    (REWRITE_TAC
                                                                    [REAL_SUB_RZERO;
                                                                    REAL_SUB_0]);
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [IN_GSPEC;
                                                                    REAL_NEGLIGIBLE_REAL_INTERVAL])
                                                                    (REWRITE_TAC
                                                                    [REAL_INTERVAL_EQ_EMPTY]))
                                                                    (MP_TAC
                                                                    PI_POS))
                                                                    REAL_ARITH_TAC])
                                                                    STRIP_TAC)
                                                                    (SUBGOAL_THEN
                                                                    `!u v. &0 <= u /\ u < v /\ v <= &2 * pi /\
          (!x. u < x /\ x < v ==> ~(sin(x - a) = &0))
          ==> ?c. !x. u <= x /\ x <= v ==> f(x) = c * sin(x - a)`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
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
                                                                    (thenl_
                                                                    (then_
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
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    `u:real`;
                                                                    `v:real`])
                                                                    STRIP_TAC)
                                                                    (SUBGOAL_THEN
                                                                    `?c. !x. u < x /\ x < v ==> f x = c * sin (x - a)`
                                                                    MP_TAC))
                                                                    [ALL_TAC;
                                                                    thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    MONO_EXISTS)
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    IN_REAL_INTERVAL]))
                                                                    GEN_TAC)
                                                                    DISCH_TAC)
                                                                    (MATCH_MP_TAC
                                                                    REAL_CONTINUOUS_AGREE_ON_CLOSURE_INTERVAL))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    REAL_CONTINUOUS_ON_SUBSET))))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN])
                                                                    (X_GEN_TAC
                                                                    `w:real`))
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    STRIP_TAC)
                                                                    (MATCH_MP_TAC
                                                                    REAL_DIFFERENTIABLE_IMP_CONTINUOUS_WITHINREAL))
                                                                    REAL_DIFFERENTIABLE_TAC]])
                                                                    (ASM_SIMP_TAC
                                                                    [
                                                                    REAL_FIELD
                                                                    `~(y = &0) ==> (x = c * y <=> x / y = c)`]))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    MESON []
                                                                    `(?c. !u. P u ==> f u = c) <=> (!u v. P u /\ P v ==> f u = f v)`]))
                                                                    (MATCH_MP_TAC
                                                                    REAL_WLOG_LT))
                                                                    (REWRITE_TAC
                                                                    []))
                                                                    CONJ_TAC)
                                                                    [
                                                                    MESON_TAC
                                                                    [];
                                                                    ALL_TAC])
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    `x:real`;
                                                                    `y:real`]))
                                                                    (REPEAT
                                                                    STRIP_TAC))
                                                                    (MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `f:real->real`;
                                                                    `\x. inv(sin(x - a))`;
                                                                    `f':real->real`;
                                                                    `\x. --(cos(x - a) / sin(x - a) pow 2)`;
                                                                    `x:real`;
                                                                    `y:real`]
                                                                    ABSOLUTE_REAL_INTEGRATION_BY_PARTS_SUM)))
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_LT_IMP_LE]))
                                                                    ANTS_TAC)
                                                                    [
                                                                    thenl_
                                                                    (REPEAT
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    ABSOLUTELY_REAL_INTEGRABLE_ON_SUBINTERVAL))))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (X_GEN_TAC
                                                                    `z:real`)
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    STRIP_TAC)
                                                                    (SUBGOAL_THEN
                                                                    `(f' has_real_integral f x - f(&0)) (real_interval[&0,x]) /\
          (f' has_real_integral f z - f(&0)) (real_interval[&0,z])`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    CONJ_TAC
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC))
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    then_
                                                                    (REWRITE_TAC
                                                                    [HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL])
                                                                    STRIP_TAC])
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    REAL_INTEGRABLE_ON_SUBINTERVAL))))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    then_
                                                                    (then_
                                                                    (MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `f':real->real`;
                                                                    `&0:real`;
                                                                    `z:real`;
                                                                    `x:real`]
                                                                    REAL_INTEGRAL_COMBINE))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    ASM_REAL_ARITH_TAC];
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    ABSOLUTELY_REAL_INTEGRABLE_CONTINUOUS)
                                                                    (REWRITE_TAC
                                                                    [REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN]))
                                                                    (X_GEN_TAC
                                                                    `w:real`))
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    STRIP_TAC)
                                                                    (MATCH_MP_TAC
                                                                    REAL_DIFFERENTIABLE_IMP_CONTINUOUS_WITHINREAL))
                                                                    REAL_DIFFERENTIABLE_TAC)
                                                                    (REWRITE_TAC
                                                                    [REAL_POW_EQ_0;
                                                                    ARITH_EQ]))
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (X_GEN_TAC
                                                                    `z:real`)
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    STRIP_TAC)
                                                                    (MATCH_MP_TAC
                                                                    REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (X_GEN_TAC
                                                                    `w:real`))
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    STRIP_TAC)
                                                                    REAL_DIFF_TAC)
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC)
                                                                    ASM_REAL_ARITH_TAC;
                                                                    REAL_ARITH_TAC]];
                                                                    DISCH_THEN
                                                                    (CONJUNCTS_THEN2
                                                                    ASSUME_TAC
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `y:real`)))])
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    ANTS_TAC)
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (REWRITE_TAC
                                                                    [
                                                                    REAL_ARITH
                                                                    `x / x' = y / y' <=> &0 = y * inv y' - x * inv x'`]))
                                                                    (MATCH_MP_TAC
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    HAS_REAL_INTEGRAL_UNIQUE)))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    HAS_REAL_INTEGRAL_NEGLIGIBLE)))))
                                                                    (X_GEN_TAC
                                                                    `z:real`))
                                                                    (REWRITE_TAC
                                                                    [IN_DIFF;
                                                                    IN_ELIM_THM;
                                                                    IN_REAL_INTERVAL]))
                                                                    (ONCE_REWRITE_TAC
                                                                    [DE_MORGAN_THM]))
                                                                    (REWRITE_TAC
                                                                    []))
                                                                    STRIP_TAC)
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ASM_REWRITE_TAC
                                                                    []])
                                                                    (REWRITE_TAC
                                                                    [real_div;
                                                                    tan;
                                                                    REAL_INV_MUL;
                                                                    REAL_INV_INV;
                                                                    REAL_INV_POW]))
                                                                    REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `!u v c. u <= v
            ==> real_integral(real_interval[u,v]) (\x. c * sin(x - a)) =
                c * (cos(u - a) - cos(v - a))`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REPEAT
                                                                    STRIP_TAC)
                                                                    (MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `\x. --(c * cos(x - a))`;
                                                                    `\x. c * sin(x - a)`;
                                                                    `u:real`;
                                                                    `v:real`]
                                                                    REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS)))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    ANTS_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (ASM_REWRITE_TAC
                                                                    [])
                                                                    (X_GEN_TAC
                                                                    `w:real`))
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    STRIP_TAC)
                                                                    REAL_DIFF_TAC)
                                                                    REAL_ARITH_TAC;
                                                                    then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL])
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    SUBST1_TAC
                                                                    CONJUNCT2)))
                                                                    REAL_ARITH_TAC];
                                                                    ALL_TAC])
                                                                    (
                                                                    ASM_CASES_TAC
                                                                    `a = &0`))
                                                                 [then_
                                                                    (
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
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
                                                                    (POP_ASSUM
                                                                    SUBST_ALL_TAC)
                                                                    (RULE_ASSUM_TAC
                                                                    (REWRITE_RULE
                                                                    [REAL_ADD_LID;
                                                                    REAL_ADD_RID;
                                                                    REAL_SUB_RZERO])))
                                                                    (REWRITE_TAC
                                                                    [REAL_SUB_RZERO]))
                                                                    (DISCH_THEN
                                                                    (fun th
                                                                    ->
                                                                    then_
                                                                    (MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `pi`;
                                                                    `&2 * pi`]
                                                                    th))
                                                                    (MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `&0:real`;
                                                                    `pi`] th)))))
                                                                    (MATCH_MP_TAC
                                                                    (TAUT
                                                                    `p1 /\ p2 /\ (q1 /\ q2 ==> r)
      ==> (p1 ==> q1) ==> (p2 ==> q2) ==> r`)))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL;
                                                                    IN_REAL_INTERVAL]))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REPEAT
                                                                    (thenl_
                                                                    CONJ_TAC
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC]))
                                                                    GEN_TAC)
                                                                    STRIP_TAC)
                                                                    (MATCH_MP_TAC
                                                                    REAL_LT_IMP_NZ))
                                                                    (MATCH_MP_TAC
                                                                    SIN_POS_PI))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REPEAT
                                                                    (thenl_
                                                                    CONJ_TAC
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC]))
                                                                    (X_GEN_TAC
                                                                    `x:real`))
                                                                    STRIP_TAC)
                                                                    (MP_TAC
                                                                    (SPEC
                                                                    `x - pi`
                                                                    SIN_PERIODIC_PI)))
                                                                    (REWRITE_TAC
                                                                    [REAL_SUB_ADD;
                                                                    REAL_SUB_RZERO]))
                                                                    (DISCH_THEN
                                                                    SUBST1_TAC))
                                                                    (REWRITE_TAC
                                                                    [REAL_NEG_EQ_0]))
                                                                    (MATCH_MP_TAC
                                                                    REAL_LT_IMP_NZ))
                                                                    (MATCH_MP_TAC
                                                                    SIN_POS_PI))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (DISCH_THEN
                                                                    (CONJUNCTS_THEN2
                                                                    (X_CHOOSE_TAC
                                                                    `c1:real`)
                                                                    MP_TAC)))
                                                                    (DISCH_THEN
                                                                    (X_CHOOSE_TAC
                                                                    `c2:real`)))
                                                                    (SUBGOAL_THEN
                                                                    `c2:real = c1:real`
                                                                    SUBST_ALL_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (SUBGOAL_THEN
                                                                    `real_integral(real_interval[&0,pi]) f +
        real_integral(real_interval[pi,&2*pi]) f = &0`
                                                                    MP_TAC)
                                                                    [
                                                                    then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (UNDISCH_TAC
                                                                    `(f has_real_integral &0) (real_interval[&0,&2 * pi])`)
                                                                    (REWRITE_TAC
                                                                    [HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL]))
                                                                    STRIP_TAC)
                                                                    (W
                                                                    ((o)
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (PART_MATCH
                                                                    ((o)
                                                                    lhand
                                                                    rand)
                                                                    REAL_INTEGRAL_COMBINE))
                                                                    lhand)
                                                                    snd)))
                                                                    ANTS_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (REPEAT
                                                                    (thenl_
                                                                    CONJ_TAC
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC]))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    REAL_INTEGRABLE_ON_SUBINTERVAL)))))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    DISCH_THEN
                                                                    SUBST1_TAC])
                                                                    (ASM_REWRITE_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `real_integral(real_interval[&0,pi]) f =
        real_integral(real_interval[&0,pi]) (\x. c1 * sin(x)) /\
        real_integral(real_interval[pi,&2*pi]) f =
        real_integral(real_interval[pi,&2*pi]) (\x. c2 * sin(x))`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (REPEAT
                                                                    CONJ_TAC)
                                                                    (MATCH_MP_TAC
                                                                    REAL_INTEGRAL_EQ))
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    (ASM_SIMP_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    (FIRST_X_ASSUM
                                                                    (fun th
                                                                    ->
                                                                    then_
                                                                    (MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `pi`;
                                                                    `&2 * pi`;
                                                                    `c2:real`]
                                                                    th))
                                                                    (MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `&0:real`;
                                                                    `pi:real`;
                                                                    `c1:real`]
                                                                    th)))))
                                                                    (REPLICATE_TAC
                                                                    2
                                                                    (thenl_
                                                                    ANTS_TAC
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    DISCH_THEN
                                                                    SUBST1_TAC])))
                                                                    (DISCH_THEN
                                                                    (REPEAT_TCL
                                                                    CONJUNCTS_THEN
                                                                    SUBST1_TAC)))
                                                                    (REWRITE_TAC
                                                                    [COS_0;
                                                                    COS_PI;
                                                                    COS_NPI]))
                                                                    (CONV_TAC
                                                                    REAL_RING);
                                                                    ALL_TAC])
                                                                    (MAP_EVERY
                                                                    EXISTS_TAC
                                                                    [
                                                                    `c1:real`;
                                                                    `&0:real`]))
                                                                    (X_GEN_TAC
                                                                    `x:real`))
                                                                    (REPLICATE_TAC
                                                                    2
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `x:real`)))))
                                                                    (REWRITE_TAC
                                                                    [REAL_SUB_RZERO]))
                                                                    REAL_ARITH_TAC;
                                                                 ALL_TAC])
                                                              (DISCH_THEN
                                                                 (fun th ->
                                                                    then_
                                                                    (then_
                                                                    (MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `a + pi`;
                                                                    `&2 * pi`]
                                                                    th))
                                                                    (MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `a:real`;
                                                                    `a + pi`]
                                                                    th)))
                                                                    (MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `&0:real`;
                                                                    `a:real`]
                                                                    th)))))
                                                           (MATCH_MP_TAC
                                                              (TAUT
                                                                 `p1 /\ p2 /\ p3 /\ (q1 /\ q2 /\ q3 ==> r)
    ==> (p1 ==> q1) ==> (p2 ==> q2) ==> (p3 ==> q3) ==> r`)))
                                                        (REWRITE_TAC
                                                           [SUBSET_REAL_INTERVAL;
                                                           IN_REAL_INTERVAL]))
                                                     CONJ_TAC)
                                                  [then_
                                                     (then_
                                                        (then_
                                                           (then_
                                                              (then_
                                                                 (then_
                                                                    (
                                                                    then_
                                                                    (REPEAT
                                                                    (thenl_
                                                                    CONJ_TAC
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC]))
                                                                    GEN_TAC)
                                                                    STRIP_TAC)
                                                                 (ONCE_REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    REAL_NEG_SUB]))
                                                              (REWRITE_TAC
                                                                 [SIN_NEG;
                                                                 REAL_NEG_EQ_0]))
                                                           (MATCH_MP_TAC
                                                              REAL_LT_IMP_NZ))
                                                        (MATCH_MP_TAC
                                                           SIN_POS_PI))
                                                     ASM_REAL_ARITH_TAC;
                                                  ALL_TAC]) CONJ_TAC)
                                            [then_
                                               (then_
                                                  (then_
                                                     (then_
                                                        (then_
                                                           (REPEAT
                                                              (thenl_
                                                                 CONJ_TAC
                                                                 [ASM_REAL_ARITH_TAC;
                                                                 ALL_TAC]))
                                                           GEN_TAC) STRIP_TAC)
                                                     (MATCH_MP_TAC
                                                        REAL_LT_IMP_NZ))
                                                  (MATCH_MP_TAC SIN_POS_PI))
                                               ASM_REAL_ARITH_TAC;
                                            ALL_TAC]) CONJ_TAC)
                                      [then_
                                         (then_
                                            (then_
                                               (then_
                                                  (then_
                                                     (then_
                                                        (then_
                                                           (REPEAT
                                                              (thenl_
                                                                 CONJ_TAC
                                                                 [ASM_REAL_ARITH_TAC;
                                                                 ALL_TAC]))
                                                           GEN_TAC) STRIP_TAC)
                                                     (ONCE_REWRITE_TAC
                                                        [REAL_ARITH
                                                           `x - a = (x - (a + pi)) + pi`]))
                                                  (REWRITE_TAC
                                                     [SIN_PERIODIC_PI;
                                                     REAL_NEG_EQ_0]))
                                               (MATCH_MP_TAC REAL_LT_IMP_NZ))
                                            (MATCH_MP_TAC SIN_POS_PI))
                                         ASM_REAL_ARITH_TAC;
                                      ALL_TAC])
                                   (DISCH_THEN
                                      (CONJUNCTS_THEN2
                                         (X_CHOOSE_TAC `c1:real`)
                                         MP_TAC)))
                                (DISCH_THEN
                                   (CONJUNCTS_THEN2
                                      (X_CHOOSE_TAC `c2:real`)
                                      MP_TAC)))
                             (DISCH_THEN
                                (X_CHOOSE_TAC `c3:real`)))
                          (MP_TAC
                             (REAL_RING
                                `f(&2 * pi) = c3 * sin(&2 * pi - a) /\ f(&0) = c1 * sin(&0 - a) /\
    f(&2 * pi) = f(&0) /\ sin(&2 * pi - a) = sin(&0 - a) /\
    ~(sin(&0 - a) = &0)
    ==> c3 = c1`)))
                       ANTS_TAC)
                    [thenl_ (REPEAT CONJ_TAC)
                       [then_ (FIRST_X_ASSUM MATCH_MP_TAC) ASM_REAL_ARITH_TAC;
                       then_ (FIRST_X_ASSUM MATCH_MP_TAC) ASM_REAL_ARITH_TAC;
                       FIRST_X_ASSUM ACCEPT_TAC;
                       then_
                         (REWRITE_TAC
                            [REAL_ARITH `a - b:real = --b + a`])
                         (REWRITE_TAC [SIN_PERIODIC; REAL_ADD_RID]);
                       then_
                         (then_
                            (then_
                               (then_ (ONCE_REWRITE_TAC [GSYM REAL_NEG_SUB])
                                  (REWRITE_TAC [SIN_NEG; REAL_NEG_EQ_0]))
                               (MATCH_MP_TAC REAL_LT_IMP_NZ))
                            (MATCH_MP_TAC SIN_POS_PI)) ASM_REAL_ARITH_TAC];
                    DISCH_THEN SUBST_ALL_TAC])
                 (SUBGOAL_THEN `c2:real = c1:real` SUBST_ALL_TAC))
              [then_
                 (then_
                    (then_
                       (then_
                          (then_
                             (then_
                                (then_
                                   (thenl_
                                      (then_
                                         (thenl_
                                            (SUBGOAL_THEN
                                               `real_integral(real_interval[&0,a]) f +
      real_integral(real_interval[a,a+pi]) f +
      real_integral(real_interval[a+pi,&2*pi]) f = &0`
                                               MP_TAC)
                                            [then_
                                               (thenl_
                                                  (then_
                                                     (then_
                                                        (thenl_
                                                           (then_
                                                              (then_
                                                                 (then_
                                                                    (
                                                                    then_
                                                                    (UNDISCH_TAC
                                                                    `(f has_real_integral &0) (real_interval[&0,&2 * pi])`)
                                                                    (REWRITE_TAC
                                                                    [HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL]))
                                                                    STRIP_TAC)
                                                                 (W
                                                                    (
                                                                    (o)
                                                                    ((o)
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (PART_MATCH
                                                                    ((o)
                                                                    lhand
                                                                    rand)
                                                                    REAL_INTEGRAL_COMBINE))
                                                                    rand)
                                                                    lhand)
                                                                    snd)))
                                                              ANTS_TAC)
                                                           [then_
                                                              (then_
                                                                 (then_
                                                                    (
                                                                    REPEAT
                                                                    (thenl_
                                                                    CONJ_TAC
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC]))
                                                                    (
                                                                    FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    REAL_INTEGRABLE_ON_SUBINTERVAL)))))
                                                                 (REWRITE_TAC
                                                                    [SUBSET_REAL_INTERVAL]))
                                                              ASM_REAL_ARITH_TAC;
                                                           DISCH_THEN
                                                             SUBST1_TAC])
                                                        (W
                                                           ((o)
                                                              ((o)
                                                                 ((o) MP_TAC
                                                                    (
                                                                    PART_MATCH
                                                                    ((o)
                                                                    lhand
                                                                    rand)
                                                                    REAL_INTEGRAL_COMBINE))
                                                                 lhand) snd)))
                                                     ANTS_TAC)
                                                  [then_
                                                     (then_
                                                        (then_
                                                           (REPEAT
                                                              (thenl_
                                                                 CONJ_TAC
                                                                 [ASM_REAL_ARITH_TAC;
                                                                 ALL_TAC]))
                                                           (FIRST_X_ASSUM
                                                              ((o)
                                                                 MATCH_MP_TAC
                                                                 (MATCH_MP
                                                                    (
                                                                    REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    REAL_INTEGRABLE_ON_SUBINTERVAL)))))
                                                        (REWRITE_TAC
                                                           [SUBSET_REAL_INTERVAL]))
                                                     ASM_REAL_ARITH_TAC;
                                                  DISCH_THEN SUBST1_TAC])
                                               (ASM_REWRITE_TAC []);
                                            ALL_TAC])
                                         (SUBGOAL_THEN
                                            `real_integral(real_interval[&0,a]) f =
      real_integral(real_interval[&0,a]) (\x. c1 * sin(x - a)) /\
      real_integral(real_interval[a,a+pi]) f =
      real_integral(real_interval[a,a+pi]) (\x. c2 * sin(x - a)) /\
      real_integral(real_interval[a+pi,&2*pi]) f =
      real_integral(real_interval[a+pi,&2*pi]) (\x. c1 * sin(x - a))`
                                            MP_TAC))
                                      [then_
                                         (then_
                                            (then_ (REPEAT CONJ_TAC)
                                               (MATCH_MP_TAC REAL_INTEGRAL_EQ))
                                            (REWRITE_TAC [IN_REAL_INTERVAL]))
                                         (ASM_SIMP_TAC []);
                                      ALL_TAC])
                                   (FIRST_X_ASSUM
                                      (fun th ->
                                         then_
                                           (then_
                                              (MP_TAC
                                                 (SPECL
                                                    [`a + pi`;
                                                    `&2 * pi`;
                                                    `c1:real`] th))
                                              (MP_TAC
                                                 (SPECL
                                                    [`a:real`;
                                                    `a + pi`;
                                                    `c2:real`] th)))
                                           (MP_TAC
                                              (SPECL
                                                 [`&0:real`;
                                                 `a:real`;
                                                 `c1:real`] th)))))
                                (REPLICATE_TAC 3
                                   (thenl_ ANTS_TAC
                                      [ASM_REAL_ARITH_TAC;
                                      DISCH_THEN SUBST1_TAC])))
                             (DISCH_THEN
                                (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC)))
                          (REWRITE_TAC
                             [REAL_ADD_SUB; COS_PI; REAL_SUB_REFL; COS_0]))
                       (REWRITE_TAC
                          [REAL_SUB_LZERO;
                          REAL_ARITH
                            `&2 * pi - a = --a + &2 * pi`]))
                    (REWRITE_TAC [COS_PERIODIC; COS_NEG]))
                 (CONV_TAC REAL_RING);
              ALL_TAC])
           (MAP_EVERY EXISTS_TAC [`c1:real`; `a:real`]))
        (X_GEN_TAC `x:real`))
     (REPLICATE_TAC 3
        (FIRST_X_ASSUM ((o) MP_TAC (SPEC `x:real`)))))
  REAL_ARITH_TAC;
|miz}));;

let SCALED_WIRTINGER_INEQUALITY = Miz3_inline.prove
 (`!f f'.
      (!x. x IN real_interval[&0,&1]
           ==> (f' has_real_integral (f x - f(&0))) (real_interval[&0,x])) /\
      f(&1) = f(&0) /\
      (f has_real_integral &0) (real_interval[&0,&1]) /\
      (\x. f'(x) pow 2) real_integrable_on real_interval[&0,&1]
      ==> (\x. f(x) pow 2) real_integrable_on real_interval[&0,&1] /\
          real_integral (real_interval[&0,&1]) (\x. (&2 * pi * f(x)) pow 2) <=
          real_integral (real_interval[&0,&1]) (\x. f'(x) pow 2) /\
          (real_integral (real_interval[&0,&1]) (\x. (&2 * pi * f(x)) pow 2) =
           real_integral (real_interval[&0,&1]) (\x. f'(x) pow 2)
           ==> ?c a. !x. x IN real_interval[&0,&1]
                         ==> f x = c * sin(&2 * pi * x - a))`,
  ("@binding:100/isoperimetric.ml:990:4:SCALED_WIRTINGER_INEQUALITY:0", {miz|!f f'. ((forall x.
     x IN real_interval [&0,&1]
     ==> (f' has_real_integral f x - f (&0)) (real_interval [&0,x])) /\
f (&1) = f (&0) /\
(f has_real_integral &0) (real_interval [&0,&1]) /\
(\x. f' x pow 2) real_integrable_on real_interval [&0,&1]
==> (\x. f x pow 2) real_integrable_on real_interval [&0,&1] /\
    real_integral (real_interval [&0,&1]) (\x. (&2 * pi * f x) pow 2) <=
    real_integral (real_interval [&0,&1]) (\x. f' x pow 2) /\
    (real_integral (real_interval [&0,&1]) (\x. (&2 * pi * f x) pow 2) =
     real_integral (real_interval [&0,&1]) (\x. f' x pow 2)
     ==> (exists c a.
              forall x.
                  x IN real_interval [&0,&1]
                  ==> f x = c * sin (&2 * pi * x - a)))) by then_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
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
                                                     (thenl_
                                                        (then_
                                                           (then_
                                                              (thenl_
                                                                 (then_
                                                                    (
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (REPEAT
                                                                    GEN_TAC)
                                                                    STRIP_TAC)
                                                                    (MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `(\x. f(inv(&2 * pi) * x)):real->real`;
                                                                    `(\x. inv(&2 * pi) * f'(inv(&2 * pi) * x)):real->real`]
                                                                    WIRTINGER_INEQUALITY)))
                                                                    (REWRITE_TAC
                                                                    []))
                                                                    ANTS_TAC)
                                                                 [then_
                                                                    (
                                                                    thenl_
                                                                    (REPEAT
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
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
                                                                    (X_GEN_TAC
                                                                    `x:real`)
                                                                    (REWRITE_TAC
                                                                    [IN_REAL_INTERVAL]))
                                                                    STRIP_TAC)
                                                                    (SUBGOAL_THEN
                                                                    `!x. x = inv(&2 * pi) * &2 * pi * x`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
                                                                    (MP_TAC
                                                                    PI_POS)
                                                                    (CONV_TAC
                                                                    REAL_FIELD);
                                                                    ALL_TAC])
                                                                    (DISCH_THEN
                                                                    (fun th
                                                                    ->
                                                                    GEN_REWRITE_TAC
                                                                    LAND_CONV
                                                                    [th])))
                                                                    (MATCH_MP_TAC
                                                                    HAS_REAL_INTEGRAL_LMUL))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `x / (&2 * pi)`))))
                                                                    (SIMP_TAC
                                                                    [IN_REAL_INTERVAL;
                                                                    REAL_LE_LDIV_EQ;
                                                                    REAL_LE_RDIV_EQ;
                                                                    PI_POS;
                                                                    REAL_ARITH
                                                                    `&0 < &2 * x <=> &0 < x`]))
                                                                    ANTS_TAC)
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `inv(&2 * pi)`))
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    HAS_REAL_INTEGRAL_STRETCH)))))
                                                                    ANTS_TAC)
                                                                    [
                                                                    then_
                                                                    (MP_TAC
                                                                    PI_POS)
                                                                    (CONV_TAC
                                                                    REAL_FIELD);
                                                                    ALL_TAC])
                                                                    (REWRITE_TAC
                                                                    [IMAGE_STRETCH_REAL_INTERVAL;
                                                                    REAL_SUB_RZERO]))
                                                                    (REWRITE_TAC
                                                                    [REAL_INTERVAL_EQ_EMPTY;
                                                                    REAL_MUL_RZERO;
                                                                    REAL_ADD_RID;
                                                                    REAL_ABS_INV;
                                                                    REAL_INV_INV;
                                                                    REAL_ABS_MUL;
                                                                    REAL_ABS_NUM;
                                                                    REAL_ABS_PI]))
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_LT_LDIV_EQ;
                                                                    REAL_LT_IMP_LE;
                                                                    REAL_DIV_LMUL;
                                                                    PI_POS;
                                                                    REAL_LT_IMP_NZ;
                                                                    REAL_ARITH
                                                                    `&0 < &2 * x <=> &0 < x`]))
                                                                    COND_CASES_TAC)
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (REWRITE_TAC
                                                                    [
                                                                    REAL_ARITH
                                                                    `inv x * y:real = y / x`]))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    REAL_MUL_ASSOC]);
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (UNDISCH_TAC
                                                                    `(f:real->real) (&1) = f (&0)`)
                                                                    (MATCH_MP_TAC
                                                                    EQ_IMP))
                                                                    BINOP_TAC)
                                                                    AP_TERM_TAC)
                                                                    (MP_TAC
                                                                    PI_POS))
                                                                    (CONV_TAC
                                                                    REAL_FIELD);
                                                                    FIRST_X_ASSUM
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `inv(&2 * pi)`))
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    HAS_REAL_INTEGRAL_STRETCH)));
                                                                    then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [REAL_POW_MUL])
                                                                    (MATCH_MP_TAC
                                                                    REAL_INTEGRABLE_LMUL))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `inv(&2 * pi)`))
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    REAL_INTEGRABLE_STRETCH))))])
                                                                    (
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    ANTS_TAC
                                                                    [
                                                                    then_
                                                                    (MP_TAC
                                                                    PI_POS)
                                                                    (CONV_TAC
                                                                    REAL_FIELD);
                                                                    ALL_TAC])
                                                                    (REWRITE_TAC
                                                                    [IMAGE_STRETCH_REAL_INTERVAL;
                                                                    REAL_SUB_RZERO]))
                                                                    (REWRITE_TAC
                                                                    [REAL_INV_INV;
                                                                    REAL_MUL_RZERO;
                                                                    REAL_INTERVAL_EQ_EMPTY]))
                                                                    (CONV_TAC
                                                                    REAL_RAT_REDUCE_CONV))
                                                                    COND_CASES_TAC)
                                                                    (REWRITE_TAC
                                                                    [REAL_MUL_RID]))
                                                                    (MP_TAC
                                                                    PI_POS))
                                                                    ASM_REAL_ARITH_TAC);
                                                                 ALL_TAC])
                                                              (MATCH_MP_TAC
                                                                 (TAUT
                                                                    `(p ==> p') /\ (p' ==> q ==> q') ==> (p /\ q ==> p' /\ q')`)))
                                                           CONJ_TAC)
                                                        [then_
                                                           (thenl_
                                                              (then_
                                                                 (then_
                                                                    (
                                                                    then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `&2 * pi`))
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    REAL_INTEGRABLE_STRETCH))))
                                                                    (REWRITE_TAC
                                                                    [IMAGE_STRETCH_REAL_INTERVAL;
                                                                    REAL_LE_INV_EQ]))
                                                                    ANTS_TAC)
                                                                    [
                                                                    then_
                                                                    (MP_TAC
                                                                    PI_POS)
                                                                    (CONV_TAC
                                                                    REAL_FIELD);
                                                                    ALL_TAC])
                                                                    (REWRITE_TAC
                                                                    [REAL_INTERVAL_EQ_EMPTY;
                                                                    GSYM
                                                                    REAL_NOT_LE;
                                                                    COND_SWAP]))
                                                                    COND_CASES_TAC)
                                                                 (ASM_REWRITE_TAC
                                                                    []))
                                                              [ALL_TAC;
                                                              then_
                                                                (MP_TAC
                                                                   PI_POS)
                                                                ASM_REAL_ARITH_TAC])
                                                           (SIMP_TAC
                                                              [PI_POS;
                                                              REAL_LT_IMP_NZ;
                                                              REAL_MUL_LINV;
                                                              REAL_MUL_RZERO;
                                                              REAL_FIELD
                                                                `&0 < t ==> inv t * t * x = x`;
                                                              REAL_ARITH
                                                                `&0 < &2 * x <=> &0 < x`]);
                                                        DISCH_TAC])
                                                     (SUBGOAL_THEN
                                                        `real_integral (real_interval [&0,&2 * pi])
                  (\x. f (inv (&2 * pi) * x) pow 2) =
    real_integral (real_interval [&0,&1]) (\x. (&2 * pi * f x) pow 2) /
    (&2 * pi) /\
    real_integral (real_interval [&0,&2 * pi])
                  (\x. (inv (&2 * pi) * f' (inv (&2 * pi) * x)) pow 2) =
    real_integral (real_interval [&0,&1]) (\x. f' x pow 2) / (&2 * pi)`
                                                        (CONJUNCTS_THEN
                                                           SUBST1_TAC)))
                                                  [then_
                                                     (then_
                                                        (then_
                                                           (then_
                                                              (then_
                                                                 (then_
                                                                    (
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_POW_MUL;
                                                                    REAL_MUL_ASSOC;
                                                                    REAL_INTEGRAL_LMUL])
                                                                    CONJ_TAC)
                                                                    [
                                                                    UNDISCH_TAC
                                                                    `(\x. f x pow 2) real_integrable_on real_interval[&0,&1]`;
                                                                    UNDISCH_TAC
                                                                    `(\x. f' x pow 2) real_integrable_on real_interval[&0,&1]`])
                                                                    (REWRITE_TAC
                                                                    [real_integrable_on]))
                                                                    (DISCH_THEN
                                                                    (X_CHOOSE_THEN
                                                                    `y:real`
                                                                    MP_TAC)))
                                                                    (DISCH_THEN
                                                                    (fun th
                                                                    ->
                                                                    then_
                                                                    (SUBST1_TAC
                                                                    (MATCH_MP
                                                                    REAL_INTEGRAL_UNIQUE
                                                                    th))
                                                                    (MP_TAC
                                                                    (SPEC
                                                                    `inv(&2 * pi)`
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    HAS_REAL_INTEGRAL_STRETCH)
                                                                    th))))))
                                                                    (REWRITE_TAC
                                                                    [IMAGE_STRETCH_REAL_INTERVAL;
                                                                    REAL_LE_INV_EQ]))
                                                                    (thenl_
                                                                    ANTS_TAC
                                                                    [
                                                                    then_
                                                                    (MP_TAC
                                                                    PI_POS)
                                                                    (CONV_TAC
                                                                    REAL_FIELD);
                                                                    ALL_TAC]))
                                                                    (REWRITE_TAC
                                                                    [REAL_INTERVAL_EQ_EMPTY]))
                                                                    (CONV_TAC
                                                                    REAL_RAT_REDUCE_CONV))
                                                                    (thenl_
                                                                    COND_CASES_TAC
                                                                    [ALL_TAC;
                                                                    then_
                                                                    (MP_TAC
                                                                    PI_POS)
                                                                    ASM_REAL_ARITH_TAC]))
                                                                    (
                                                                    REWRITE_TAC
                                                                    [REAL_INV_INV;
                                                                    REAL_ABS_INV;
                                                                    REAL_ABS_NUM;
                                                                    REAL_ABS_MUL;
                                                                    REAL_ABS_PI]))
                                                                 (REWRITE_TAC
                                                                    [REAL_MUL_RZERO;
                                                                    REAL_MUL_RID]))
                                                              (SIMP_TAC
                                                                 [HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL;
                                                                 REAL_INTEGRAL_LMUL]))
                                                           STRIP_TAC)
                                                        (MP_TAC PI_POS))
                                                     (CONV_TAC REAL_FIELD);
                                                  ALL_TAC])
                                               (MATCH_MP_TAC MONO_AND))
                                            (SIMP_TAC
                                               [REAL_LE_DIV2_EQ;
                                               PI_POS;
                                               REAL_ARITH
                                                 `&0 < &2 * x <=> &0 < x`;
                                               REAL_FIELD
                                                 `&0 < z ==> (x / z = y / z <=> x = y)`]))
                                         (MATCH_MP_TAC MONO_IMP))
                                      (REWRITE_TAC []))
                                   (MATCH_MP_TAC MONO_EXISTS))
                                (X_GEN_TAC `c:real`))
                             (MATCH_MP_TAC MONO_EXISTS))
                          (X_GEN_TAC `a:real`))
                       (REWRITE_TAC [IN_REAL_INTERVAL]))
                    (DISCH_THEN
                       (fun th ->
                          then_
                            (then_ (X_GEN_TAC `x:real`)
                               STRIP_TAC)
                            (MP_TAC (SPEC `&2 * pi * x` th)))))
                 (ASM_SIMP_TAC
                    [PI_POS;
                    REAL_FIELD
                      `&0 < pi ==> inv(&2 * pi) * &2 * pi * x = x`;
                    REAL_LE_MUL;
                    REAL_POS;
                    REAL_LT_IMP_LE])) (DISCH_THEN MATCH_MP_TAC))
           (REWRITE_TAC
              [REAL_ARITH
                 `&2 * pi * x <= &2 * pi <=> pi * x <= pi * &1`]))
        (MATCH_MP_TAC REAL_LE_LMUL)) (MP_TAC PI_POS)) ASM_REAL_ARITH_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Part 2: a very special case of Green's theorem for a convex area.         *)
(* ------------------------------------------------------------------------- *)

let GREEN_AREA_THEOREM = Miz3_inline.prove
 (`!(g:real^1->real^2) g' u a.
        simple_path g /\ pathstart g = a /\ pathfinish g = a /\
        g absolutely_continuous_on interval[vec 0,vec 1] /\
        negligible u /\
        (!t. t IN interval[vec 0,vec 1] DIFF u
             ==> (g has_vector_derivative g'(t)) (at t))
        ==> (\t. lift(g'(t)$1 * g(t)$2)) integrable_on
            interval[vec 0,vec 1] /\
            norm(integral (interval[vec 0,vec 1])
                          (\t. lift(g'(t)$1 * g(t)$2))) =
            measure(inside(path_image g))`,
  ("@binding:100/isoperimetric.ml:1113:4:GREEN_AREA_THEOREM:0", {miz|!(g:real^1->real^2) g' u a. (simple_path g /\
pathstart g = a /\
pathfinish g = a /\
g absolutely_continuous_on interval [vec 0,vec 1] /\
negligible u /\
(forall t.
     t IN interval [vec 0,vec 1] DIFF u
     ==> (g has_vector_derivative g' t) (at t))
==> (\t. lift (g' t$1 * g t$2)) integrable_on interval [vec 0,vec 1] /\
    norm
    (integral (interval [vec 0,vec 1]) (\t. lift (g' t$1 * g t$2))) =
    measure (inside (path_image g)))
proof
  let g g' be real^1->real^2;
  let u be real^1->bool;
  let a be real^2;
  assume simple_path g /\
  pathstart g = a /\
  pathfinish g = a /\
  g absolutely_continuous_on interval [vec 0,vec 1] /\
  negligible u /\
  (forall t.
       t IN interval [vec 0,vec 1] DIFF u
       ==> (g has_vector_derivative g' t) (at t)) [hyp];
  ((\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
   interval [vec 0,vec 1]
   ==> (\t. lift (g' t$1 * g t$2)) integrable_on interval [vec 0,vec 1]) /\
  (norm
   (integral (interval [vec 0,vec 1])
   (\t. lift (vector_derivative g (at t)$1 * g t$2))) =
   measure (inside (path_image g))
   ==> norm
       (integral (interval [vec 0,vec 1]) (\t. lift (g' t$1 * g t$2))) =
       measure (inside (path_image g))) [sufficient3]
  proof
    thus ((\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
    interval [vec 0,vec 1]
    ==> (\t. lift (g' t$1 * g t$2)) integrable_on interval [vec 0,vec 1])
    proof
      exists s.
          negligible s /\
          (forall x.
               x IN interval [vec 0,vec 1] DIFF s
               ==> (\t. lift (g' t$1 * g t$2)) x =
                   (\t. lift (vector_derivative g (at t)$1 * g t$2)) x) [sufficient16]
      proof
        take u;
        forall x.
            x IN interval [vec 0,vec 1] DIFF u
            ==> lift (g' x$1 * g x$2) =
                lift (vector_derivative g (at x)$1 * g x$2) [sufficient17]
        proof
          let x be real^1;
          assume x IN interval [vec 0,vec 1] DIFF u [hyp3];
          (g has_vector_derivative vector_derivative g (at x)) (at x) [sufficient25] by (REWRITE_TAC [GSYM VECTOR_DERIVATIVE_WORKS; VECTOR_DIFFERENTIABLE] THEN ASM_MESON_TAC []), hyp, hyp3;
          (g has_vector_derivative g' x) (at x) /\
          (g has_vector_derivative vector_derivative g (at x)) (at x) [sufficient24] by ASM_SIMP_TAC [], hyp, hyp3, sufficient25;
          exists f x'.
              (f has_vector_derivative g' x) (at x') /\
              (f has_vector_derivative vector_derivative g (at x)) (at x') [sufficient23] by MAP_EVERY EXISTS_TAC [`g:real^1->real^2`; `x:real^1`], hyp, hyp3, sufficient24;
          g' x = vector_derivative g (at x) [sufficient22] by MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT, sufficient23;
          ($) (g' x) = ($) (vector_derivative g (at x)) [sufficient21] by AP_TERM_TAC, sufficient22;
          g' x$1 = vector_derivative g (at x)$1 [sufficient20] by AP_THM_TAC, hyp, hyp3, sufficient21;
          (*) (g' x$1) = (*) (vector_derivative g (at x)$1) [sufficient19] by AP_TERM_TAC, sufficient20;
          g' x$1 * g x$2 = vector_derivative g (at x)$1 * g x$2 [sufficient18] by AP_THM_TAC, hyp, hyp3, sufficient19;
        qed by AP_TERM_TAC, sufficient18;
      qed by ASM_REWRITE_TAC [], hyp, sufficient17;
    qed by MATCH_MP_TAC INTEGRABLE_SPIKE, sufficient16;
    thus norm
    (integral (interval [vec 0,vec 1])
    (\t. lift (vector_derivative g (at t)$1 * g t$2))) =
    measure (inside (path_image g))
    ==> norm
        (integral (interval [vec 0,vec 1]) (\t. lift (g' t$1 * g t$2))) =
        measure (inside (path_image g))
    proof
      exists s.
          negligible s /\
          (forall x.
               x IN interval [vec 0,vec 1] DIFF s
               ==> (\t. lift (vector_derivative g (at t)$1 * g t$2)) x =
                   (\t. lift (g' t$1 * g t$2)) x) [sufficient6]
      proof
        take u;
        forall x.
            x IN interval [vec 0,vec 1] DIFF u
            ==> lift (vector_derivative g (at x)$1 * g x$2) =
                lift (g' x$1 * g x$2) [sufficient7]
        proof
          let x be real^1;
          assume x IN interval [vec 0,vec 1] DIFF u [hyp2];
          (g has_vector_derivative vector_derivative g (at x)) (at x) [sufficient15] by (REWRITE_TAC [GSYM VECTOR_DERIVATIVE_WORKS; VECTOR_DIFFERENTIABLE] THEN ASM_MESON_TAC []), hyp, hyp2;
          (g has_vector_derivative vector_derivative g (at x)) (at x) /\
          (g has_vector_derivative g' x) (at x) [sufficient14] by ASM_SIMP_TAC [], hyp, hyp2, sufficient15;
          exists f x'.
              (f has_vector_derivative vector_derivative g (at x)) (at x') /\
              (f has_vector_derivative g' x) (at x') [sufficient13] by MAP_EVERY EXISTS_TAC [`g:real^1->real^2`; `x:real^1`], hyp, hyp2, sufficient14;
          vector_derivative g (at x) = g' x [sufficient12] by MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT, sufficient13;
          ($) (vector_derivative g (at x)) = ($) (g' x) [sufficient11] by AP_TERM_TAC, sufficient12;
          vector_derivative g (at x)$1 = g' x$1 [sufficient10] by AP_THM_TAC, hyp, hyp2, sufficient11;
          (*) (vector_derivative g (at x)$1) = (*) (g' x$1) [sufficient9] by AP_TERM_TAC, sufficient10;
          vector_derivative g (at x)$1 * g x$2 = g' x$1 * g x$2 [sufficient8] by AP_THM_TAC, hyp, hyp2, sufficient9;
        qed by AP_TERM_TAC, sufficient8;
      qed by ASM_REWRITE_TAC [], hyp, sufficient7;
      integral (interval [vec 0,vec 1]) (\t. lift (g' t$1 * g t$2)) =
      integral (interval [vec 0,vec 1])
      (\t. lift (vector_derivative g (at t)$1 * g t$2)) [sufficient5] by MATCH_MP_TAC INTEGRAL_SPIKE, sufficient6;
      norm (integral (interval [vec 0,vec 1]) (\t. lift (g' t$1 * g t$2))) =
      norm
      (integral (interval [vec 0,vec 1])
      (\t. lift (vector_derivative g (at t)$1 * g t$2))) [sufficient4] by AP_TERM_TAC, sufficient5;
    qed by DISCH_THEN ((o) SUBST1_TAC SYM), hyp, sufficient4;
  end;
  (\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
  interval [vec 0,vec 1] /\
  norm
  (integral (interval [vec 0,vec 1])
  (\t. lift (vector_derivative g (at t)$1 * g t$2))) =
  measure (inside (path_image g))
  ==> (\t. lift (g' t$1 * g t$2)) integrable_on interval [vec 0,vec 1] /\
      norm
      (integral (interval [vec 0,vec 1]) (\t. lift (g' t$1 * g t$2))) =
      measure (inside (path_image g)) [sufficient2] by MATCH_MP_TAC MONO_AND, sufficient3;
  (g absolutely_continuous_on interval [vec 0,vec 1] /\
   simple_path g /\
   pathfinish g = pathstart g
   ==> (\t. lift (vector_derivative g (at t)$1 * g t$2)) integrable_on
       interval [vec 0,vec 1] /\
       norm
       (integral (interval [vec 0,vec 1])
       (\t. lift (vector_derivative g (at t)$1 * g t$2))) =
       measure (inside (path_image g)))
  ==> (\t. lift (g' t$1 * g t$2)) integrable_on interval [vec 0,vec 1] /\
      norm
      (integral (interval [vec 0,vec 1]) (\t. lift (g' t$1 * g t$2))) =
      measure (inside (path_image g)) [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC (SPEC `g:real^1->real^2` GREEN_AREA_ABS_ALT), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Part 3: Isoperimetric theorem for a convex curve.                         *)
(* ------------------------------------------------------------------------- *)

let ISOPERIMETRIC_THEOREM_CONVEX = Miz3_inline.prove
 (`!L g:real^1->real^2.
        rectifiable_path g /\
        simple_path g /\
        pathfinish g = pathstart g /\
        convex(inside(path_image g)) /\
        path_length g = L
        ==> measure(inside(path_image g)) <= L pow 2 / (&4 * pi) /\
            (measure(inside(path_image g)) =  L pow 2 / (&4 * pi)
             ==> ?a r. path_image g = sphere(a,r))`,
  ("@binding:100/isoperimetric.ml:1146:4:ISOPERIMETRIC_THEOREM_CONVEX:0", {miz|!L (g:real^1->real^2). (rectifiable_path g /\
simple_path g /\
pathfinish g = pathstart g /\
convex (inside (path_image g)) /\
path_length g = L
==> measure (inside (path_image g)) <= L pow 2 / (&4 * pi) /\
    (measure (inside (path_image g)) = L pow 2 / (&4 * pi)
     ==> (exists a r. path_image g = sphere (a,r)))) by then_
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
                                                                    (
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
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
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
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
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (thenl_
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
                                                                    (thenl_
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
                                                                    (thenl_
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
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    `L:real`;
                                                                    `g0:real^1->real^2`])
                                                                    STRIP_TAC)
                                                                    (MP_TAC
                                                                    (ISPEC
                                                                    `g0:real^1->real^2`
                                                                    SIMPLE_PATH_LENGTH_POS_LT)))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    DISCH_TAC)
                                                                    (FIRST_ASSUM
                                                                    ((o)
                                                                    ASSUME_TAC
                                                                    (MATCH_MP
                                                                    SIMPLE_PATH_IMP_PATH))))
                                                                    (MP_TAC
                                                                    (ISPEC
                                                                    `path_image g0:real^2->bool`
                                                                    DIAMETER_COMPACT_ATTAINED)))
                                                                    (ASM_SIMP_TAC
                                                                    [LEFT_IMP_EXISTS_THM;
                                                                    PATH_IMAGE_NONEMPTY;
                                                                    COMPACT_PATH_IMAGE]))
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    `a:real^2`;
                                                                    `b:real^2`]))
                                                                    STRIP_TAC)
                                                                    (ABBREV_TAC
                                                                    `baseline:real^2 = b - a`))
                                                                    (REPEAT
                                                                    (POP_ASSUM
                                                                    MP_TAC)))
                                                                    (GEOM_BASIS_MULTIPLE_TAC
                                                                    1
                                                                    `baseline:real^2`))
                                                                    (X_GEN_TAC
                                                                    `baseline:real`))
                                                                    (GEN_REWRITE_TAC
                                                                    LAND_CONV
                                                                    [
                                                                    REAL_ARITH
                                                                    `&0 <= b <=> b = &0 \/ &0 < b`]))
                                                                    STRIP_TAC)
                                                                    (REPEAT
                                                                    GEN_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (FIRST_X_ASSUM
                                                                    SUBST_ALL_TAC)
                                                                    (REPEAT
                                                                    STRIP_TAC))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    SUBST_ALL_TAC
                                                                    (MATCH_MP
                                                                    (VECTOR_ARITH
                                                                    `b - a:real^2 = &0 % c ==> b = a`)))))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (MATCH_MP
                                                                    (NORM_ARITH
                                                                    `norm(a - a:real^2) = d ==> d = &0`)))))
                                                                    (ASM_SIMP_TAC
                                                                    [DIAMETER_EQ_0;
                                                                    BOUNDED_PATH_IMAGE]))
                                                                    (DISCH_THEN
                                                                    (REPEAT_TCL
                                                                    STRIP_THM_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (AP_TERM
                                                                    `INFINITE:(real^2->bool)->bool`)))))
                                                                    (ASM_SIMP_TAC
                                                                    [INFINITE_SIMPLE_PATH_IMAGE]))
                                                                    (REWRITE_TAC
                                                                    [INFINITE;
                                                                    FINITE_EMPTY;
                                                                    FINITE_SING]);
                                                                    REPEAT
                                                                    DISCH_TAC])
                                                                    (MP_TAC
                                                                    (ASSUME
                                                                    `(a:real^2) IN path_image g0`)))
                                                                    (GEN_REWRITE_TAC
                                                                    ((o)
                                                                    LAND_CONV
                                                                    RAND_CONV)
                                                                    [path_image]))
                                                                    (REWRITE_TAC
                                                                    [IN_IMAGE;
                                                                    LEFT_IMP_EXISTS_THM]))
                                                                    (X_GEN_TAC
                                                                    `t:real^1`))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    STRIP_ASSUME_TAC
                                                                    GSYM)))
                                                                    (ABBREV_TAC
                                                                    `g1:real^1->real^2 = shiftpath t g0`))
                                                                    (SUBGOAL_THEN
                                                                    `path_image g0 = path_image g1 /\
    rectifiable_path g1 /\
    simple_path g1 /\
    pathstart g1 = a /\
    pathfinish g1 :real^2 = a /\
    convex(inside(path_image g1)) /\
    path_length g1 = L`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    SUBST1_TAC
                                                                    SYM))
                                                                    (ASM_SIMP_TAC
                                                                    [RECTIFIABLE_PATH_SHIFTPATH;
                                                                    SIMPLE_PATH_SHIFTPATH;
                                                                    CLOSED_SHIFTPATH;
                                                                    PATH_IMAGE_SHIFTPATH;
                                                                    PATH_LENGTH_SHIFTPATH]))
                                                                    (EXPAND_TAC
                                                                    "a"))
                                                                    (MATCH_MP_TAC
                                                                    PATHSTART_SHIFTPATH))
                                                                    (ASM_MESON_TAC
                                                                    [IN_INTERVAL_1;
                                                                    DROP_VEC]);
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (DISCH_THEN
                                                                    (CONJUNCTS_THEN2
                                                                    SUBST_ALL_TAC
                                                                    STRIP_ASSUME_TAC))
                                                                    (REPEAT
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    (K
                                                                    ALL_TAC)
                                                                    (check
                                                                    ((o)
                                                                    (free_in
                                                                    `g0:real^1->real^2`)
                                                                    concl))))))
                                                                    (UNDISCH_THEN
                                                                    `(t:real^1) IN interval[vec 0,vec 1]`
                                                                    (K
                                                                    ALL_TAC)))
                                                                    (FIRST_ASSUM
                                                                    ((o)
                                                                    ASSUME_TAC
                                                                    (MATCH_MP
                                                                    SIMPLE_PATH_IMP_PATH)))])
                                                                    (MP_TAC
                                                                    (ISPEC
                                                                    `g1:real^1->real^2`
                                                                    ARC_LENGTH_REPARAMETRIZATION)))
                                                                    ANTS_TAC)
                                                                    [
                                                                    FIRST_X_ASSUM
                                                                    ACCEPT_TAC;
                                                                    ALL_TAC])
                                                                    (DISCH_THEN
                                                                    (X_CHOOSE_THEN
                                                                    `g2:real^1->real^2`
                                                                    MP_TAC)))
                                                                    (DISCH_THEN
                                                                    (CONJUNCTS_THEN2
                                                                    ASSUME_TAC
                                                                    MP_TAC)))
                                                                    (REPLICATE_TAC
                                                                    3
                                                                    (DISCH_THEN
                                                                    (CONJUNCTS_THEN2
                                                                    ((o)
                                                                    SUBST_ALL_TAC
                                                                    SYM)
                                                                    MP_TAC))))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    STRIP_TAC)
                                                                    (REPEAT
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    (K
                                                                    ALL_TAC)
                                                                    (check
                                                                    ((o)
                                                                    (free_in
                                                                    `g1:real^1->real^2`)
                                                                    concl))))))
                                                                    (SUBGOAL_THEN
                                                                    `(\t. lift((g2:real^1->real^2)(t)$2)) integrable_on interval[vec 0,vec 1]`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    INTEGRABLE_CONTINUOUS)
                                                                    (MATCH_MP_TAC
                                                                    CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE))
                                                                    (MATCH_MP_TAC
                                                                    LIPSCHITZ_IMP_CONTINUOUS_ON))
                                                                    (EXISTS_TAC
                                                                    `L:real`))
                                                                    (ASM_REWRITE_TAC
                                                                    [
                                                                    GSYM dist]);
                                                                    REWRITE_TAC
                                                                    [integrable_on;
                                                                    LEFT_IMP_EXISTS_THM]])
                                                                    (REWRITE_TAC
                                                                    [FORALL_LIFT]))
                                                                    (X_GEN_TAC
                                                                    `av:real`))
                                                                    DISCH_TAC)
                                                                    (ABBREV_TAC
                                                                    `origin:real^2 = vector[(a:real^2)$1;av]`))
                                                                    (SUBGOAL_THEN
                                                                    `(origin:real^2)$1 = (a:real^2)$1 /\
                (origin:real^2)$2 = av`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
                                                                    (EXPAND_TAC
                                                                    "origin")
                                                                    (REWRITE_TAC
                                                                    [VECTOR_2]);
                                                                    POP_ASSUM
                                                                    (K
                                                                    ALL_TAC)])
                                                                    (POP_ASSUM_LIST
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (end_itlist
                                                                    CONJ))
                                                                    rev)))
                                                                    (GEOM_ORIGIN_TAC
                                                                    `origin:real^2`))
                                                                    (REWRITE_TAC
                                                                    [VECTOR_ADD_COMPONENT;
                                                                    VEC_COMPONENT;
                                                                    REAL_EQ_ADD_LCANCEL]))
                                                                    (REWRITE_TAC
                                                                    [REAL_LE_LADD;
                                                                    REAL_ADD_RID]))
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    `origin:real^2`;
                                                                    `b:real^2`;
                                                                    `baseline:real`;
                                                                    `a:real^2`;
                                                                    `av:real`;
                                                                    `L:real`;
                                                                    `g:real^1->real^2`]))
                                                                    STRIP_TAC)
                                                                    (DISCH_THEN
                                                                    (CONJUNCTS_THEN2
                                                                    ((o)
                                                                    MP_TAC
                                                                    SYM)
                                                                    SUBST_ALL_TAC)))
                                                                    (DISCH_THEN
                                                                    (fun th
                                                                    ->
                                                                    then_
                                                                    (then_
                                                                    (POP_ASSUM
                                                                    MP_TAC)
                                                                    (SUBST_ALL_TAC
                                                                    th))
                                                                    (ASSUME_TAC
                                                                    th))))
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `vec 0:real^1`;
                                                                    `vec 1:real^1`;
                                                                    `--lift av`]
                                                                    HAS_INTEGRAL_CONST)))
                                                                    (REWRITE_TAC
                                                                    [CONTENT_UNIT_1;
                                                                    IMP_IMP]))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (MATCH_MP
                                                                    HAS_INTEGRAL_ADD))))
                                                                    (REWRITE_TAC
                                                                    [VECTOR_ADD_ASSOC;
                                                                    LIFT_ADD;
                                                                    VECTOR_ADD_LINV;
                                                                    VECTOR_ADD_LID;
                                                                    VECTOR_MUL_LID]))
                                                                    STRIP_TAC)
                                                                    (SUBGOAL_THEN
                                                                    `(g:real^1->real^2) absolutely_continuous_on interval[vec 0,vec 1]`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    LIPSCHITZ_IMP_ABSOLUTELY_CONTINUOUS)
                                                                    (REWRITE_TAC
                                                                    [BOUNDED_INTERVAL;
                                                                    GSYM dist]))
                                                                    (ASM_MESON_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    (FIRST_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    ABSOLUTELY_CONTINUOUS_ON_IMP_HAS_BOUNDED_VARIATION_ON)))))
                                                                    (REWRITE_TAC
                                                                    [BOUNDED_INTERVAL]))
                                                                    DISCH_TAC)
                                                                    (FIRST_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (MATCH_MP
                                                                    LEBESGUE_DIFFERENTIATION_THEOREM_COMPACT))))
                                                                    (ABBREV_TAC
                                                                    `s = {x | x IN interval[vec 0,vec 1] /\
              ~((g:real^1->real^2) differentiable at x)}`))
                                                                    DISCH_TAC)
                                                                    (SUBGOAL_THEN
                                                                    `?g':real^1->real^2.
        !x. x IN interval[vec 0,vec 1] /\ ~(x IN s)
            ==> (g has_vector_derivative g' x) (at x)`
                                                                    STRIP_ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (EXISTS_TAC
                                                                    `\x. vector_derivative (g:real^1->real^2) (at x)`)
                                                                    (ASM_REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    VECTOR_DERIVATIVE_WORKS]))
                                                                    (EXPAND_TAC
                                                                    "s"))
                                                                    (SIMP_TAC
                                                                    [IN_ELIM_THM;
                                                                    IMP_CONJ]);
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `!t. t IN interval[vec 0,vec 1]
        ==> (g':real^1->real^2) absolutely_integrable_on interval[vec 0,t] /\
            integral (interval[vec 0,t]) g' = g t - a`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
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
                                                                    GEN_TAC
                                                                    DISCH_TAC)
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `g:real^1->real^2`;
                                                                    `g':real^1->real^2`;
                                                                    `vec 0:real^1`;
                                                                    `vec 1:real^1`]
                                                                    ABSOLUTE_INTEGRAL_ABSOLUTELY_CONTINUOUS_DERIVATIVE_EQ)))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    snd)
                                                                    EQ_IMP_RULE)))
                                                                    ANTS_TAC)
                                                                    [
                                                                    ASM_MESON_TAC
                                                                    [IN_DIFF;
                                                                    HAS_VECTOR_DERIVATIVE_AT_WITHIN];
                                                                    REWRITE_TAC
                                                                    [HAS_INTEGRAL_INTEGRABLE_INTEGRAL]])
                                                                    (RULE_ASSUM_TAC
                                                                    (REWRITE_RULE
                                                                    [pathstart])))
                                                                    (ASM_SIMP_TAC
                                                                    []))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    CONJUNCT1)))
                                                                    (MATCH_MP_TAC
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ_ALT]
                                                                    ABSOLUTELY_INTEGRABLE_ON_SUBINTERVAL)))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (GEN_REWRITE_RULE
                                                                    I
                                                                    [IN_INTERVAL_1]))))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_INTERVAL_1;
                                                                    DROP_VEC;
                                                                    LIFT_DROP]))
                                                                    REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `!x. x IN interval[vec 0,vec 1]
        ==> (\x. lift(norm((g':real^1->real^2) x))) absolutely_integrable_on
            interval[vec 0,x] /\
            integral (interval[vec 0,x]) (\x. lift(norm(g' x))) =
            L % x`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (X_GEN_TAC
                                                                    `x:real^1`)
                                                                    DISCH_TAC)
                                                                    (FIRST_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (GEN_REWRITE_RULE
                                                                    I
                                                                    [IN_INTERVAL_1]))))
                                                                    (REWRITE_TAC
                                                                    [DROP_VEC]))
                                                                    STRIP_TAC)
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `g:real^1->real^2`;
                                                                    `vec 0:real^1`;
                                                                    `x:real^1`]
                                                                    PATH_LENGTH_SUBPATH)))
                                                                    (ASM_SIMP_TAC
                                                                    [SEGMENT_1;
                                                                    DROP_VEC]))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    LIFT_EQ;
                                                                    LIFT_CMUL;
                                                                    LIFT_DROP]))
                                                                    (DISCH_THEN
                                                                    SUBST1_TAC))
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `g:real^1->real^2`;
                                                                    `g':real^1->real^2`;
                                                                    `vec 0:real^1`;
                                                                    `x:real^1`;
                                                                    `s:real^1->bool`]
                                                                    VECTOR_VARIATION_INTEGRAL_NORM_DERIVATIVE_GEN)))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    ANTS_TAC)
                                                                    [
                                                                    thenl_
                                                                    CONJ_TAC
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    ABSOLUTELY_CONTINUOUS_ON_SUBSET))))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (GEN_REWRITE_RULE
                                                                    I
                                                                    [IN_INTERVAL_1]))))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_INTERVAL_1;
                                                                    DROP_VEC;
                                                                    LIFT_DROP]))
                                                                    REAL_ARITH_TAC;
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [IN_INTERVAL_1;
                                                                    LIFT_DROP;
                                                                    DROP_VEC;
                                                                    IN_DIFF])
                                                                    (REPEAT
                                                                    STRIP_TAC))
                                                                    (MATCH_MP_TAC
                                                                    HAS_VECTOR_DERIVATIVE_AT_WITHIN))
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC))
                                                                    (ASM_REWRITE_TAC
                                                                    [IN_INTERVAL_1;
                                                                    LIFT_DROP;
                                                                    DROP_VEC;
                                                                    IN_DIFF]))
                                                                    ASM_REAL_ARITH_TAC];
                                                                    SIMP_TAC
                                                                    [ABSOLUTELY_INTEGRABLE_NORM;
                                                                    LIFT_DROP]];
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `!x. x IN interval[vec 0,vec 1] /\ ~(x IN s)
        ==> norm((g':real^1->real^2) x) <= L`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (REPEAT
                                                                    STRIP_TAC)
                                                                    (SUBGOAL_THEN
                                                                    `L = norm(lift L)`
                                                                    SUBST1_TAC))
                                                                    [
                                                                    ASM_SIMP_TAC
                                                                    [NORM_LIFT;
                                                                    REAL_ARITH
                                                                    `&0 < l ==> abs l = l`];
                                                                    MATCH_MP_TAC
                                                                    NORM_VECTOR_DERIVATIVES_LE_WITHIN])
                                                                    (MAP_EVERY
                                                                    EXISTS_TAC
                                                                    [
                                                                    `g:real^1->real^2`;
                                                                    `\x:real^1. L % x`;
                                                                    `x:real^1`;
                                                                    `interval[vec 0:real^1,vec 1]`]))
                                                                    (ASM_SIMP_TAC
                                                                    [HAS_VECTOR_DERIVATIVE_AT_WITHIN]))
                                                                    (REWRITE_TAC
                                                                    [LIFT_EQ_CMUL]))
                                                                    (SIMP_TAC
                                                                    [HAS_VECTOR_DERIVATIVE_ID;
                                                                    HAS_VECTOR_DERIVATIVE_CMUL]))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (W
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (PART_MATCH
                                                                    ((o)
                                                                    lhand
                                                                    rand)
                                                                    LIMPT_OF_CONVEX))
                                                                    snd))
                                                                    (ASM_REWRITE_TAC
                                                                    [CONVEX_INTERVAL;
                                                                    GSYM
                                                                    INTERVAL_SING]))
                                                                    (DISCH_THEN
                                                                    SUBST1_TAC))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (AP_TERM
                                                                    `interior:(real^1->bool)->real^1->bool`))))
                                                                    (REWRITE_TAC
                                                                    [INTERVAL_SING;
                                                                    INTERIOR_INTERVAL]))
                                                                    (REWRITE_TAC
                                                                    [INTERVAL_NE_EMPTY_1;
                                                                    DROP_VEC;
                                                                    REAL_LT_01]);
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [EVENTUALLY_WITHIN])
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    VECTOR_SUB_LDISTRIB;
                                                                    NORM_MUL]))
                                                                    (ASM_SIMP_TAC
                                                                    [
                                                                    GSYM dist;
                                                                    REAL_ARITH
                                                                    `&0 < l ==> abs l = l`]))
                                                                    (MESON_TAC
                                                                    [REAL_LT_01])];
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `(\x. lift(norm((g':real^1->real^2) x) pow 2))
    absolutely_integrable_on interval[vec 0,vec 1]`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE_AE)
                                                                    (EXISTS_TAC
                                                                    `\x:real^1. lift(L pow 2)`))
                                                                    (EXISTS_TAC
                                                                    `s:real^1->bool`))
                                                                    (REWRITE_TAC
                                                                    [INTEGRABLE_CONST;
                                                                    NORM_LIFT;
                                                                    REAL_ABS_NORM;
                                                                    LIFT_DROP;
                                                                    REAL_ABS_POW;
                                                                    IN_DIFF;
                                                                    GSYM
                                                                    REAL_LE_SQUARE_ABS]))
                                                                    (ASM_SIMP_TAC
                                                                    [
                                                                    REAL_ARITH
                                                                    `&0 < l ==> abs l = l`]))
                                                                    (MATCH_MP_TAC
                                                                    MEASURABLE_ON_LIFT_POW))
                                                                    (CONV_TAC
                                                                    NUM_REDUCE_CONV))
                                                                    (MATCH_MP_TAC
                                                                    MEASURABLE_ON_NORM))
                                                                    (ASM_MESON_TAC
                                                                    [ENDS_IN_UNIT_INTERVAL;
                                                                    ABSOLUTELY_INTEGRABLE_MEASURABLE]);
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `integral (interval[vec 0,vec 1])
             (\x. lift(norm((g':real^1->real^2) x) pow 2)) =
    lift(L pow 2)`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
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
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    EQ_TRANS)
                                                                    (EXISTS_TAC
                                                                    `integral (interval[vec 0,vec 1]) (\x:real^1. lift(L pow 2))`))
                                                                    CONJ_TAC)
                                                                    [
                                                                    GEN_REWRITE_TAC
                                                                    I
                                                                    [
                                                                    GSYM
                                                                    DROP_EQ];
                                                                    then_
                                                                    (REWRITE_TAC
                                                                    [INTEGRAL_CONST;
                                                                    CONTENT_UNIT_1;
                                                                    GSYM
                                                                    LIFT_CMUL])
                                                                    (REWRITE_TAC
                                                                    [REAL_MUL_LID])])
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    REAL_LE_ANTISYM]))
                                                                    CONJ_TAC)
                                                                    (MATCH_MP_TAC
                                                                    INTEGRAL_DROP_LE_AE))
                                                                    (ASM_SIMP_TAC
                                                                    [INTEGRABLE_CONST;
                                                                    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]))
                                                                    (REWRITE_TAC
                                                                    [LIFT_DROP;
                                                                    GSYM
                                                                    REAL_LE_SQUARE_ABS;
                                                                    REAL_ABS_NORM]))
                                                                    (ASM_SIMP_TAC
                                                                    [IN_DIFF;
                                                                    REAL_ARITH
                                                                    `&0 < l ==> abs l = l`]))
                                                                    [
                                                                    ASM_MESON_TAC
                                                                    [];
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `((\x. lift(L - norm((g':real^1->real^2) x))) has_integral (vec 0))
       (interval[vec 0,vec 1] DIFF s)`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    HAS_INTEGRAL_SPIKE_SET)
                                                                    (EXISTS_TAC
                                                                    `interval[vec 0:real^1,vec 1]`))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    NEGLIGIBLE_SUBSET)
                                                                    (EXISTS_TAC
                                                                    `s:real^1->bool`))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (SET_TAC
                                                                    []);
                                                                    REWRITE_TAC
                                                                    [LIFT_SUB]])
                                                                    (SUBGOAL_THEN
                                                                    `vec 0 = content(interval[vec 0:real^1,vec 1]) % lift L - lift L`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
                                                                    (REWRITE_TAC
                                                                    [CONTENT_UNIT_1;
                                                                    LIFT_CMUL])
                                                                    (CONV_TAC
                                                                    VECTOR_ARITH);
                                                                    DISCH_THEN
                                                                    (fun th
                                                                    ->
                                                                    GEN_REWRITE_TAC
                                                                    LAND_CONV
                                                                    [th])])
                                                                    (MATCH_MP_TAC
                                                                    HAS_INTEGRAL_SUB))
                                                                    (REWRITE_TAC
                                                                    [HAS_INTEGRAL_CONST]))
                                                                    (ASM_SIMP_TAC
                                                                    [HAS_INTEGRAL_INTEGRABLE_INTEGRAL;
                                                                    ENDS_IN_UNIT_INTERVAL;
                                                                    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    LIFT_EQ_CMUL]);
                                                                    ALL_TAC])
                                                                    (W
                                                                    ((o)
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (PART_MATCH
                                                                    ((o)
                                                                    lhand
                                                                    rand)
                                                                    HAS_INTEGRAL_NEGLIGIBLE_EQ))
                                                                    lhand)
                                                                    snd)))
                                                                    (REWRITE_TAC
                                                                    [IMP_CONJ;
                                                                    RIGHT_FORALL_IMP_THM]))
                                                                    (REWRITE_TAC
                                                                    [IMP_IMP;
                                                                    FORALL_1;
                                                                    DIMINDEX_1]))
                                                                    (REWRITE_TAC
                                                                    [LIFT_DROP;
                                                                    GSYM drop;
                                                                    IN_DIFF]))
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_SUB_LE]))
                                                                    (GEN_REWRITE_TAC
                                                                    I
                                                                    [IMP_CONJ]))
                                                                    (DISCH_THEN
                                                                    SUBST1_TAC))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    LIFT_NUM;
                                                                    LIFT_EQ]))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    REAL_ARITH
                                                                    `x - y:real = &0 <=> y = x`]))
                                                                    (REWRITE_TAC
                                                                    [LIFT_NUM]))
                                                                    STRIP_TAC)
                                                                    (EXISTS_TAC
                                                                    `s UNION {x | (x IN interval[vec 0,vec 1] /\ ~(x IN s)) /\
                    ~(norm ((g':real^1->real^2) x) = L)}`))
                                                                    (ASM_REWRITE_TAC
                                                                    [NEGLIGIBLE_UNION_EQ]))
                                                                    (REWRITE_TAC
                                                                    [IN_UNION;
                                                                    IN_ELIM_THM]))
                                                                    (MESON_TAC
                                                                    [REAL_LE_REFL]);
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `(\t. lift(g'(t)$1 * (g:real^1->real^2)(t)$2)) integrable_on
    interval[vec 0,vec 1] /\
    norm(integral (interval[vec 0,vec 1])
                  (\t. lift((g':real^1->real^2)(t)$1 * g(t)$2))) =
    measure(inside(path_image g))`
                                                                    STRIP_ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    GREEN_AREA_THEOREM)
                                                                    (MAP_EVERY
                                                                    EXISTS_TAC
                                                                    [
                                                                    `s:real^1->bool`;
                                                                    `a:real^2`]))
                                                                    (ASM_SIMP_TAC
                                                                    [IN_DIFF;
                                                                    dist]))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    SUBST1_TAC
                                                                    (MATCH_MP
                                                                    (VECTOR_ARITH
                                                                    `b - a:real^N = c ==> b = a + c`)))))
                                                                    (ASM_REWRITE_TAC
                                                                    [VECTOR_ADD_COMPONENT;
                                                                    VECTOR_MUL_COMPONENT]))
                                                                    (SIMP_TAC
                                                                    [BASIS_COMPONENT;
                                                                    DIMINDEX_2;
                                                                    ARITH]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `?sgn. sgn pow 2 = &1 /\
          ((\x. lift((g':real^1->real^2)(x)$1 * g(x)$2)) has_integral
           sgn % lift(measure(inside(path_image(g:real^1->real^2)))))
          (interval[vec 0,vec 1])`
                                                                    STRIP_ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (ASM_SIMP_TAC
                                                                    [HAS_INTEGRAL_INTEGRABLE_INTEGRAL])
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (GEN_REWRITE_RULE
                                                                    LAND_CONV
                                                                    [NORM_1]))))
                                                                    (REWRITE_TAC
                                                                    [real_abs]))
                                                                    COND_CASES_TAC)
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    SUBST1_TAC
                                                                    SYM)))
                                                                    [
                                                                    EXISTS_TAC
                                                                    `&1:real`;
                                                                    EXISTS_TAC
                                                                    `--(&1):real`])
                                                                    (ASM_REWRITE_TAC
                                                                    [LIFT_DROP;
                                                                    LIFT_NEG]))
                                                                    (REWRITE_TAC
                                                                    [VECTOR_MUL_LNEG;
                                                                    VECTOR_MUL_RNEG;
                                                                    VECTOR_NEG_NEG]))
                                                                    (CONV_TAC
                                                                    REAL_RAT_REDUCE_CONV))
                                                                    (REWRITE_TAC
                                                                    [VECTOR_MUL_LID]);
                                                                    ALL_TAC])
                                                                    (SIMP_TAC
                                                                    [PI_POS;
                                                                    REAL_ARITH
                                                                    `&0:real < &4 * x <=> &0 < x`;
                                                                    REAL_LE_RDIV_EQ;
                                                                    REAL_FIELD
                                                                    `&0 < z ==> (x = y / (&4 * z) <=> y - x * &4 * z = &0)`]))
                                                                    (ONCE_REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    REAL_SUB_LE]))
                                                                    (SUBGOAL_THEN
                                                                    `((\x. lift(((g':real^1->real^2) x$1 -
                &2 * pi * sgn * (g:real^1->real^2)(x)$2) pow 2 +
               (g'(x)$2 pow 2 - (&2 * pi * g(x)$2) pow 2)))
     has_integral lift(L pow 2 - measure (inside (path_image g)) * &4 * pi))
    (interval[vec 0,vec 1])`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (ASM_SIMP_TAC
                                                                    [
                                                                    REAL_RING
                                                                    `s pow 2 = &1
         ==> (x' - &2 * pi * s * y) pow 2 + (y' pow 2 - (&2 * pi * y) pow 2) =
             (x' pow 2 + y' pow 2) - &4 * pi * s * x' * y`])
                                                                    (REWRITE_TAC
                                                                    [LIFT_SUB]))
                                                                    (MATCH_MP_TAC
                                                                    HAS_INTEGRAL_SUB))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    DOT_2;
                                                                    REAL_POW_2])
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    REAL_POW_2;
                                                                    GSYM
                                                                    NORM_POW_2]))
                                                                    (ASM_SIMP_TAC
                                                                    [HAS_INTEGRAL_INTEGRABLE_INTEGRAL;
                                                                    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]);
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (FIRST_X_ASSUM
                                                                    (fun th
                                                                    ->
                                                                    REWRITE_TAC
                                                                    [
                                                                    MATCH_MP
                                                                    (REAL_RING
                                                                    `s pow 2 = &1 ==> x * &4 * pi = &4 * pi * s * s * x`)
                                                                    th]))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    REAL_ARITH
                                                                    `x * &4 * pi = &4 * pi * x`]))
                                                                    (REWRITE_TAC
                                                                    [LIFT_CMUL]))
                                                                    (REPLICATE_TAC
                                                                    3
                                                                    (MATCH_MP_TAC
                                                                    HAS_INTEGRAL_CMUL)))
                                                                    (RULE_ASSUM_TAC
                                                                    (REWRITE_RULE
                                                                    [LIFT_CMUL])))
                                                                    (ASM_REWRITE_TAC
                                                                    [])];
                                                                    ALL_TAC])
                                                                    (ASM_CASES_TAC
                                                                    `inside(path_image g):real^2->bool = {}`))
                                                                    [
                                                                    then_
                                                                    (ASM_REWRITE_TAC
                                                                    [MEASURE_EMPTY;
                                                                    REAL_MUL_LZERO;
                                                                    REAL_SUB_RZERO])
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_LE_POW_2;
                                                                    REAL_POW_EQ_0;
                                                                    ARITH_EQ;
                                                                    REAL_LT_IMP_NZ]);
                                                                    ALL_TAC])
                                                                    (MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `\x. (g:real^1->real^2)(lift x)$2`;
                                                                    `\x. (g':real^1->real^2)(lift x)$2`]
                                                                    SCALED_WIRTINGER_INEQUALITY)))
                                                                    (ASM_REWRITE_TAC
                                                                    [LIFT_NUM]))
                                                                    (GEN_REWRITE_TAC
                                                                    LAND_CONV
                                                                    [
                                                                    TAUT
                                                                    `(p ==> q /\ r) <=> p ==> q /\ (q ==> r)`]))
                                                                    (SIMP_TAC
                                                                    [REAL_INTEGRAL;
                                                                    REAL_POW_MUL;
                                                                    REAL_INTEGRAL_LMUL;
                                                                    REAL_INTEGRABLE_LMUL]))
                                                                    (REWRITE_TAC
                                                                    [IMAGE_LIFT_REAL_INTERVAL;
                                                                    LIFT_NUM]))
                                                                    (REWRITE_TAC
                                                                    [has_real_integral;
                                                                    REAL_INTEGRABLE_ON;
                                                                    o_DEF;
                                                                    LIFT_DROP;
                                                                    IMAGE_LIFT_REAL_INTERVAL;
                                                                    LIFT_NUM]))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    REAL_ARITH
                                                                    `drop x <= drop y <=> &0 <= drop y - drop x`]))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    MESON
                                                                    [DROP_EQ;
                                                                    REAL_SUB_0]
                                                                    `drop x = drop y <=> drop y - drop x = &0`]))
                                                                    (SIMP_TAC
                                                                    [
                                                                    GSYM
                                                                    DROP_SUB;
                                                                    GSYM
                                                                    INTEGRAL_SUB;
                                                                    LIFT_CMUL;
                                                                    INTEGRABLE_CMUL]))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    REAL_POW_MUL;
                                                                    GSYM
                                                                    LIFT_CMUL;
                                                                    GSYM
                                                                    LIFT_SUB]))
                                                                    (SUBST1_TAC
                                                                    (SYM
                                                                    (ISPEC
                                                                    `g:real^1->real^2`
                                                                    pathstart))))
                                                                    (SUBST1_TAC
                                                                    (SYM
                                                                    (ISPEC
                                                                    `g:real^1->real^2`
                                                                    pathfinish))))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (GEN_REWRITE_TAC
                                                                    LAND_CONV
                                                                    [IMP_CONJ]))
                                                                    ANTS_TAC)
                                                                    [
                                                                    thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [FORALL_DROP;
                                                                    IN_REAL_INTERVAL;
                                                                    LIFT_DROP])
                                                                    (X_GEN_TAC
                                                                    `x:real^1`))
                                                                    STRIP_TAC)
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `\x. lift((g:real^1->real^2) x$2)`;
                                                                    `\x. lift((g':real^1->real^2) x$2)`;
                                                                    `s:real^1->bool`;
                                                                    `vec 0:real^1`;
                                                                    `x:real^1`]
                                                                    FUNDAMENTAL_THEOREM_OF_CALCULUS_ABSOLUTELY_CONTINUOUS)))
                                                                    (ASM_REWRITE_TAC
                                                                    [DROP_VEC]))
                                                                    (SUBST1_TAC
                                                                    (SYM
                                                                    (ISPEC
                                                                    `g:real^1->real^2`
                                                                    pathstart))))
                                                                    (ASM_REWRITE_TAC
                                                                    [LIFT_SUB]))
                                                                    (DISCH_THEN
                                                                    MATCH_MP_TAC))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `2`))
                                                                    (GEN_REWRITE_RULE
                                                                    I
                                                                    [ABSOLUTELY_CONTINUOUS_ON_COMPONENTWISE])))
                                                                    (REWRITE_TAC
                                                                    [DIMINDEX_2;
                                                                    ARITH]))
                                                                    (MATCH_MP_TAC
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ_ALT]
                                                                    ABSOLUTELY_CONTINUOUS_ON_SUBSET)))
                                                                    (ASM_REWRITE_TAC
                                                                    [SUBSET_INTERVAL_1;
                                                                    DROP_VEC;
                                                                    REAL_LE_REFL]);
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (X_GEN_TAC
                                                                    `y:real^1`)
                                                                    (REWRITE_TAC
                                                                    [IN_INTERVAL_1;
                                                                    DROP_VEC;
                                                                    IN_DIFF]))
                                                                    STRIP_TAC)
                                                                    (MATCH_MP_TAC
                                                                    HAS_VECTOR_DERIVATIVE_AT_WITHIN))
                                                                    (MATCH_MP_TAC
                                                                    HAS_VECTOR_DERIVATIVE_LIFT_COMPONENT_AT))
                                                                    (REWRITE_TAC
                                                                    [DIMINDEX_2;
                                                                    ARITH]))
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC))
                                                                    (ASM_REWRITE_TAC
                                                                    [IN_INTERVAL_1;
                                                                    DROP_VEC]))
                                                                    ASM_REAL_ARITH_TAC];
                                                                    ALL_TAC])
                                                                    (MATCH_MP_TAC
                                                                    (TAUT
                                                                    `p /\ (p /\ q ==> r ==> s) ==> (p ==> q /\ (q ==> r)) ==> s`)))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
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
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE)
                                                                    (MATCH_MP_TAC
                                                                    MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE))
                                                                    (EXISTS_TAC
                                                                    `\x. lift(norm((g':real^1->real^2) x) pow 2)`))
                                                                    (ASM_SIMP_TAC
                                                                    [ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]))
                                                                    (REWRITE_TAC
                                                                    [NORM_1;
                                                                    LIFT_DROP;
                                                                    REAL_ABS_POW;
                                                                    GSYM
                                                                    REAL_LE_SQUARE_ABS]))
                                                                    (REWRITE_TAC
                                                                    [REAL_ABS_ABS;
                                                                    REAL_ABS_NORM;
                                                                    COMPONENT_LE_NORM]))
                                                                    (MATCH_MP_TAC
                                                                    MEASURABLE_ON_LIFT_POW))
                                                                    (REWRITE_TAC
                                                                    [ARITH_EQ]))
                                                                    (SUBGOAL_THEN
                                                                    `(g':real^1->real^2) absolutely_integrable_on interval[vec 0,vec 1]`
                                                                    MP_TAC))
                                                                    [
                                                                    ASM_MESON_TAC
                                                                    [ENDS_IN_UNIT_INTERVAL];
                                                                    ALL_TAC])
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (MATCH_MP
                                                                    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE))))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (MATCH_MP
                                                                    INTEGRABLE_IMP_MEASURABLE))))
                                                                    (GEN_REWRITE_TAC
                                                                    LAND_CONV
                                                                    [MEASURABLE_ON_COMPONENTWISE]))
                                                                    (DISCH_THEN
                                                                    MATCH_MP_TAC))
                                                                    (REWRITE_TAC
                                                                    [DIMINDEX_2;
                                                                    ARITH]);
                                                                    STRIP_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `(\x. lift((g':real^1->real^2)x$2 pow 2 -
              (&2 * pi * (g:real^1->real^2)x$2) pow 2))
     integrable_on interval[vec 0,vec 1]`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [REAL_MUL_ASSOC;
                                                                    LIFT_SUB])
                                                                    (ONCE_REWRITE_TAC
                                                                    [REAL_POW_MUL]))
                                                                    (REWRITE_TAC
                                                                    [LIFT_CMUL]))
                                                                    (ASM_SIMP_TAC
                                                                    [INTEGRABLE_SUB;
                                                                    INTEGRABLE_CMUL]);
                                                                    GEN_REWRITE_TAC
                                                                    LAND_CONV
                                                                    [integrable_on]])
                                                                    (DISCH_THEN
                                                                    (X_CHOOSE_THEN
                                                                    `w:real^1`
                                                                    MP_TAC)))
                                                                    (DISCH_THEN
                                                                    (fun th
                                                                    ->
                                                                    then_
                                                                    (SUBST1_TAC
                                                                    (MATCH_MP
                                                                    INTEGRAL_UNIQUE
                                                                    th))
                                                                    (MP_TAC
                                                                    th))))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (check
                                                                    ((o)
                                                                    (can
                                                                    (term_match
                                                                    []
                                                                    `(f has_integral y) s`))
                                                                    concl)))))
                                                                    (GEN_REWRITE_TAC
                                                                    I
                                                                    [IMP_IMP]))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (MATCH_MP
                                                                    HAS_INTEGRAL_SUB))))
                                                                    (REWRITE_TAC
                                                                    [LIFT_ADD;
                                                                    VECTOR_ARITH
                                                                    `(a + b) - b:real^N = a`]))
                                                                    (DISCH_THEN
                                                                    (fun th
                                                                    ->
                                                                    then_
                                                                    (ASSUME_TAC
                                                                    th)
                                                                    (MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ]
                                                                    HAS_INTEGRAL_DROP_POS)
                                                                    th)))))
                                                                    (REWRITE_TAC
                                                                    [LIFT_DROP;
                                                                    REAL_LE_POW_2;
                                                                    DROP_SUB]))
                                                                    (ABBREV_TAC
                                                                    `d = L pow 2 -
        measure(inside(path_image g:real^2->bool)) * &4 * pi - drop w`))
                                                                    (SUBGOAL_THEN
                                                                    `L pow 2 - measure(inside(path_image g:real^2->bool)) * &4 * pi =
    d + drop w`
                                                                    SUBST_ALL_TAC))
                                                                    [
                                                                    then_
                                                                    (EXPAND_TAC
                                                                    "d")
                                                                    REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    DISCH_TAC)
                                                                    (DISCH_THEN
                                                                    (CONJUNCTS_THEN2
                                                                    ASSUME_TAC
                                                                    MP_TAC)))
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_LE_ADD;
                                                                    REAL_ARITH
                                                                    `&0 <= x /\ &0 <= y ==> (x + y:real = &0 <=> x = &0 /\ y = &0)`]))
                                                                    (ASM_CASES_TAC
                                                                    `d:real = &0`))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (ASM_CASES_TAC
                                                                    `drop w = &0`))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    DISCH_TAC)
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (check
                                                                    ((o)
                                                                    (can
                                                                    (term_match
                                                                    []
                                                                    `(f has_integral y) s`))
                                                                    concl)))))
                                                                    (ASM_REWRITE_TAC
                                                                    [REAL_ADD_RID]))
                                                                    (MP_TAC
                                                                    (ASSUME
                                                                    `drop w = &0`)))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    LIFT_EQ;
                                                                    LIFT_DROP]))
                                                                    (DISCH_THEN
                                                                    SUBST1_TAC))
                                                                    (REWRITE_TAC
                                                                    [VECTOR_SUB_REFL]))
                                                                    (W
                                                                    ((o)
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (PART_MATCH
                                                                    ((o)
                                                                    lhand
                                                                    rand)
                                                                    HAS_INTEGRAL_NEGLIGIBLE_EQ))
                                                                    lhand)
                                                                    snd)))
                                                                    (REWRITE_TAC
                                                                    [IMP_CONJ;
                                                                    RIGHT_FORALL_IMP_THM]))
                                                                    (REWRITE_TAC
                                                                    [IMP_IMP;
                                                                    DIMINDEX_1;
                                                                    FORALL_1]))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM drop;
                                                                    LIFT_DROP;
                                                                    REAL_LE_POW_2]))
                                                                    (GEN_REWRITE_TAC
                                                                    I
                                                                    [IMP_CONJ]))
                                                                    (DISCH_THEN
                                                                    SUBST1_TAC))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    DROP_EQ;
                                                                    DROP_VEC;
                                                                    LIFT_DROP;
                                                                    REAL_POW_EQ_0]))
                                                                    (REWRITE_TAC
                                                                    [ARITH_EQ]))
                                                                    (
                                                                    REWRITE_TAC
                                                                    [
                                                                    TAUT
                                                                    `p /\ ~q <=> ~(p ==> q)`]))
                                                                 (FIRST_X_ASSUM
                                                                    (
                                                                    X_CHOOSE_THEN
                                                                    `C:real`
                                                                    (X_CHOOSE_THEN
                                                                    `A:real`
                                                                    MP_TAC))))
                                                              (GEN_REWRITE_TAC
                                                                 LAND_CONV
                                                                 [FORALL_DROP]))
                                                           (SIMP_TAC
                                                              [IN_INTERVAL_1;
                                                              IN_REAL_INTERVAL;
                                                              LIFT_DROP;
                                                              DROP_VEC]))
                                                        (REWRITE_TAC
                                                           [GSYM DROP_VEC;
                                                           GSYM IN_INTERVAL_1]))
                                                     (REWRITE_TAC
                                                        [DROP_VEC; NOT_IMP]))
                                                  DISCH_TAC) DISCH_TAC)
                                            (SUBGOAL_THEN
                                               `!x. x IN interval[vec 0,vec 1]
        ==> (g:real^1->real^2)x$1 =
            --sgn * C * (cos(&2 * pi * drop x - A) - cos A)`
                                               ASSUME_TAC))
                                         [then_
                                            (then_
                                               (then_
                                                  (then_
                                                     (then_
                                                        (then_
                                                           (thenl_
                                                              (then_
                                                                 (thenl_
                                                                    (
                                                                    then_
                                                                    (then_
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
                                                                    (X_GEN_TAC
                                                                    `x:real^1`)
                                                                    (REWRITE_TAC
                                                                    [IN_INTERVAL_1;
                                                                    DROP_VEC]))
                                                                    STRIP_TAC)
                                                                    (ONCE_REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    REAL_SUB_0]))
                                                                    (CONV_TAC
                                                                    SYM_CONV))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    LIFT_EQ;
                                                                    LIFT_NUM]))
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `\x. lift((g':real^1->real^2) x$1 -
               &2 * pi * sgn * C * sin(&2 * pi * drop x - A))`;
                                                                    `interval[vec 0:real^1,x]`]
                                                                    HAS_INTEGRAL_UNIQUE)))
                                                                    (REWRITE_TAC
                                                                    []))
                                                                    (DISCH_THEN
                                                                    MATCH_MP_TAC))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    HAS_INTEGRAL_NEGLIGIBLE)
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (MESON []
                                                                    `negligible t ==> P t ==> ?s. negligible s /\ P s`)))))
                                                                    (REWRITE_TAC
                                                                    [IN_DIFF;
                                                                    IN_ELIM_THM;
                                                                    IN_INTERVAL_1;
                                                                    DROP_VEC]))
                                                                    (X_GEN_TAC
                                                                    `y:real^1`))
                                                                    (DISCH_THEN
                                                                    (CONJUNCTS_THEN2
                                                                    STRIP_ASSUME_TAC
                                                                    MP_TAC)))
                                                                    (GEN_REWRITE_TAC
                                                                    I
                                                                    [
                                                                    GSYM
                                                                    CONTRAPOS_THM]))
                                                                    (SIMP_TAC
                                                                    [
                                                                    GSYM
                                                                    DROP_EQ;
                                                                    DROP_VEC;
                                                                    LIFT_DROP]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (REWRITE_TAC
                                                                    [LIFT_SUB]))
                                                                    (MATCH_MP_TAC
                                                                    HAS_INTEGRAL_SUB))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (SUBGOAL_THEN
                                                                    `(g':real^1->real^2) absolutely_integrable_on interval[vec 0,x] /\
        integral (interval [vec 0,x]) g' = g x - a`
                                                                    MP_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC)
                                                                    (REWRITE_TAC
                                                                    [IN_INTERVAL_1;
                                                                    DROP_VEC]))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (DISCH_THEN
                                                                    (CONJUNCTS_THEN2
                                                                    ((o)
                                                                    MP_TAC
                                                                    (MATCH_MP
                                                                    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE))
                                                                    MP_TAC)))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    HAS_INTEGRAL_INTEGRABLE_INTEGRAL;
                                                                    GSYM
                                                                    IMP_CONJ_ALT]))
                                                                    (GEN_REWRITE_TAC
                                                                    LAND_CONV
                                                                    [HAS_INTEGRAL_COMPONENTWISE]))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `1`))))
                                                                    (ASM_REWRITE_TAC
                                                                    [DIMINDEX_2;
                                                                    ARITH;
                                                                    VECTOR_SUB_COMPONENT]))
                                                                    (REWRITE_TAC
                                                                    [REAL_SUB_RZERO]);
                                                                    ALL_TAC])
                                                                 (SUBGOAL_THEN
                                                                    `((\x. &2 * pi * sgn * C * sin (&2 * pi * x - A))
       has_real_integral
       (--sgn * C * cos (&2 * pi * drop x - A) -
        --sgn * C * cos (&2 * pi * &0 - A))) (real_interval[&0,drop x])`
                                                                    MP_TAC))
                                                              [then_
                                                                 (then_
                                                                    (
                                                                    then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS)
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (REPEAT
                                                                    STRIP_TAC))
                                                                    REAL_DIFF_TAC)
                                                                 REAL_ARITH_TAC;
                                                              then_
                                                                (REWRITE_TAC
                                                                   [has_real_integral;
                                                                   o_DEF;
                                                                   IMAGE_LIFT_REAL_INTERVAL])
                                                                (REWRITE_TAC
                                                                   [REAL_MUL_RZERO;
                                                                   REAL_SUB_LZERO;
                                                                   COS_NEG])])
                                                           (REWRITE_TAC
                                                              [LIFT_NUM;
                                                              LIFT_DROP]))
                                                        (MATCH_MP_TAC EQ_IMP))
                                                     AP_THM_TAC) AP_TERM_TAC)
                                               AP_TERM_TAC) REAL_ARITH_TAC;
                                         ALL_TAC])
                                      (MAP_EVERY EXISTS_TAC
                                         [`vector[sgn * C * cos A; &0]:real^2`;
                                         `abs C:real`]))
                                   (MATCH_MP_TAC
                                      (SET_RULE
                                         `s SUBSET t /\ ~(s PSUBSET t) ==> s = t`)))
                                CONJ_TAC)
                             [then_
                                (then_
                                   (then_
                                      (then_
                                         (then_
                                            (then_
                                               (then_
                                                  (then_
                                                     (REWRITE_TAC
                                                        [path_image;
                                                        SUBSET;
                                                        FORALL_IN_IMAGE;
                                                        IN_SPHERE])
                                                     (REWRITE_TAC
                                                        [dist;
                                                        NORM_EQ_SQUARE;
                                                        REAL_ABS_POS;
                                                        REAL_POW2_ABS]))
                                                  (X_GEN_TAC
                                                     `x:real^1`))
                                               DISCH_TAC)
                                            (REWRITE_TAC
                                               [DOT_2;
                                               VECTOR_SUB_COMPONENT;
                                               VECTOR_2])) (ASM_SIMP_TAC []))
                                      (MP_TAC
                                         (SPEC
                                            `&2 * pi * drop x - A`
                                            SIN_CIRCLE)))
                                   (UNDISCH_TAC
                                      `(sgn:real) pow 2 = &1`))
                                (CONV_TAC REAL_RING);
                             ALL_TAC])
                          (ABBREV_TAC
                             `z:real^2 = vector[sgn * C * cos A; &0]`))
                       DISCH_TAC)
                    (UNDISCH_TAC
                       `~(inside(path_image g):real^2->bool = {})`))
                 (REWRITE_TAC []))
              (MATCH_MP_TAC INSIDE_BOUNDED_COMPLEMENT_CONNECTED_EMPTY))
           (ASM_SIMP_TAC [BOUNDED_PATH_IMAGE; SIMPLE_PATH_IMP_PATH]))
        (MATCH_MP_TAC JORDAN_BROUWER_NONSEPARATION))
     (MAP_EVERY EXISTS_TAC
        [`sphere(z:real^2,abs C)`;
        `z:real^2`;
        `abs C:real`]))
  (ASM_REWRITE_TAC [DIMINDEX_2; ARITH; HOMEOMORPHIC_REFL]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Part 4: Convexification of an arbitrary rectifiable simple curve.         *)
(* ------------------------------------------------------------------------- *)

let STEP_LEMMA = Miz3_inline.prove
 (`!g:real^1->real^2 a b L.
        simple_path g /\ pathfinish g = pathstart g /\
        (!x y. x IN interval [vec 0,vec 1] /\
               y IN interval [vec 0,vec 1]
               ==> dist(g x,g y) <= L * dist(x,y)) /\
        drop a < drop b /\
        a IN interval[vec 0,vec 1] /\ b IN interval[vec 0,vec 1] /\
        g(a) IN frontier(convex hull (path_image g)) /\
        g(b) IN frontier(convex hull (path_image g)) /\
        IMAGE g (interval(a,b)) INTER frontier(convex hull (path_image g)) = {}
        ==> ?h. simple_path h /\
                pathstart h = pathstart g /\ pathfinish h = pathstart g /\
                (!x y. x IN interval [vec 0,vec 1] /\
                       y IN interval [vec 0,vec 1]
                       ==> dist(h x,h y) <= L * dist(x,y)) /\
                path_length h < path_length g /\
                convex hull (path_image h) = convex hull (path_image g) /\
                (!x. ~(x IN interval(a,b)) ==> h x = g x) /\
                IMAGE h (interval[a,b]) SUBSET
                frontier(convex hull (path_image g))`,
  ("@binding:100/isoperimetric.ml:1730:4:STEP_LEMMA:0", {miz|!(g:real^1->real^2) a b L. (simple_path g /\
pathfinish g = pathstart g /\
(forall x y.
     x IN interval [vec 0,vec 1] /\ y IN interval [vec 0,vec 1]
     ==> dist (g x,g y) <= L * dist (x,y)) /\
drop a < drop b /\
a IN interval [vec 0,vec 1] /\
b IN interval [vec 0,vec 1] /\
g a IN frontier (convex hull path_image g) /\
g b IN frontier (convex hull path_image g) /\
IMAGE g (interval (a,b)) INTER frontier (convex hull path_image g) = {}
==> (exists h.
         simple_path h /\
         pathstart h = pathstart g /\
         pathfinish h = pathstart g /\
         (forall x y.
              x IN interval [vec 0,vec 1] /\
              y IN interval [vec 0,vec 1]
              ==> dist (h x,h y) <= L * dist (x,y)) /\
         path_length h < path_length g /\
         convex hull path_image h = convex hull path_image g /\
         (forall x. ~(x IN interval (a,b)) ==> h x = g x) /\
         IMAGE h (interval [a,b]) SUBSET
         frontier (convex hull path_image g))) by thenl_
  (then_
     (then_
        (thenl_
           (then_
              (thenl_
                 (then_
                    (then_
                       (thenl_
                          (then_
                             (thenl_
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
                                                                 (thenl_
                                                                    (
                                                                    then_
                                                                    (thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (thenl_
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
                                                                    (thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (REPEAT
                                                                    STRIP_TAC)
                                                                    (ASM_CASES_TAC
                                                                    `interval(a:real^1,b) = {}`))
                                                                    [
                                                                    ASM_MESON_TAC
                                                                    [INTERVAL_NE_EMPTY_1];
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `IMAGE (g:real^1->real^2) (interval(a,b)) SUBSET
    interior(convex hull (path_image g))`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `s INTER f = {} ==> s SUBSET f UNION i ==> s SUBSET i`))))
                                                                    (REWRITE_TAC
                                                                    [frontier;
                                                                    GSYM
                                                                    path_image]))
                                                                    (MATCH_MP_TAC
                                                                    (SET_RULE
                                                                    `s SUBSET closure s /\ u SUBSET s
      ==> u SUBSET closure s DIFF interior s UNION interior s`)))
                                                                    (REWRITE_TAC
                                                                    [CLOSURE_SUBSET;
                                                                    path_image]))
                                                                    (MATCH_MP_TAC
                                                                    (SET_RULE
                                                                    `s SUBSET convex hull s /\ t SUBSET s ==> t SUBSET convex hull s`)))
                                                                    (REWRITE_TAC
                                                                    [HULL_SUBSET]))
                                                                    (MATCH_MP_TAC
                                                                    IMAGE_SUBSET))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_INTERVAL_1;
                                                                    DROP_VEC]))
                                                                    (RULE_ASSUM_TAC
                                                                    (REWRITE_RULE
                                                                    [IN_INTERVAL_1;
                                                                    DROP_VEC])))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `~(interior(convex hull (path_image g)):real^2->bool = {})`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (RULE_ASSUM_TAC
                                                                    (REWRITE_RULE
                                                                    [
                                                                    GSYM
                                                                    INTERVAL_NE_EMPTY_1]))
                                                                    (ASM
                                                                    SET_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    (ASM_CASES_TAC
                                                                    `(g:real^1->real^2) a = g b`))
                                                                    [
                                                                    then_
                                                                    (then_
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
                                                                    (then_
                                                                    (FIRST_ASSUM
                                                                    ((o)
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `a:real^1`;
                                                                    `b:real^1`]))
                                                                    CONJUNCT2)
                                                                    (REWRITE_RULE
                                                                    [simple_path])))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    STRIP_TAC)
                                                                    (UNDISCH_TAC
                                                                    `drop a < drop b`))
                                                                    (ASM_REWRITE_TAC
                                                                    [DROP_VEC;
                                                                    REAL_LT_REFL]))
                                                                    (CONV_TAC
                                                                    REAL_RAT_REDUCE_CONV))
                                                                    (UNDISCH_TAC
                                                                    `~(interior(convex hull path_image g):real^2->bool = {})`))
                                                                    (SUBGOAL_THEN
                                                                    `convex hull path_image g:real^2->bool = convex hull IMAGE g {a, b}`
                                                                    (fun th
                                                                    ->
                                                                    REWRITE_TAC
                                                                    [th;
                                                                    IMAGE_CLAUSES;
                                                                    GSYM
                                                                    SEGMENT_CONVEX_HULL;
                                                                    INTERIOR_SEGMENT;
                                                                    DIMINDEX_2;
                                                                    LE_REFL])))
                                                                    (MATCH_MP_TAC
                                                                    CONVEX_HULL_REDUNDANT_SUBSET))
                                                                    (ASM_SIMP_TAC
                                                                    [COMPACT_PATH_IMAGE;
                                                                    SIMPLE_PATH_IMP_PATH]))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (REWRITE_TAC
                                                                    [path_image])
                                                                    (ASM
                                                                    SET_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (REWRITE_RULE
                                                                    [IMP_CONJ_ALT]
                                                                    SUBSET_TRANS)))))
                                                                    (ASM_REWRITE_TAC
                                                                    [path_image;
                                                                    OPEN_CLOSED_INTERVAL_1]))
                                                                    (SET_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `convex hull (IMAGE (g:real^1->real^2)
                  (interval[vec 0,vec 1] DIFF interval(a,b))) =
    convex hull (path_image g) /\
    convex hull (segment[(g:real^1->real^2) a,g b] UNION
                 IMAGE g (interval[vec 0,vec 1] DIFF interval(a,b))) =
    convex hull (path_image g)`
                                                                    STRIP_ASSUME_TAC))
                                                                    [
                                                                    thenl_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    (MESON []
                                                                    `c = b /\ b = a ==> b = a /\ c = a`))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    SUBSET_ANTISYM)
                                                                    (SIMP_TAC
                                                                    [HULL_MONO;
                                                                    SUBSET_UNION]))
                                                                    (MATCH_MP_TAC
                                                                    HULL_MINIMAL))
                                                                    (REWRITE_TAC
                                                                    [CONVEX_CONVEX_HULL]))
                                                                    (REWRITE_TAC
                                                                    [UNION_SUBSET;
                                                                    HULL_SUBSET]))
                                                                    (REWRITE_TAC
                                                                    [SEGMENT_CONVEX_HULL]))
                                                                    (MATCH_MP_TAC
                                                                    HULL_MONO))
                                                                    (REWRITE_TAC
                                                                    [INSERT_SUBSET;
                                                                    EMPTY_SUBSET]))
                                                                    CONJ_TAC)
                                                                    (MATCH_MP_TAC
                                                                    FUN_IN_IMAGE))
                                                                    (ASM_REWRITE_TAC
                                                                    [IN_DIFF;
                                                                    ENDS_IN_INTERVAL]);
                                                                    then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (CONV_TAC
                                                                    SYM_CONV)
                                                                    (MATCH_MP_TAC
                                                                    CONVEX_HULL_REDUNDANT_SUBSET))
                                                                    (ASM_SIMP_TAC
                                                                    [COMPACT_PATH_IMAGE;
                                                                    SIMPLE_PATH_IMP_PATH]))
                                                                    (REWRITE_TAC
                                                                    [path_image]))
                                                                    CONJ_TAC)
                                                                    [
                                                                    SET_TAC
                                                                    [];
                                                                    ALL_TAC])
                                                                    (MATCH_MP_TAC
                                                                    (SET_RULE
                                                                    `IMAGE f t SUBSET u
        ==> IMAGE f s DIFF IMAGE f (s DIFF t) SUBSET u`)))
                                                                    (ASM_REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    path_image])];
                                                                    ALL_TAC])
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `g:real^1->real^2`;
                                                                    `a:real^1`;
                                                                    `b:real^1`]
                                                                    EXISTS_DOUBLE_ARC_EXPLICIT)))
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_LT_IMP_LE;
                                                                    LEFT_IMP_EXISTS_THM]))
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    `g0:real^1->real^2`;
                                                                    `g1:real^1->real^2`]))
                                                                    (REPLICATE_TAC
                                                                    6
                                                                    (DISCH_THEN
                                                                    (CONJUNCTS_THEN2
                                                                    ASSUME_TAC
                                                                    MP_TAC))))
                                                                    (DISCH_THEN
                                                                    (CONJUNCTS_THEN2
                                                                    ((o)
                                                                    ASSUME_TAC
                                                                    SYM)
                                                                    MP_TAC)))
                                                                    (DISCH_THEN
                                                                    (CONJUNCTS_THEN2
                                                                    ((o)
                                                                    MP_TAC
                                                                    SYM)
                                                                    STRIP_ASSUME_TAC)))
                                                                    (DISCH_THEN
                                                                    (fun th
                                                                    ->
                                                                    then_
                                                                    (RULE_ASSUM_TAC
                                                                    (REWRITE_RULE
                                                                    [th]))
                                                                    (ASSUME_TAC
                                                                    th))))
                                                                    (MP_TAC
                                                                    (ISPEC
                                                                    `convex hull (path_image g):real^2->bool`
                                                                    RECTIFIABLE_LOOP_RELATIVE_FRONTIER_CONVEX)))
                                                                    (ASM_SIMP_TAC
                                                                    [RELATIVE_FRONTIER_NONEMPTY_INTERIOR]))
                                                                    ANTS_TAC)
                                                                    [
                                                                    then_
                                                                    (ASM_SIMP_TAC
                                                                    [CONVEX_CONVEX_HULL;
                                                                    BOUNDED_CONVEX_HULL;
                                                                    BOUNDED_PATH_IMAGE;
                                                                    SIMPLE_PATH_IMP_PATH])
                                                                    (ASM_MESON_TAC
                                                                    [AFF_DIM_NONEMPTY_INTERIOR;
                                                                    DIMINDEX_2]);
                                                                    DISCH_THEN
                                                                    (X_CHOOSE_THEN
                                                                    `d:real^1->real^2`
                                                                    STRIP_ASSUME_TAC)])
                                                                    (SUBGOAL_THEN
                                                                    `?d0 d1.
      arc d0 /\
      arc d1 /\
      pathstart d0 = g a /\
      pathfinish d0 = g b /\
      pathstart d1 = g b /\
      pathfinish d1 = g a /\
      path_image d0 INTER path_image d1 = {(g:real^1->real^2) a, g b} /\
      path_image d0 UNION path_image d1 = path_image d /\
      inside (path_image d0 UNION path_image g0) INTER
      inside (path_image d1 UNION path_image g0) = {} /\
      inside (path_image d0 UNION path_image g0) UNION
      inside (path_image d1 UNION path_image g0) UNION
      path_image g0 DIFF {g a, g b} =
      interior (convex hull path_image g) /\
      (path_image g1 DIFF {g b, g a}) INTER path_image d0 = {}`
                                                                    STRIP_ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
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
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `d:real^1->real^2`;
                                                                    `(g:real^1->real^2) a`;
                                                                    `(g:real^1->real^2) b`]
                                                                    EXISTS_DOUBLE_ARC))
                                                                    ANTS_TAC)
                                                                    [
                                                                    ASM_MESON_TAC
                                                                    [];
                                                                    ALL_TAC])
                                                                    (REWRITE_TAC
                                                                    [LEFT_IMP_EXISTS_THM]))
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    `d0:real^1->real^2`;
                                                                    `d1:real^1->real^2`]))
                                                                    STRIP_TAC)
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `d0:real^1->real^2`;
                                                                    `reversepath d1:real^1->real^2`;
                                                                    `g0:real^1->real^2`;
                                                                    `(g:real^1->real^2) a`;
                                                                    `(g:real^1->real^2) b`]
                                                                    SPLIT_INSIDE_SIMPLE_CLOSED_CURVE)))
                                                                    (ASM_REWRITE_TAC
                                                                    [PATH_IMAGE_REVERSEPATH;
                                                                    SIMPLE_PATH_REVERSEPATH_EQ;
                                                                    PATHSTART_REVERSEPATH;
                                                                    PATHFINISH_REVERSEPATH]))
                                                                    (ASM
                                                                    ((o)
                                                                    CONV_TAC
                                                                    (GEN_SIMPLIFY_CONV
                                                                    TOP_DEPTH_SQCONV
                                                                    (basic_ss
                                                                    []) 4))
                                                                    [INSIDE_FRONTIER_EQ_INTERIOR;
                                                                    CONVEX_CONVEX_HULL;
                                                                    BOUNDED_CONVEX_HULL;
                                                                    BOUNDED_PATH_IMAGE;
                                                                    SIMPLE_PATH_IMP_PATH]))
                                                                    ANTS_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (ASM_SIMP_TAC
                                                                    [ARC_IMP_SIMPLE_PATH])
                                                                    (SUBST1_TAC
                                                                    (SYM
                                                                    (ASSUME
                                                                    `IMAGE (g:real^1->real^2) (interval[a,b]) = path_image g0`))))
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `a:real^1`;
                                                                    `b:real^1`]
                                                                    CLOSED_OPEN_INTERVAL_1)))
                                                                    ANTS_TAC)
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    DISCH_THEN
                                                                    SUBST1_TAC])
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `IMAGE g i SUBSET n
        ==> g a IN d0 /\ g b IN d0 /\ g a IN d1 /\ g b IN d1 /\
            ~(i = {}) /\ (d0 UNION d1) INTER n = {}
            ==> d0 INTER IMAGE g (i UNION {a,b}) = {g a,g b} /\
                d1 INTER IMAGE g (i UNION {a,b}) = {g a,g b} /\
                ~(IMAGE g (i UNION {a,b}) INTER n = {})`)))))
                                                                    (ASM_REWRITE_TAC
                                                                    [INTERVAL_NE_EMPTY_1]))
                                                                    (REWRITE_TAC
                                                                    [frontier;
                                                                    SET_RULE
                                                                    `(s DIFF t) INTER t = {}`]))
                                                                    (ASM_MESON_TAC
                                                                    [PATHSTART_IN_PATH_IMAGE;
                                                                    PATHFINISH_IN_PATH_IMAGE]);
                                                                    STRIP_TAC])
                                                                    (MP_TAC
                                                                    (ISPEC
                                                                    `g1:real^1->real^2`
                                                                    CONNECTED_SIMPLE_PATH_ENDLESS)))
                                                                    (ASM_SIMP_TAC
                                                                    [ARC_IMP_SIMPLE_PATH]))
                                                                    (REWRITE_TAC
                                                                    [CONNECTED_OPEN_IN;
                                                                    NOT_EXISTS_THM]))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `(path_image(g1:real^1->real^2) DIFF {g(b:real^1),g a}) DIFF
       closure(inside(path_image d1 UNION path_image g0))`;
                                                                    `(path_image(g1:real^1->real^2) DIFF {g(b:real^1),g a}) DIFF
       closure(inside(path_image d0 UNION path_image g0))`]))))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    TAUT
                                                                    `~(p /\ q) <=> p ==> ~q`]))
                                                                    (GEN_REWRITE_TAC
                                                                    LAND_CONV
                                                                    [IMP_IMP]))
                                                                    ANTS_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    CONJ_TAC
                                                                    (MATCH_MP_TAC
                                                                    OPEN_IN_DIFF_CLOSED))
                                                                    (REWRITE_TAC
                                                                    [CLOSED_CLOSURE]);
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `(path_image g1 DIFF {(g:real^1->real^2) b, g a}) DIFF
      closure(inside(path_image d1 UNION path_image g0)) =
      (path_image g1 DIFF {(g:real^1->real^2) b, g a}) INTER
      (path_image d0 UNION inside(path_image d0 UNION path_image g0)) /\
      (path_image g1 DIFF {(g:real^1->real^2) b, g a}) DIFF
      closure(inside(path_image d0 UNION path_image g0)) =
      (path_image g1 DIFF {(g:real^1->real^2) b, g a}) INTER
      (path_image d1 UNION inside(path_image d1 UNION path_image g0))`
                                                                    (CONJUNCTS_THEN
                                                                    SUBST1_TAC)))
                                                                    [
                                                                    then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [CLOSURE_UNION_FRONTIER])
                                                                    CONJ_TAC)
                                                                    [
                                                                    MP_TAC
                                                                    (ISPEC
                                                                    `reversepath d1 ++ reversepath g0:real^1->real^2`
                                                                    JORDAN_INSIDE_OUTSIDE);
                                                                    MP_TAC
                                                                    (ISPEC
                                                                    `d0 ++ reversepath g0:real^1->real^2`
                                                                    JORDAN_INSIDE_OUTSIDE)])
                                                                    (thenl_
                                                                    ANTS_TAC
                                                                    [
                                                                    then_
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
                                                                    (ASM_REWRITE_TAC
                                                                    [PATHFINISH_JOIN;
                                                                    PATHSTART_JOIN;
                                                                    PATHSTART_REVERSEPATH;
                                                                    PATHFINISH_REVERSEPATH])
                                                                    (MATCH_MP_TAC
                                                                    SIMPLE_PATH_JOIN_LOOP))
                                                                    (ASM_REWRITE_TAC
                                                                    [PATHSTART_REVERSEPATH;
                                                                    PATHFINISH_REVERSEPATH]))
                                                                    (ASM_REWRITE_TAC
                                                                    [ARC_REVERSEPATH_EQ;
                                                                    PATH_IMAGE_REVERSEPATH]))
                                                                    (FIRST
                                                                    [
                                                                    FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `e UNION f = d
           ==> d INTER g SUBSET s ==> e INTER g SUBSET s`)));
                                                                    FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `f UNION e = d
           ==> d INTER g SUBSET s ==> e INTER g SUBSET s`)))]))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (SUBST1_TAC
                                                                    (SYM
                                                                    (ASSUME
                                                                    `IMAGE (g:real^1->real^2) (interval [a,b]) = path_image g0`))))
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `a:real^1`;
                                                                    `b:real^1`]
                                                                    CLOSED_OPEN_INTERVAL_1)))
                                                                    ANTS_TAC)
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    DISCH_THEN
                                                                    SUBST1_TAC])
                                                                    (REWRITE_TAC
                                                                    [frontier]))
                                                                    (ASM
                                                                    SET_TAC
                                                                    []);
                                                                    then_
                                                                    (ASM_SIMP_TAC
                                                                    [PATH_IMAGE_JOIN;
                                                                    PATH_IMAGE_REVERSEPATH;
                                                                    PATHSTART_REVERSEPATH;
                                                                    PATHFINISH_REVERSEPATH])
                                                                    (DISCH_THEN
                                                                    (fun th
                                                                    ->
                                                                    REWRITE_TAC
                                                                    [th]))]))
                                                                    (ASM_SIMP_TAC
                                                                    [
                                                                    SET_RULE
                                                                    `g0 INTER g1 = {a,b}
        ==> (g1 DIFF {b,a}) DIFF (i UNION d1 UNION g0) =
            (g1 DIFF {b,a}) DIFF (d1 UNION i)`]))
                                                                    (MATCH_MP_TAC
                                                                    (SET_RULE
                                                                    `(!x. x IN s ==> (~(x IN u) <=> x IN t))
        ==> s DIFF u = s INTER t`)))
                                                                    [
                                                                    ONCE_REWRITE_TAC
                                                                    [
                                                                    TAUT
                                                                    `(~p <=> q) <=> ~q <=> p`];
                                                                    ALL_TAC])
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (X_GEN_TAC
                                                                    `z:real^2`)
                                                                    (REWRITE_TAC
                                                                    [IN_DIFF;
                                                                    IN_INSERT;
                                                                    NOT_IN_EMPTY;
                                                                    DE_MORGAN_THM]))
                                                                    STRIP_TAC)
                                                                    (REWRITE_TAC
                                                                    [
                                                                    TAUT
                                                                    `(~p <=> q) <=> (p \/ q) /\ ~(p /\ q)`]))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (ASM_REWRITE_TAC
                                                                    [
                                                                    SET_RULE
                                                                    `z IN s UNION t \/ z IN u UNION v <=>
          z IN (s UNION u) UNION (t UNION v)`])
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `i UNION j UNION p = k
          ==> ~(z IN p) /\ z IN f UNION k
              ==> z IN f UNION i UNION j`)))))
                                                                    CONJ_TAC)
                                                                    [
                                                                    ASM
                                                                    SET_TAC
                                                                    [];
                                                                    ALL_TAC])
                                                                    (REWRITE_TAC
                                                                    [FRONTIER_UNION_INTERIOR]))
                                                                    (MATCH_MP_TAC
                                                                    CLOSURE_INC))
                                                                    (MATCH_MP_TAC
                                                                    HULL_INC))
                                                                    (ASM
                                                                    SET_TAC
                                                                    []);
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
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
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (FIRST_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `i INTER j = {}
          ==> ~(z IN s INTER t) /\ ~(z IN s INTER j) /\ ~(z IN t INTER i)
              ==> ~(z IN s UNION i /\ z IN t UNION j)`))))
                                                                    (ASM_REWRITE_TAC
                                                                    [IN_INSERT;
                                                                    NOT_IN_EMPTY]))
                                                                    CONJ_TAC)
                                                                    [
                                                                    MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `inside(path_image d1 UNION path_image g0):real^2->bool`;
                                                                    `inside(path_image d0 UNION path_image g0):real^2->bool`]
                                                                    OPEN_INTER_CLOSURE_EQ_EMPTY);
                                                                    MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `inside(path_image d0 UNION path_image g0):real^2->bool`;
                                                                    `inside(path_image d1 UNION path_image g0):real^2->bool`]
                                                                    OPEN_INTER_CLOSURE_EQ_EMPTY)])
                                                                    (ASM
                                                                    ((o)
                                                                    CONV_TAC
                                                                    (GEN_SIMPLIFY_CONV
                                                                    TOP_DEPTH_SQCONV
                                                                    (basic_ss
                                                                    []) 4))
                                                                    [OPEN_INSIDE;
                                                                    CLOSED_UNION;
                                                                    CLOSED_PATH_IMAGE;
                                                                    ARC_IMP_PATH]))
                                                                    (ONCE_REWRITE_TAC
                                                                    [INTER_COMM]))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (MATCH_MP_TAC
                                                                    (SET_RULE
                                                                    `p SUBSET c ==> c INTER i = {} ==> ~(z IN i INTER p)`)))
                                                                    (REWRITE_TAC
                                                                    [CLOSURE_UNION_FRONTIER]))
                                                                    (MATCH_MP_TAC
                                                                    (SET_RULE
                                                                    `s SUBSET f ==> s SUBSET t UNION f`)))
                                                                    [
                                                                    MP_TAC
                                                                    (ISPEC
                                                                    `d0 ++ reversepath g0:real^1->real^2`
                                                                    JORDAN_INSIDE_OUTSIDE);
                                                                    MP_TAC
                                                                    (ISPEC
                                                                    `reversepath d1 ++ reversepath g0:real^1->real^2`
                                                                    JORDAN_INSIDE_OUTSIDE)])
                                                                    (ASM_SIMP_TAC
                                                                    [PATH_IMAGE_JOIN;
                                                                    PATH_IMAGE_REVERSEPATH;
                                                                    PATHSTART_REVERSEPATH;
                                                                    PATHFINISH_REVERSEPATH]))
                                                                    (thenl_
                                                                    ANTS_TAC
                                                                    [ALL_TAC;
                                                                    SET_TAC
                                                                    []]))
                                                                    (ASM_REWRITE_TAC
                                                                    [PATHFINISH_JOIN;
                                                                    PATHSTART_JOIN;
                                                                    PATHSTART_REVERSEPATH;
                                                                    PATHFINISH_REVERSEPATH]))
                                                                    (MATCH_MP_TAC
                                                                    SIMPLE_PATH_JOIN_LOOP))
                                                                    (ASM_REWRITE_TAC
                                                                    [PATHSTART_REVERSEPATH;
                                                                    PATHFINISH_REVERSEPATH]))
                                                                    (ASM_REWRITE_TAC
                                                                    [ARC_REVERSEPATH_EQ;
                                                                    PATH_IMAGE_REVERSEPATH]))
                                                                    (FIRST
                                                                    [
                                                                    FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `e UNION f = d
           ==> d INTER g SUBSET s ==> e INTER g SUBSET s`)));
                                                                    FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `f UNION e = d
           ==> d INTER g SUBSET s ==> e INTER g SUBSET s`)))]))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (SUBST1_TAC
                                                                    (SYM
                                                                    (ASSUME
                                                                    `IMAGE (g:real^1->real^2) (interval [a,b]) = path_image g0`))))
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `a:real^1`;
                                                                    `b:real^1`]
                                                                    CLOSED_OPEN_INTERVAL_1)))
                                                                    (thenl_
                                                                    ANTS_TAC
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    DISCH_THEN
                                                                    SUBST1_TAC]))
                                                                    (REWRITE_TAC
                                                                    [frontier]))
                                                                    (ASM
                                                                    SET_TAC
                                                                    [])]);
                                                                    ALL_TAC])
                                                                    ANTS_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    (SET_RULE
                                                                    `s SUBSET t UNION u
        ==> s SUBSET (s INTER t) UNION (s INTER u)`))
                                                                    (REWRITE_TAC
                                                                    [SUBSET;
                                                                    IN_DIFF;
                                                                    IN_INSERT;
                                                                    NOT_IN_EMPTY;
                                                                    DE_MORGAN_THM]))
                                                                    (X_GEN_TAC
                                                                    `z:real^2`))
                                                                    STRIP_TAC)
                                                                    (ONCE_REWRITE_TAC
                                                                    [
                                                                    SET_RULE
                                                                    `(s UNION t) UNION (u UNION v) = (s UNION u) UNION (t UNION v)`]))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `i UNION j UNION p = k
        ==> ~(z IN p) /\ z IN f UNION k
            ==> z IN f UNION i UNION j`)))))
                                                                    CONJ_TAC)
                                                                    [
                                                                    ASM
                                                                    SET_TAC
                                                                    [];
                                                                    ALL_TAC])
                                                                    (REWRITE_TAC
                                                                    [FRONTIER_UNION_INTERIOR]))
                                                                    (MATCH_MP_TAC
                                                                    CLOSURE_INC))
                                                                    (MATCH_MP_TAC
                                                                    HULL_INC))
                                                                    (ASM
                                                                    SET_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    ANTS_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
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
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [
                                                                    SET_RULE
                                                                    `(s INTER t) INTER (s INTER u) = {} <=>
        !x. x IN s ==> ~(x IN t INTER u)`])
                                                                    (REWRITE_TAC
                                                                    [SUBSET;
                                                                    IN_DIFF;
                                                                    IN_INSERT;
                                                                    NOT_IN_EMPTY;
                                                                    DE_MORGAN_THM]))
                                                                    (X_GEN_TAC
                                                                    `z:real^2`))
                                                                    STRIP_TAC)
                                                                    (REWRITE_TAC
                                                                    [IN_INTER]))
                                                                    (FIRST_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `i INTER j = {}
        ==> ~(z IN s INTER t) /\ ~(z IN s INTER j) /\ ~(z IN t INTER i)
            ==> ~(z IN s UNION i /\ z IN t UNION j)`)))))
                                                                    (ASM_REWRITE_TAC
                                                                    [IN_INSERT;
                                                                    NOT_IN_EMPTY]))
                                                                    CONJ_TAC)
                                                                    [
                                                                    MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `inside(path_image d1 UNION path_image g0):real^2->bool`;
                                                                    `inside(path_image d0 UNION path_image g0):real^2->bool`]
                                                                    OPEN_INTER_CLOSURE_EQ_EMPTY);
                                                                    MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `inside(path_image d0 UNION path_image g0):real^2->bool`;
                                                                    `inside(path_image d1 UNION path_image g0):real^2->bool`]
                                                                    OPEN_INTER_CLOSURE_EQ_EMPTY)])
                                                                    (ASM
                                                                    ((o)
                                                                    CONV_TAC
                                                                    (GEN_SIMPLIFY_CONV
                                                                    TOP_DEPTH_SQCONV
                                                                    (basic_ss
                                                                    []) 4))
                                                                    [OPEN_INSIDE;
                                                                    CLOSED_UNION;
                                                                    CLOSED_PATH_IMAGE;
                                                                    ARC_IMP_PATH]))
                                                                    (ONCE_REWRITE_TAC
                                                                    [INTER_COMM]))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (MATCH_MP_TAC
                                                                    (SET_RULE
                                                                    `p SUBSET c ==> c INTER i = {} ==> ~(z IN i INTER p)`)))
                                                                    (REWRITE_TAC
                                                                    [CLOSURE_UNION_FRONTIER]))
                                                                    (MATCH_MP_TAC
                                                                    (SET_RULE
                                                                    `s SUBSET f ==> s SUBSET t UNION f`)))
                                                                    [
                                                                    MP_TAC
                                                                    (ISPEC
                                                                    `d0 ++ reversepath g0:real^1->real^2`
                                                                    JORDAN_INSIDE_OUTSIDE);
                                                                    MP_TAC
                                                                    (ISPEC
                                                                    `reversepath d1 ++ reversepath g0:real^1->real^2`
                                                                    JORDAN_INSIDE_OUTSIDE)])
                                                                    (ASM_SIMP_TAC
                                                                    [PATH_IMAGE_JOIN;
                                                                    PATH_IMAGE_REVERSEPATH;
                                                                    PATHSTART_REVERSEPATH;
                                                                    PATHFINISH_REVERSEPATH]))
                                                                    (thenl_
                                                                    ANTS_TAC
                                                                    [ALL_TAC;
                                                                    SET_TAC
                                                                    []]))
                                                                    (ASM_REWRITE_TAC
                                                                    [PATHFINISH_JOIN;
                                                                    PATHSTART_JOIN;
                                                                    PATHSTART_REVERSEPATH;
                                                                    PATHFINISH_REVERSEPATH]))
                                                                    (MATCH_MP_TAC
                                                                    SIMPLE_PATH_JOIN_LOOP))
                                                                    (ASM_REWRITE_TAC
                                                                    [PATHSTART_REVERSEPATH;
                                                                    PATHFINISH_REVERSEPATH]))
                                                                    (ASM_REWRITE_TAC
                                                                    [ARC_REVERSEPATH_EQ;
                                                                    PATH_IMAGE_REVERSEPATH]))
                                                                    (FIRST
                                                                    [
                                                                    FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `e UNION f = d ==> d INTER g SUBSET s ==> e INTER g SUBSET s`)));
                                                                    FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `f UNION e = d ==> d INTER g SUBSET s ==> e INTER g SUBSET s`)))]))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (SUBST1_TAC
                                                                    (SYM
                                                                    (ASSUME
                                                                    `IMAGE (g:real^1->real^2) (interval [a,b]) = path_image g0`))))
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `a:real^1`;
                                                                    `b:real^1`]
                                                                    CLOSED_OPEN_INTERVAL_1)))
                                                                    (thenl_
                                                                    ANTS_TAC
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    DISCH_THEN
                                                                    SUBST1_TAC]))
                                                                    (REWRITE_TAC
                                                                    [frontier]))
                                                                    (ASM
                                                                    SET_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `(~(s INTER (t UNION u) = {}) ==> s INTER (v UNION w) = {})
      ==> s INTER t = {} \/ s INTER v = {}`)))))
                                                                    (DISCH_THEN
                                                                    DISJ_CASES_TAC))
                                                                    [
                                                                    MAP_EVERY
                                                                    EXISTS_TAC
                                                                    [
                                                                    `d0:real^1->real^2`;
                                                                    `d1:real^1->real^2`];
                                                                    MAP_EVERY
                                                                    EXISTS_TAC
                                                                    [
                                                                    `reversepath d1:real^1->real^2`;
                                                                    `reversepath d0:real^1->real^2`]])
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (ASM_REWRITE_TAC
                                                                    [ARC_REVERSEPATH_EQ;
                                                                    PATHSTART_REVERSEPATH;
                                                                    PATHFINISH_REVERSEPATH;
                                                                    PATH_IMAGE_REVERSEPATH]))
                                                                    (ASM
                                                                    SET_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `convex hull (path_image d1):real^2->bool = convex hull (path_image g)`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    thenl_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    SUBSET_ANTISYM_EQ])
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    HULL_MINIMAL)
                                                                    (REWRITE_TAC
                                                                    [CONVEX_CONVEX_HULL]))
                                                                    (UNDISCH_TAC
                                                                    `path_image d:real^2->bool = frontier (convex hull path_image g)`))
                                                                    (ASM
                                                                    ((o)
                                                                    CONV_TAC
                                                                    (GEN_SIMPLIFY_CONV
                                                                    TOP_DEPTH_SQCONV
                                                                    (basic_ss
                                                                    []) 5))
                                                                    [frontier;
                                                                    CLOSURE_CLOSED;
                                                                    COMPACT_IMP_CLOSED;
                                                                    COMPACT_PATH_IMAGE;
                                                                    COMPACT_CONVEX_HULL;
                                                                    SIMPLE_PATH_IMP_PATH]))
                                                                    (ASM
                                                                    SET_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    (TRANS_TAC
                                                                    SUBSET_TRANS
                                                                    `convex hull ((path_image g0 UNION path_image g1) INTER
                   (path_image d0 UNION path_image d1)):real^2->bool`))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (ASM_REWRITE_TAC
                                                                    [])
                                                                    (MATCH_MP_TAC
                                                                    (SET_RULE
                                                                    `s = t ==> s SUBSET t`)))
                                                                    (MATCH_MP_TAC
                                                                    CONVEX_HULL_REDUNDANT_SUBSET))
                                                                    (ASM_SIMP_TAC
                                                                    [COMPACT_PATH_IMAGE;
                                                                    SIMPLE_PATH_IMP_PATH;
                                                                    INTER_SUBSET]))
                                                                    (REWRITE_TAC
                                                                    [frontier]))
                                                                    (MATCH_MP_TAC
                                                                    (SET_RULE
                                                                    `s SUBSET c ==> s DIFF (s INTER (c DIFF i)) SUBSET i`)))
                                                                    (MESON_TAC
                                                                    [SUBSET_TRANS;
                                                                    CLOSURE_SUBSET;
                                                                    HULL_SUBSET]);
                                                                    thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    HULL_MONO)
                                                                    (MATCH_MP_TAC
                                                                    (SET_RULE
                                                                    `s INTER t SUBSET u ==> s INTER (t UNION u) SUBSET u`)))
                                                                    (TRANS_TAC
                                                                    SUBSET_TRANS
                                                                    `{(g:real^1->real^2) a,g b}`))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    (SET_RULE
                                                                    `s INTER t SUBSET a /\ s INTER u SUBSET a
          ==> (u UNION t) INTER s SUBSET a`))
                                                                    CONJ_TAC)
                                                                    [
                                                                    ASM
                                                                    SET_TAC
                                                                    [];
                                                                    ALL_TAC])
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `d UNION d' = g ==> g INTER s SUBSET a ==> d INTER s SUBSET a`)))))
                                                                    (SUBST1_TAC
                                                                    (SYM
                                                                    (ASSUME
                                                                    `IMAGE (g:real^1->real^2) (interval [a,b]) = path_image g0`))))
                                                                    (RULE_ASSUM_TAC
                                                                    (REWRITE_RULE
                                                                    [OPEN_CLOSED_INTERVAL_1])))
                                                                    (ASM
                                                                    SET_TAC
                                                                    []);
                                                                    then_
                                                                    (REWRITE_TAC
                                                                    [INSERT_SUBSET;
                                                                    EMPTY_SUBSET])
                                                                    (ASM_MESON_TAC
                                                                    [ARC_IMP_PATH;
                                                                    PATHSTART_IN_PATH_IMAGE;
                                                                    PATHFINISH_IN_PATH_IMAGE])]];
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `segment[(g:real^1->real^2) a,g b] SUBSET
    frontier(convex hull (path_image g))`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    thenl_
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
                                                                    (thenl_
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
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [SUBSET;
                                                                    frontier;
                                                                    IN_DIFF])
                                                                    (REWRITE_TAC
                                                                    [
                                                                    SET_RULE
                                                                    `(!x. x IN s ==> x IN t /\ ~P x) <=>
      s SUBSET t /\ (!x. x IN s ==> ~P x)`]))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (RULE_ASSUM_TAC
                                                                    (REWRITE_RULE
                                                                    [frontier;
                                                                    IN_DIFF]))
                                                                    (ASM_SIMP_TAC
                                                                    [CONVEX_CONTAINS_SEGMENT_IMP;
                                                                    CONVEX_CLOSURE;
                                                                    CONVEX_CONVEX_HULL]);
                                                                    ALL_TAC])
                                                                    (ASM_SIMP_TAC
                                                                    [SEGMENT_CLOSED_OPEN;
                                                                    IN_UNION;
                                                                    IN_INSERT;
                                                                    NOT_IN_EMPTY]))
                                                                    (X_GEN_TAC
                                                                    `z:real^2`))
                                                                    (DISCH_THEN
                                                                    DISJ_CASES_TAC))
                                                                    [DISCH_TAC;
                                                                    then_
                                                                    (RULE_ASSUM_TAC
                                                                    (REWRITE_RULE
                                                                    [frontier;
                                                                    IN_DIFF]))
                                                                    (ASM
                                                                    SET_TAC
                                                                    [])])
                                                                    (ABBREV_TAC
                                                                    `ga = (g:real^1->real^2) a`))
                                                                    (ABBREV_TAC
                                                                    `gb = (g:real^1->real^2) b`))
                                                                    (REPEAT
                                                                    (POP_ASSUM
                                                                    MP_TAC)))
                                                                    (GEOM_ORIGIN_TAC
                                                                    `ga:real^2`))
                                                                    (GEOM_BASIS_MULTIPLE_TAC
                                                                    1
                                                                    `gb:real^2`))
                                                                    (REPEAT
                                                                    STRIP_TAC))
                                                                    (SUBGOAL_THEN
                                                                    `(g:real^1->real^2) a $2 = &0 /\
      (g:real^1->real^2) b $2 = &0`
                                                                    STRIP_ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (ASM_REWRITE_TAC
                                                                    [VEC_COMPONENT;
                                                                    VECTOR_MUL_COMPONENT])
                                                                    (SIMP_TAC
                                                                    [BASIS_COMPONENT;
                                                                    DIMINDEX_2;
                                                                    ARITH;
                                                                    REAL_MUL_RZERO]);
                                                                    then_
                                                                    (UNDISCH_THEN
                                                                    `(g:real^1->real^2) a = vec 0`
                                                                    ((o)
                                                                    SUBST_ALL_TAC
                                                                    SYM))
                                                                    (UNDISCH_THEN
                                                                    `(g:real^1->real^2) b = gb % basis 1`
                                                                    ((o)
                                                                    SUBST_ALL_TAC
                                                                    SYM))])
                                                                    (REWRITE_TAC
                                                                    [SUBSET;
                                                                    frontier;
                                                                    IN_DIFF]))
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `(g:real^1->real^2) a`;
                                                                    `(g:real^1->real^2) b`;
                                                                    `z:real^2`]
                                                                    SEGMENT_HORIZONTAL)))
                                                                    (ASM_REWRITE_TAC
                                                                    [SEGMENT_CLOSED_OPEN;
                                                                    IN_UNION]))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    ASSUME_TAC
                                                                    CONJUNCT1)))
                                                                    (SUBGOAL_THEN
                                                                    `~(path_image d1 SUBSET {x:real^2 | &0 <= x$2}) /\
      ~(path_image d1 SUBSET {x:real^2 | x$2 <= &0})`
                                                                    STRIP_ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    CONJ_TAC
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `convex:(real^2->bool)->bool`))
                                                                    (MATCH_MP
                                                                    HULL_MONO))))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (SIMP_TAC
                                                                    [HULL_P;
                                                                    CONVEX_HALFSPACE_COMPONENT_LE;
                                                                    REWRITE_RULE
                                                                    [real_ge]
                                                                    CONVEX_HALFSPACE_COMPONENT_GE]))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (MATCH_MP
                                                                    SUBSET_INTERIOR))))
                                                                    (REWRITE_TAC
                                                                    [INTERIOR_HALFSPACE_COMPONENT_LE;
                                                                    REWRITE_RULE
                                                                    [real_ge]
                                                                    INTERIOR_HALFSPACE_COMPONENT_GE]))
                                                                    (REWRITE_TAC
                                                                    [real_gt;
                                                                    REAL_LT_LE]))
                                                                    (ASM
                                                                    SET_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    (MP_TAC
                                                                    (ISPEC
                                                                    `d1:real^1->real^2`
                                                                    CONNECTED_SIMPLE_PATH_ENDLESS)))
                                                                    (ASM_SIMP_TAC
                                                                    [ARC_IMP_SIMPLE_PATH;
                                                                    connected]))
                                                                    (MAP_EVERY
                                                                    EXISTS_TAC
                                                                    [
                                                                    `{x:real^2 | &0 < x$2}`;
                                                                    `{x:real^2 | x$2 < &0}`]))
                                                                    (REWRITE_TAC
                                                                    [OPEN_HALFSPACE_COMPONENT_LT;
                                                                    REWRITE_RULE
                                                                    [real_gt]
                                                                    OPEN_HALFSPACE_COMPONENT_GT]))
                                                                    CONJ_TAC)
                                                                    [
                                                                    thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [SUBSET;
                                                                    IN_DIFF;
                                                                    IN_DIFF;
                                                                    IN_INSERT;
                                                                    NOT_IN_EMPTY])
                                                                    (X_GEN_TAC
                                                                    `w:real^2`))
                                                                    (REWRITE_TAC
                                                                    [DE_MORGAN_THM]))
                                                                    STRIP_TAC)
                                                                    (REWRITE_TAC
                                                                    [IN_ELIM_THM;
                                                                    IN_UNION]))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    REAL_ARITH
                                                                    `&0 < x \/ x < &0 <=> ~(x = &0)`]))
                                                                    DISCH_TAC)
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `convex hull (path_image g):real^2->bool`;
                                                                    `(g:real^1->real^2) a`;
                                                                    `(g:real^1->real^2) b`;
                                                                    `w:real^2`]
                                                                    SEGMENT_SUBSET_RELATIVE_FRONTIER_CONVEX_GEN)))
                                                                    (ASM_REWRITE_TAC
                                                                    [NOT_IMP;
                                                                    CONVEX_CONVEX_HULL]))
                                                                    (REPEAT
                                                                    CONJ_TAC))
                                                                    [
                                                                    then_
                                                                    (ASM_REWRITE_TAC
                                                                    [COLLINEAR_3_2D])
                                                                    REAL_ARITH_TAC;
                                                                    then_
                                                                    (ASM_SIMP_TAC
                                                                    [RELATIVE_FRONTIER_NONEMPTY_INTERIOR])
                                                                    (ASM
                                                                    SET_TAC
                                                                    []);
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (ASM_SIMP_TAC
                                                                    [RELATIVE_FRONTIER_NONEMPTY_INTERIOR])
                                                                    (REWRITE_TAC
                                                                    [frontier]))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `z IN i ==> z IN c ==> ~(c SUBSET a DIFF i)`)))))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `z IN s ==> s SUBSET t ==> z IN t`)))))
                                                                    (REWRITE_TAC
                                                                    [open_segment]))
                                                                    (MATCH_MP_TAC
                                                                    (SET_RULE
                                                                    `s SUBSET t ==> s DIFF f SUBSET t`)))
                                                                    (REWRITE_TAC
                                                                    [SEGMENT_CONVEX_HULL]))
                                                                    (MATCH_MP_TAC
                                                                    HULL_MONO))
                                                                    (SET_TAC
                                                                    [])];
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    CONJ_TAC
                                                                    [
                                                                    then_
                                                                    (REWRITE_TAC
                                                                    [EXTENSION;
                                                                    IN_INTER;
                                                                    IN_ELIM_THM;
                                                                    NOT_IN_EMPTY])
                                                                    REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    CONJ_TAC)
                                                                    [
                                                                    UNDISCH_TAC
                                                                    `~(path_image d1 SUBSET {x:real^2 | x$2 <= &0})`;
                                                                    UNDISCH_TAC
                                                                    `~(path_image d1 SUBSET {x:real^2 | &0 <= x$2})`])
                                                                    (MATCH_MP_TAC
                                                                    (SET_RULE
                                                                    `s INTER h' = {} /\ h UNION h' = UNIV ==> ~(d SUBSET h)
          ==> ~(h' INTER (d DIFF s) = {})`)))
                                                                    (REWRITE_TAC
                                                                    [EXTENSION;
                                                                    IN_UNIV;
                                                                    NOT_IN_EMPTY;
                                                                    IN_ELIM_THM;
                                                                    IN_INTER;
                                                                    IN_INSERT;
                                                                    IN_UNION]))
                                                                    (thenl_
                                                                    CONJ_TAC
                                                                    [
                                                                    ASM_MESON_TAC
                                                                    [REAL_LT_REFL];
                                                                    REAL_ARITH_TAC])];
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `path_image d0 SUBSET segment[(g:real^1->real^2) a,g b] \/
    path_image(reversepath d1) SUBSET segment[(g:real^1->real^2) a,g b]`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    CONNECTED_SUBSET_ARC_PAIR)
                                                                    (ASM_SIMP_TAC
                                                                    [ARC_REVERSEPATH_EQ;
                                                                    PATHSTART_REVERSEPATH;
                                                                    PATHFINISH_REVERSEPATH;
                                                                    PATH_IMAGE_REVERSEPATH]))
                                                                    (REWRITE_TAC
                                                                    [ENDS_IN_SEGMENT;
                                                                    CONNECTED_SEGMENT]);
                                                                    REWRITE_TAC
                                                                    [PATH_IMAGE_REVERSEPATH]])
                                                                    STRIP_TAC)
                                                                    [ALL_TAC;
                                                                    thenl_
                                                                    (SUBGOAL_THEN
                                                                    `interior(convex hull (path_image d1)) SUBSET
      interior(convex hull (segment[(g:real^1->real^2) a,g b]))`
                                                                    MP_TAC)
                                                                    [
                                                                    ASM_SIMP_TAC
                                                                    [SUBSET_INTERIOR;
                                                                    HULL_MONO];
                                                                    then_
                                                                    (then_
                                                                    (ASM_SIMP_TAC
                                                                    [HULL_P;
                                                                    CONVEX_SEGMENT;
                                                                    INTERIOR_SEGMENT])
                                                                    (REWRITE_TAC
                                                                    [DIMINDEX_2;
                                                                    LE_REFL]))
                                                                    (ASM
                                                                    SET_TAC
                                                                    [])]])
                                                                    (SUBGOAL_THEN
                                                                    `path_image d0 = segment[(g:real^1->real^2) a,g b]`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    CONNECTED_SUBSET_SEGMENT)
                                                                    (ASM_SIMP_TAC
                                                                    [CONNECTED_PATH_IMAGE;
                                                                    ARC_IMP_PATH]))
                                                                    (ASM_MESON_TAC
                                                                    [PATHSTART_IN_PATH_IMAGE;
                                                                    PATHFINISH_IN_PATH_IMAGE;
                                                                    ARC_IMP_PATH]);
                                                                    ALL_TAC])
                                                                    (ABBREV_TAC
                                                                    `h = \t. if t IN interval(a,b)
            then g(a) + (drop t - drop a) / (drop b - drop a) % (g b - g a)
            else (g:real^1->real^2) t`))
                                                                    (EXISTS_TAC
                                                                    `h:real^1->real^2`))
                                                                    (SUBGOAL_THEN
                                                                    `pathstart h:real^2 = pathstart g /\ pathfinish h = pathfinish g`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (EXPAND_TAC
                                                                    "h")
                                                                    (REWRITE_TAC
                                                                    [pathstart;
                                                                    pathfinish]))
                                                                    CONJ_TAC)
                                                                    COND_CASES_TAC)
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (RULE_ASSUM_TAC
                                                                    (REWRITE_RULE
                                                                    [IN_INTERVAL_1;
                                                                    DROP_VEC])))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    then_
                                                                    (then_
                                                                    (ASM_REWRITE_TAC
                                                                    [])
                                                                    STRIP_TAC)
                                                                    (ASM_REWRITE_TAC
                                                                    [])])
                                                                    (SUBGOAL_THEN
                                                                    `IMAGE h (interval(a,b)) = segment((g:real^1->real^2) a,g b)`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (ASM_SIMP_TAC
                                                                    [SEGMENT_IMAGE_INTERVAL])
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `(\x. if x IN s then f x else g x) = h
      ==> IMAGE f s = t
          ==> IMAGE h s = t`)))))
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `a:real^1`;
                                                                    `b:real^1`]
                                                                    (CONJUNCT2
                                                                    SEGMENT_IMAGE_INTERVAL))))
                                                                    (ASM_SIMP_TAC
                                                                    [
                                                                    GSYM
                                                                    DROP_EQ;
                                                                    REAL_LT_IMP_LE;
                                                                    REAL_LT_IMP_NE;
                                                                    SEGMENT_1]))
                                                                    (DISCH_THEN
                                                                    SUBST1_TAC))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    IMAGE_o;
                                                                    o_DEF]))
                                                                    (MATCH_MP_TAC
                                                                    (SET_RULE
                                                                    `(!x. f x = g x) ==> IMAGE f s = IMAGE g s`)))
                                                                    (X_GEN_TAC
                                                                    `t:real^1`))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    VECTOR_ARITH
                                                                    `(&1 - a) % x + a % y:real^N = x + a % (y - x)`]))
                                                                    AP_TERM_TAC)
                                                                    (REWRITE_TAC
                                                                    [VECTOR_MUL_ASSOC]))
                                                                    AP_THM_TAC)
                                                                    AP_TERM_TAC)
                                                                    (REWRITE_TAC
                                                                    [DROP_ADD;
                                                                    DROP_SUB;
                                                                    DROP_CMUL]))
                                                                    (UNDISCH_TAC
                                                                    `drop a < drop b`))
                                                                    (CONV_TAC
                                                                    REAL_FIELD);
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `(h:real^1->real^2) a = g a /\ h b = g b`
                                                                    STRIP_ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (EXPAND_TAC
                                                                    "h")
                                                                    (REWRITE_TAC
                                                                    [ENDS_IN_INTERVAL]);
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `IMAGE h (interval[a,b]) = segment[(g:real^1->real^2) a,g b]`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (ASM_SIMP_TAC
                                                                    [CLOSED_OPEN_INTERVAL_1;
                                                                    REAL_LT_IMP_LE])
                                                                    (REWRITE_TAC
                                                                    [SEGMENT_CLOSED_OPEN]))
                                                                    (ASM
                                                                    SET_TAC
                                                                    []);
                                                                    ASM_REWRITE_TAC
                                                                    []])
                                                                 (REWRITE_TAC
                                                                    [CONJ_ASSOC]))
                                                              (ONCE_REWRITE_TAC
                                                                 [CONJ_SYM]))
                                                           (REWRITE_TAC
                                                              [GSYM
                                                                 CONJ_ASSOC]))
                                                        CONJ_TAC)
                                                     [then_ (EXPAND_TAC "h")
                                                        (SIMP_TAC []);
                                                     ALL_TAC])
                                                  (REWRITE_TAC
                                                     [simple_path;
                                                     GSYM CONJ_ASSOC]))
                                               (MATCH_MP_TAC
                                                  (TAUT
                                                     `(r ==> p) /\ q /\ r /\ s ==> p /\ q /\ r /\ s`)))
                                            (REWRITE_TAC [GSYM CONJ_ASSOC]))
                                         CONJ_TAC)
                                      [then_ (REWRITE_TAC [dist; path])
                                         (MESON_TAC
                                            [LIPSCHITZ_IMP_CONTINUOUS_ON]);
                                      ALL_TAC]) CONJ_TAC)
                                [thenl_
                                   (then_
                                      (thenl_
                                         (then_
                                            (then_
                                               (MATCH_MP_TAC
                                                  (MESON []
                                                     `!Q. (!x y. P x y <=> P y x) /\
          (!x y. ~Q x /\ ~Q y ==> P x y) /\
          (!x y. Q x /\ Q y ==> P x y) /\
          (!x y. ~Q x /\ Q y ==> P x y)
      ==> !x y. P x y`))
                                               (EXISTS_TAC
                                                  `\x:real^1. x IN interval(a,b)`))
                                            CONJ_TAC)
                                         [MESON_TAC []; REWRITE_TAC []])
                                      (REPEAT CONJ_TAC))
                                   [then_
                                      (then_
                                         (then_
                                            (then_ (EXPAND_TAC "h")
                                               (SIMP_TAC []))
                                            (UNDISCH_TAC
                                               `simple_path(g:real^1->real^2)`))
                                         (REWRITE_TAC [simple_path]))
                                      (MESON_TAC []);
                                   then_
                                     (then_
                                        (then_
                                           (then_
                                              (then_ (EXPAND_TAC "h")
                                                 (SIMP_TAC []))
                                              (REWRITE_TAC
                                                 [VECTOR_ARITH
                                                    `a + x:real^N = a + y <=> x = y`]))
                                           (ASM_REWRITE_TAC
                                              [VECTOR_MUL_RCANCEL;
                                              VECTOR_SUB_EQ]))
                                        (ASM_SIMP_TAC
                                           [REAL_FIELD
                                              `a < b ==> ((x - a) / (b - a) = (y - a) / (b - a) <=> x = y)`]))
                                     (ASM_SIMP_TAC [DROP_EQ; VECTOR_SUB_EQ]);
                                   then_
                                     (then_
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
                                                                    (then_
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    `x:real^1`;
                                                                    `y:real^1`])
                                                                    (REPEAT
                                                                    STRIP_TAC))
                                                                    (UNDISCH_TAC
                                                                    `IMAGE (g:real^1->real^2) (interval [vec 0,vec 1] DIFF interval (a,b)) =
        path_image g1`))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `x:real^1`))
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `IMAGE f s = t ==> !x. x IN s ==> f x IN t`)))))
                                                                   (ASM_REWRITE_TAC
                                                                    [IN_DIFF]))
                                                                DISCH_TAC)
                                                             (UNDISCH_TAC
                                                                `(path_image g1 DIFF {(g:real^1->real^2) b, g a}) INTER path_image d0 =
         {}`))
                                                          (ASM_REWRITE_TAC
                                                             [EXTENSION;
                                                             NOT_IN_EMPTY;
                                                             NOT_EXISTS_THM]))
                                                       (DISCH_THEN
                                                          ((o) MP_TAC
                                                             (SPEC
                                                                `(g:real^1->real^2) x`))))
                                                    (ASM_REWRITE_TAC
                                                       [SEGMENT_CLOSED_OPEN;
                                                       IN_DIFF;
                                                       IN_INTER]))
                                                 (SUBGOAL_THEN
                                                    `(g:real^1->real^2) x = h x`
                                                    SUBST1_TAC))
                                              [then_
                                                 (then_ (EXPAND_TAC "h")
                                                    (REWRITE_TAC []))
                                                 (ASM_REWRITE_TAC []);
                                              ALL_TAC])
                                           (DISCH_THEN
                                              ((o) MP_TAC
                                                 (MATCH_MP
                                                    (SET_RULE
                                                       `~(~(x IN {b,a}) /\ x IN t UNION {a,b})
        ==> ~(a IN t) /\ ~(b IN t) ==> ~(x IN t)`)))))
                                        (REWRITE_TAC [ENDS_NOT_IN_SEGMENT]))
                                     (ASM SET_TAC [])];
                                ALL_TAC])
                             (SUBGOAL_THEN `~(a:real^1 = b)`
                                ASSUME_TAC)) [ASM_MESON_TAC []; ALL_TAC])
                       (MATCH_MP_TAC
                          (TAUT `p /\ (p ==> q) ==> p /\ q`)))
                    CONJ_TAC)
                 [then_
                    (then_
                       (then_
                          (then_
                             (then_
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
                                                                 (thenl_
                                                                    (
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [dist])
                                                                    (MATCH_MP_TAC
                                                                    LIPSCHITZ_ON_COMBINE))
                                                                    (EXISTS_TAC
                                                                    `a:real^1`))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (EXPAND_TAC
                                                                    "h")
                                                                    (SIMP_TAC
                                                                    [IN_INTERVAL_1;
                                                                    GSYM
                                                                    REAL_NOT_LE;
                                                                    DROP_VEC]))
                                                                    (REPEAT
                                                                    STRIP_TAC))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM dist]))
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC))
                                                                    (REWRITE_TAC
                                                                    [IN_INTERVAL_1;
                                                                    DROP_VEC]))
                                                                    (RULE_ASSUM_TAC
                                                                    (REWRITE_RULE
                                                                    [IN_INTERVAL_1;
                                                                    DROP_VEC])))
                                                                    ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (MATCH_MP_TAC
                                                                    LIPSCHITZ_ON_COMBINE))
                                                                    (EXISTS_TAC
                                                                    `b:real^1`))
                                                                    CONJ_TAC)
                                                                    [ALL_TAC;
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (EXPAND_TAC
                                                                    "h")
                                                                    (SIMP_TAC
                                                                    [IN_INTERVAL_1;
                                                                    GSYM
                                                                    REAL_NOT_LE;
                                                                    DROP_VEC]))
                                                                    (REPEAT
                                                                    STRIP_TAC))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM dist]))
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC))
                                                                    (REWRITE_TAC
                                                                    [IN_INTERVAL_1;
                                                                    DROP_VEC]))
                                                                    (RULE_ASSUM_TAC
                                                                    (REWRITE_RULE
                                                                    [IN_INTERVAL_1;
                                                                    DROP_VEC])))
                                                                    ASM_REAL_ARITH_TAC])
                                                                 (SUBGOAL_THEN
                                                                    `!t. t IN interval[a,b]
          ==> (h:real^1->real^2) t =
              g a + (drop t - drop a) / (drop b - drop a) % (g b - g a)`
                                                                    (
                                                                    fun th ->
                                                                    SIMP_TAC
                                                                    [th])))
                                                              [then_
                                                                 (then_
                                                                    (
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (ASM_SIMP_TAC
                                                                    [CLOSED_OPEN_INTERVAL_1;
                                                                    REAL_LT_IMP_LE])
                                                                    (REWRITE_TAC
                                                                    [IN_UNION;
                                                                    IN_INSERT;
                                                                    NOT_IN_EMPTY]))
                                                                    (REPEAT
                                                                    STRIP_TAC))
                                                                    (EXPAND_TAC
                                                                    "h"))
                                                                    (REWRITE_TAC
                                                                    []))
                                                                    (ASM_REWRITE_TAC
                                                                    [ENDS_IN_INTERVAL]))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    REAL_ARITH
                                                                    `(a - a) / b = &0`;
                                                                    VECTOR_MUL_LZERO]))
                                                                    (REWRITE_TAC
                                                                    [VECTOR_ADD_RID]))
                                                                    (
                                                                    ASM_SIMP_TAC
                                                                    [
                                                                    REAL_FIELD
                                                                    `a < b ==> (b - a) / (b - a) = &1`]))
                                                                 (CONV_TAC
                                                                    VECTOR_ARITH);
                                                              ALL_TAC])
                                                           (REWRITE_TAC
                                                              [VECTOR_ARITH
                                                                 `(a + x % c) - (a + y % c):real^N = (x - y) % c`]))
                                                        (ASM_SIMP_TAC
                                                           [NORM_MUL;
                                                           REAL_ABS_DIV;
                                                           REAL_FIELD
                                                             `a < b
      ==> (x - a) / (b - a) - (y - a) / (b - a) = (x - y) / (b - a)`]))
                                                     (REWRITE_TAC
                                                        [GSYM DROP_SUB;
                                                        ABS_DROP;
                                                        REAL_ARITH
                                                          `a / b * c:real = (a * c) / b`]))
                                                  (ASM_SIMP_TAC
                                                     [REAL_LE_LDIV_EQ;
                                                     NORM_POS_LT;
                                                     VECTOR_SUB_EQ]))
                                               (ONCE_REWRITE_TAC
                                                  [REAL_ARITH
                                                     `(a * b) * c:real = b * a * c`]))
                                            (REWRITE_TAC [IN_INTERVAL_1]))
                                         (REPEAT STRIP_TAC))
                                      (MATCH_MP_TAC REAL_LE_LMUL))
                                   (REWRITE_TAC [NORM_POS_LE]))
                                (REWRITE_TAC [GSYM dist]))
                             (FIRST_X_ASSUM MATCH_MP_TAC))
                          (REWRITE_TAC [IN_INTERVAL_1; DROP_VEC]))
                       (RULE_ASSUM_TAC
                          (REWRITE_RULE [IN_INTERVAL_1; DROP_VEC])))
                    ASM_REAL_ARITH_TAC;
                 DISCH_TAC]) CONJ_TAC)
           [then_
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
                                                     (thenl_
                                                        (then_
                                                           (thenl_
                                                              (then_
                                                                 (then_
                                                                    (
                                                                    then_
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
                                                                    (thenl_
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
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [path_length])
                                                                    (MP_TAC
                                                                    (GEN
                                                                    `f:real^1->real^2`
                                                                    (ISPECL
                                                                    [
                                                                    `f:real^1->real^2`;
                                                                    `vec 0:real^1`;
                                                                    `vec 1:real^1`;
                                                                    `a:real^1`]
                                                                    VECTOR_VARIATION_COMBINE))))
                                                                    (ASM_REWRITE_TAC
                                                                    [CONJ_ASSOC;
                                                                    GSYM
                                                                    IN_INTERVAL_1]))
                                                                    (DISCH_THEN
                                                                    (fun th
                                                                    ->
                                                                    then_
                                                                    (MP_TAC
                                                                    (SPEC
                                                                    `h:real^1->real^2`
                                                                    th))
                                                                    (MP_TAC
                                                                    (SPEC
                                                                    `g:real^1->real^2`
                                                                    th)))))
                                                                    (REPEAT
                                                                    (thenl_
                                                                    ANTS_TAC
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    LIPSCHITZ_IMP_HAS_BOUNDED_VARIATION)
                                                                    (REWRITE_TAC
                                                                    [BOUNDED_INTERVAL;
                                                                    GSYM dist]))
                                                                    (ASM_MESON_TAC
                                                                    []);
                                                                    DISCH_THEN
                                                                    ((o)
                                                                    SUBST1_TAC
                                                                    SYM)])))
                                                                    (MATCH_MP_TAC
                                                                    (REAL_ARITH
                                                                    `a:real = b /\ c < d ==> a + c < b + d`)))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    VECTOR_VARIATION_EQ)
                                                                    (EXPAND_TAC
                                                                    "h"))
                                                                    (SIMP_TAC
                                                                    [IN_INTERVAL_1;
                                                                    GSYM
                                                                    REAL_NOT_LE]);
                                                                    ALL_TAC])
                                                                    (MP_TAC
                                                                    (GEN
                                                                    `f:real^1->real^2`
                                                                    (ISPECL
                                                                    [
                                                                    `f:real^1->real^2`;
                                                                    `a:real^1`;
                                                                    `vec 1:real^1`;
                                                                    `b:real^1`]
                                                                    VECTOR_VARIATION_COMBINE))))
                                                                    (ASM_SIMP_TAC
                                                                    [IMP_CONJ;
                                                                    RIGHT_FORALL_IMP_THM;
                                                                    REAL_LT_IMP_LE]))
                                                                    ANTS_TAC)
                                                                    [
                                                                    ASM_MESON_TAC
                                                                    [IN_INTERVAL_1];
                                                                    ALL_TAC])
                                                                    (DISCH_THEN
                                                                    (fun th
                                                                    ->
                                                                    then_
                                                                    (MP_TAC
                                                                    (SPEC
                                                                    `h:real^1->real^2`
                                                                    th))
                                                                    (MP_TAC
                                                                    (SPEC
                                                                    `g:real^1->real^2`
                                                                    th)))))
                                                                    (REPEAT
                                                                    (thenl_
                                                                    ANTS_TAC
                                                                    [
                                                                    thenl_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    HAS_BOUNDED_VARIATION_ON_SUBSET)
                                                                    (EXISTS_TAC
                                                                    `interval[vec 0:real^1,vec 1]`))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    LIPSCHITZ_IMP_HAS_BOUNDED_VARIATION)
                                                                    (REWRITE_TAC
                                                                    [BOUNDED_INTERVAL;
                                                                    GSYM dist]))
                                                                    (ASM_MESON_TAC
                                                                    []);
                                                                    then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [SUBSET_INTERVAL_1;
                                                                    DROP_VEC])
                                                                    (RULE_ASSUM_TAC
                                                                    (REWRITE_RULE
                                                                    [IN_INTERVAL_1;
                                                                    DROP_VEC])))
                                                                    ASM_REAL_ARITH_TAC];
                                                                    DISCH_THEN
                                                                    ((o)
                                                                    SUBST1_TAC
                                                                    SYM)])))
                                                                    (MATCH_MP_TAC
                                                                    (REAL_ARITH
                                                                    `a:real = b /\ c < d ==> c + a < d + b`)))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    VECTOR_VARIATION_EQ)
                                                                    (EXPAND_TAC
                                                                    "h"))
                                                                    (SIMP_TAC
                                                                    [IN_INTERVAL_1;
                                                                    GSYM
                                                                    REAL_NOT_LE]);
                                                                    ALL_TAC])
                                                                    (TRANS_TAC
                                                                    REAL_LET_TRANS
                                                                    `vector_variation (interval[a,b])
                       (\t. g a + (drop t - drop a) / (drop b - drop a) %
                                  ((g:real^1->real^2) b - g a))`))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    REAL_EQ_IMP_LE)
                                                                    (MATCH_MP_TAC
                                                                    VECTOR_VARIATION_EQ))
                                                                    (X_GEN_TAC
                                                                    `t:real^1`))
                                                                    (ASM_SIMP_TAC
                                                                    [CLOSED_OPEN_INTERVAL_1;
                                                                    REAL_LT_IMP_LE]))
                                                                    (REWRITE_TAC
                                                                    [IN_UNION;
                                                                    IN_INSERT;
                                                                    NOT_IN_EMPTY]))
                                                                    (REPEAT
                                                                    STRIP_TAC))
                                                                    (EXPAND_TAC
                                                                    "h"))
                                                                    (REWRITE_TAC
                                                                    []))
                                                                    (ASM_REWRITE_TAC
                                                                    [ENDS_IN_INTERVAL]))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    REAL_ARITH
                                                                    `(a - a) / b = &0`;
                                                                    VECTOR_MUL_LZERO]))
                                                                    (REWRITE_TAC
                                                                    [VECTOR_ADD_RID]))
                                                                    (ASM_SIMP_TAC
                                                                    [
                                                                    REAL_FIELD
                                                                    `a < b ==> (b - a) / (b - a) = &1`]))
                                                                    (CONV_TAC
                                                                    VECTOR_ARITH);
                                                                    ALL_TAC])
                                                                    (REWRITE_TAC
                                                                    [VECTOR_VARIATION_TRANSLATION]))
                                                                    (W
                                                                    ((o)
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (PART_MATCH
                                                                    ((o)
                                                                    lhand
                                                                    rand)
                                                                    VECTOR_VARIATION_VMUL))
                                                                    lhand)
                                                                    snd)))
                                                                    ANTS_TAC)
                                                                    [ALL_TAC;
                                                                    DISCH_THEN
                                                                    SUBST1_TAC])
                                                                    (REWRITE_TAC
                                                                    [
                                                                    ONCE_REWRITE_RULE
                                                                    [REAL_MUL_SYM]
                                                                    real_div;
                                                                    LIFT_CMUL]))
                                                                    (REWRITE_TAC
                                                                    [LIFT_DROP;
                                                                    LIFT_SUB]))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    VECTOR_ARITH
                                                                    `c % (x - a):real^N = --(c % a) + c % x`]))
                                                                    (SIMP_TAC
                                                                    [VECTOR_VARIATION_TRANSLATION;
                                                                    HAS_BOUNDED_VARIATION_ON_TRANSLATION;
                                                                    HAS_BOUNDED_VARIATION_ON_CMUL_EQ;
                                                                    VECTOR_VARIATION_CMUL;
                                                                    HAS_BOUNDED_VARIATION_ON_ID;
                                                                    BOUNDED_INTERVAL]))
                                                                    (REWRITE_TAC
                                                                    [VECTOR_VARIATION_ID]))
                                                                    (ASM_SIMP_TAC
                                                                    [INTERVAL_EQ_EMPTY_1;
                                                                    REAL_ARITH
                                                                    `a < b ==> ~(b < a)`]))
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_ABS_INV;
                                                                    real_abs;
                                                                    REAL_SUB_LE;
                                                                    REAL_LT_IMP_LE;
                                                                    REAL_FIELD
                                                                    `a < b ==> inv(b - a) * (b - a) = &1`]))
                                                                    (REWRITE_TAC
                                                                    [REAL_MUL_RID]))
                                                                    (
                                                                    REWRITE_TAC
                                                                    [REAL_LT_LE]))
                                                                 (SUBGOAL_THEN
                                                                    `(g:real^1->real^2) has_bounded_variation_on interval[a,b]`
                                                                    ASSUME_TAC))
                                                              [thenl_
                                                                 (then_
                                                                    (
                                                                    then_
                                                                    (MATCH_MP_TAC
                                                                    HAS_BOUNDED_VARIATION_ON_SUBSET)
                                                                    (EXISTS_TAC
                                                                    `interval[vec 0:real^1,vec 1]`))
                                                                    CONJ_TAC)
                                                                 [then_
                                                                    (
                                                                    then_
                                                                    (MATCH_MP_TAC
                                                                    LIPSCHITZ_IMP_HAS_BOUNDED_VARIATION)
                                                                    (REWRITE_TAC
                                                                    [BOUNDED_INTERVAL;
                                                                    GSYM dist]))
                                                                    (
                                                                    ASM_MESON_TAC
                                                                    []);
                                                                 then_
                                                                   (then_
                                                                    (REWRITE_TAC
                                                                    [SUBSET_INTERVAL_1;
                                                                    DROP_VEC])
                                                                    (RULE_ASSUM_TAC
                                                                    (REWRITE_RULE
                                                                    [IN_INTERVAL_1;
                                                                    DROP_VEC])))
                                                                   ASM_REAL_ARITH_TAC];
                                                              ALL_TAC])
                                                           CONJ_TAC)
                                                        [then_
                                                           (MATCH_MP_TAC
                                                              VECTOR_VARIATION_GE_NORM_FUNCTION)
                                                           (ASM_SIMP_TAC
                                                              [SEGMENT_1;
                                                              REAL_LT_IMP_LE;
                                                              SUBSET_REFL]);
                                                        ALL_TAC])
                                                     (ABBREV_TAC
                                                        `c:real^1 = midpoint(a,b)`))
                                                  (MP_TAC
                                                     (ISPECL
                                                        [`g:real^1->real^2`;
                                                        `a:real^1`;
                                                        `b:real^1`;
                                                        `c:real^1`]
                                                        VECTOR_VARIATION_COMBINE)))
                                               (SUBGOAL_THEN
                                                  `drop a < drop c /\ drop c < drop b`
                                                  STRIP_ASSUME_TAC))
                                            [then_
                                               (then_ (EXPAND_TAC "c")
                                                  (REWRITE_TAC
                                                     [midpoint;
                                                     DROP_CMUL;
                                                     DROP_ADD]))
                                               ASM_REAL_ARITH_TAC;
                                            then_
                                              (ASM_SIMP_TAC [REAL_LT_IMP_LE])
                                              (DISCH_THEN
                                                 ((o) SUBST1_TAC SYM))])
                                         (MATCH_MP_TAC
                                            (NORM_ARITH
                                               `!c:real^N. (norm(c - a) <= v /\ norm(b - c) <= w) /\
                 ~(dist(a,b) = dist(a,c) + dist(c,b))
                 ==> ~(norm(b - a) = v + w)`)))
                                      (EXISTS_TAC
                                         `(g:real^1->real^2) c`))
                                   CONJ_TAC)
                                [then_
                                   (then_
                                      (then_
                                         (then_
                                            (then_ CONJ_TAC
                                               (MATCH_MP_TAC
                                                  VECTOR_VARIATION_GE_NORM_FUNCTION))
                                            (ASM_SIMP_TAC
                                               [SEGMENT_1;
                                               REAL_LT_IMP_LE;
                                               SUBSET_REFL]))
                                         (FIRST_X_ASSUM
                                            ((o) MATCH_MP_TAC
                                               (MATCH_MP
                                                  (REWRITE_RULE [IMP_CONJ]
                                                     HAS_BOUNDED_VARIATION_ON_SUBSET)))))
                                      (REWRITE_TAC [SUBSET_INTERVAL_1]))
                                   ASM_REAL_ARITH_TAC;
                                REWRITE_TAC
                                  [GSYM between; BETWEEN_IN_SEGMENT]])
                             (FIRST_X_ASSUM
                                ((o) MATCH_MP_TAC
                                   (MATCH_MP
                                      (SET_RULE
                                         `s SUBSET t ==> ~(x IN t) ==> ~(x IN s)`)))))
                          (REWRITE_TAC [frontier; IN_DIFF]))
                       (DISCH_THEN ((o) MP_TAC CONJUNCT2))) (REWRITE_TAC []))
                 (FIRST_X_ASSUM
                    ((o) MATCH_MP_TAC
                       (MATCH_MP
                          (SET_RULE
                             `IMAGE g i SUBSET j ==> c IN i ==> g c IN j`)))))
              (ASM_REWRITE_TAC [IN_INTERVAL_1]);
           ALL_TAC]) (MATCH_MP_TAC SUBSET_ANTISYM)) CONJ_TAC)
  [then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (then_
                       (then_
                          (thenl_
                             (then_
                                (thenl_
                                   (then_
                                      (then_
                                         (then_
                                            (then_
                                               (MATCH_MP_TAC HULL_MINIMAL)
                                               (REWRITE_TAC
                                                  [CONVEX_CONVEX_HULL]))
                                            (MATCH_MP_TAC SUBSET_TRANS))
                                         (EXISTS_TAC
                                            `IMAGE g (interval [vec 0,vec 1] DIFF interval (a,b)) UNION
                IMAGE (h:real^1->real^2) (interval(a,b))`))
                                      CONJ_TAC)
                                   [then_
                                      (then_ (EXPAND_TAC "h")
                                         (REWRITE_TAC [path_image]))
                                      (SET_TAC []);
                                   then_ (REWRITE_TAC [UNION_SUBSET])
                                     (ASM_REWRITE_TAC [])]) CONJ_TAC)
                             [ASM_MESON_TAC [SUBSET; HULL_SUBSET]; ALL_TAC])
                          (TRANS_TAC SUBSET_TRANS
                             `segment[(g:real^1->real^2) a,g b]`))
                       (REWRITE_TAC [SEGMENT_OPEN_SUBSET_CLOSED]))
                    (FIRST_X_ASSUM
                       ((o) MATCH_MP_TAC
                          (MATCH_MP (REWRITE_RULE [IMP_CONJ] SUBSET_TRANS)))))
                 (REWRITE_TAC [FRONTIER_SUBSET_EQ]))
              (MATCH_MP_TAC COMPACT_IMP_CLOSED))
           (MATCH_MP_TAC COMPACT_CONVEX_HULL))
        (MATCH_MP_TAC COMPACT_PATH_IMAGE))
     (ASM_SIMP_TAC [SIMPLE_PATH_IMP_PATH]);
  then_
    (then_
       (then_
          (then_
             (thenl_
                (then_
                   (TRANS_TAC SUBSET_TRANS
                      `convex hull
       (IMAGE (g:real^1->real^2)
              (interval[vec 0,vec 1] DIFF interval(a,b)))`)
                   CONJ_TAC) [ASM_REWRITE_TAC [SUBSET_REFL]; ALL_TAC])
             (MATCH_MP_TAC HULL_MONO)) (EXPAND_TAC "h"))
       (REWRITE_TAC [path_image])) (SET_TAC [])];
|miz}));;

let ISOPERIMETRIC_CONVEXIFICATION = Miz3_inline.prove
 (`!g:real^1->real^2.
        rectifiable_path g /\
        simple_path g /\
        pathfinish g = pathstart g
        ==> ?h:real^1->real^2.
                rectifiable_path h /\
                simple_path h /\
                pathfinish h = pathstart h /\
                path_length h <= path_length g /\
                convex hull (path_image h) = convex hull (path_image g) /\
                path_image h = frontier(convex hull (path_image g))`,
  ("@binding:100/isoperimetric.ml:2535:4:ISOPERIMETRIC_CONVEXIFICATION:0", {miz|!(g:real^1->real^2). (rectifiable_path g /\ simple_path g /\ pathfinish g = pathstart g
==> (exists h.
         rectifiable_path h /\
         simple_path h /\
         pathfinish h = pathstart h /\
         path_length h <= path_length g /\
         convex hull path_image h = convex hull path_image g /\
         path_image h = frontier (convex hull path_image g))) by thenl_
  (then_
     (then_
        (thenl_
           (then_
              (then_
                 (thenl_
                    (then_
                       (then_
                          (thenl_
                             (then_
                                (then_
                                   (thenl_
                                      (then_
                                         (then_
                                            (thenl_
                                               (then_
                                                  (then_
                                                     (thenl_
                                                        (then_
                                                           (then_
                                                              (thenl_
                                                                 (then_
                                                                    (
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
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
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (SUBGOAL_THEN
                                                                    `!g:real^1->real^2.
        rectifiable_path g /\
        simple_path g /\
        pathfinish g = pathstart g /\
        pathstart g IN frontier(convex hull (path_image g))
        ==> ?h:real^1->real^2.
                rectifiable_path h /\
                simple_path h /\
                pathfinish h = pathstart h /\
                path_length h <= path_length g /\
                convex hull (path_image h) = convex hull (path_image g) /\
                path_image h = frontier(convex hull (path_image g))`
                                                                    MP_TAC)
                                                                    [ALL_TAC;
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REPEAT
                                                                    STRIP_TAC)
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `path_image g:real^2->bool`;
                                                                    `{}:real^2->bool`]
                                                                    CONVEX_HULL_REDUNDANT_SUBSET)))
                                                                    (REWRITE_TAC
                                                                    [EMPTY_SUBSET;
                                                                    DIFF_EMPTY;
                                                                    CONVEX_HULL_EMPTY]))
                                                                    (REWRITE_TAC
                                                                    [CONVEX_HULL_EQ_EMPTY;
                                                                    PATH_IMAGE_NONEMPTY]))
                                                                    (ASM_SIMP_TAC
                                                                    [COMPACT_PATH_IMAGE;
                                                                    SIMPLE_PATH_IMP_PATH]))
                                                                    (REWRITE_TAC
                                                                    [SUBSET;
                                                                    NOT_FORALL_THM;
                                                                    NOT_IMP]))
                                                                    (GEN_REWRITE_TAC
                                                                    ((o)
                                                                    ((o)
                                                                    ((o)
                                                                    LAND_CONV
                                                                    BINDER_CONV)
                                                                    LAND_CONV)
                                                                    RAND_CONV)
                                                                    [path_image]))
                                                                    (REWRITE_TAC
                                                                    [EXISTS_IN_IMAGE]))
                                                                    (DISCH_THEN
                                                                    (X_CHOOSE_THEN
                                                                    `t:real^1`
                                                                    STRIP_ASSUME_TAC)))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `shiftpath t (g:real^1->real^2)`))))
                                                                    (ASM_SIMP_TAC
                                                                    [RECTIFIABLE_PATH_SHIFTPATH;
                                                                    SIMPLE_PATH_SHIFTPATH]))
                                                                    (ASM_SIMP_TAC
                                                                    [PATH_LENGTH_SHIFTPATH;
                                                                    PATH_IMAGE_SHIFTPATH]))
                                                                    (RULE_ASSUM_TAC
                                                                    (REWRITE_RULE
                                                                    [IN_INTERVAL_1;
                                                                    DROP_VEC])))
                                                                    (ASM_SIMP_TAC
                                                                    [PATHSTART_SHIFTPATH;
                                                                    PATHFINISH_SHIFTPATH]))
                                                                    (DISCH_THEN
                                                                    MATCH_MP_TAC))
                                                                    (ASM_REWRITE_TAC
                                                                    [frontier;
                                                                    IN_DIFF]))
                                                                    (MATCH_MP_TAC
                                                                    CLOSURE_INC))
                                                                    (MATCH_MP_TAC
                                                                    HULL_INC))
                                                                    (REWRITE_TAC
                                                                    [path_image;
                                                                    IN_INTERVAL_1;
                                                                    DROP_VEC;
                                                                    IN_IMAGE]))
                                                                    (ASM_MESON_TAC
                                                                    [])])
                                                                    (REPEAT
                                                                    STRIP_TAC))
                                                                    (ABBREV_TAC
                                                                    `L = path_length(g:real^1->real^2)`))
                                                                    (MP_TAC
                                                                    (ISPEC
                                                                    `g:real^1->real^2`
                                                                    ARC_LENGTH_REPARAMETRIZATION)))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (DISCH_THEN
                                                                    (X_CHOOSE_THEN
                                                                    `g':real^1->real^2`
                                                                    ((o)
                                                                    STRIP_ASSUME_TAC
                                                                    GSYM))))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (SUBGOAL_THEN
                                                                    `&0 <= L /\
    path_length g' = L /\
    simple_path(g':real^1->real^2) /\
    rectifiable_path(g':real^1->real^2) /\
    pathfinish g' = pathstart g' /\
    pathstart g' IN frontier(convex hull (path_image g')) /\
    (!x y. x IN interval[vec 0,vec 1] /\ y IN interval[vec 0,vec 1]
           ==> dist(g' x,g' y) <= L * dist(x,y))`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
                                                                    (ASM_REWRITE_TAC
                                                                    [])
                                                                    (ASM_MESON_TAC
                                                                    [PATH_LENGTH_POS_LE;
                                                                    SIMPLE_PATH_IMP_PATH]);
                                                                    then_
                                                                    (POP_ASSUM_LIST
                                                                    (K
                                                                    ALL_TAC))
                                                                    (SPEC_TAC
                                                                    (`g':real^1->real^2`,
                                                                    `g:real^1->real^2`))])
                                                                    (REPEAT
                                                                    STRIP_TAC))
                                                                    (ASM_CASES_TAC
                                                                    `(path_image g:real^2->bool) SUBSET frontier(convex hull path_image g)`))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (EXISTS_TAC
                                                                    `g:real^1->real^2`)
                                                                    (ASM_REWRITE_TAC
                                                                    [REAL_LE_REFL]))
                                                                    (CONV_TAC
                                                                    SYM_CONV))
                                                                    (MATCH_MP_TAC
                                                                    lemma3))
                                                                    (ASM_REWRITE_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `?a b. (!n. a n IN interval[vec 0,vec 1]) /\
          (!n. b n IN interval[vec 0,vec 1]) /\
          (!n:num. drop(a n) <= drop(b n)) /\
          (!n. g(a n) IN frontier(convex hull (path_image g))) /\
          (!n. g(b n) IN frontier(convex hull (path_image g))) /\
          components
            {t | t IN interval[vec 0,vec 1] /\
                 (g:real^1->real^2) t IN
                 (:real^2) DIFF frontier(convex hull (path_image g))} =
          {interval(a n,b n) | n IN (:num)}`
                                                                    STRIP_ASSUME_TAC))
                                                                    [
                                                                    thenl_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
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
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (SUBGOAL_THEN
                                                                    `open_in (subtopology euclidean (interval[vec 0,vec 1]))
              {t | t IN interval[vec 0,vec 1] /\
                   (g:real^1->real^2) t IN
                   (:real^2) DIFF frontier(convex hull (path_image g))}`
                                                                    ASSUME_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    CONTINUOUS_OPEN_IN_PREIMAGE)
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    closed;
                                                                    FRONTIER_CLOSED]))
                                                                    (MATCH_MP_TAC
                                                                    LIPSCHITZ_IMP_CONTINUOUS_ON))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM dist]))
                                                                    (ASM_MESON_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    (ABBREV_TAC
                                                                    `s =
        {t | t IN interval[vec 0,vec 1] /\
             (g:real^1->real^2) t IN
             (:real^2) DIFF frontier(convex hull (path_image g))}`))
                                                                    (ASM_CASES_TAC
                                                                    `s:real^1->bool = {}`))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (UNDISCH_TAC
                                                                    `s:real^1->bool = {}`)
                                                                    (EXPAND_TAC
                                                                    "s"))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `{t | t IN k /\ g t IN UNIV DIFF f} = {}
        ==> IMAGE g k SUBSET f`)))))
                                                                    (ASM_REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    path_image]);
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `COUNTABLE(components(s:real^1->bool))`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (EXPAND_TAC
                                                                    "s")
                                                                    (MATCH_MP_TAC
                                                                    COUNTABLE_COMPONENTS))
                                                                    (MATCH_MP_TAC
                                                                    LOCALLY_OPEN_SUBSET))
                                                                    (EXISTS_TAC
                                                                    `interval[vec 0:real^1,vec 1]`))
                                                                    (ASM_SIMP_TAC
                                                                    [CONVEX_IMP_LOCALLY_CONNECTED;
                                                                    CONVEX_INTERVAL]);
                                                                    ALL_TAC])
                                                                    (MP_TAC
                                                                    (ISPEC
                                                                    `components(s:real^1->bool)`
                                                                    COUNTABLE_AS_IMAGE)))
                                                                    (ASM_REWRITE_TAC
                                                                    [COMPONENTS_EQ_EMPTY]))
                                                                    (DISCH_THEN
                                                                    (X_CHOOSE_TAC
                                                                    `q:num->real^1->bool`)))
                                                                    (SUBGOAL_THEN
                                                                    `!n:num. ?a b:real^1. q n = interval(a,b)`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (X_GEN_TAC
                                                                    `n:num`)
                                                                    (MP_TAC
                                                                    (ISPEC
                                                                    `closure((q:num->real^1->bool) n)`
                                                                    CONNECTED_COMPACT_INTERVAL_1)))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    fst)
                                                                    EQ_IMP_RULE)))
                                                                    ANTS_TAC)
                                                                    [
                                                                    thenl_
                                                                    CONJ_TAC
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    CONNECTED_CLOSURE)
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `s = IMAGE q UNIV
            ==> (!x. x IN s ==> connected x) ==> connected(q n)`)))))
                                                                    (REWRITE_TAC
                                                                    [IN_COMPONENTS_CONNECTED]);
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [COMPACT_EQ_BOUNDED_CLOSED;
                                                                    CLOSED_CLOSURE])
                                                                    (MATCH_MP_TAC
                                                                    BOUNDED_SUBSET))
                                                                    (EXISTS_TAC
                                                                    `interval[vec 0:real^1,vec 1]`))
                                                                    (REWRITE_TAC
                                                                    [BOUNDED_INTERVAL]))
                                                                    (MATCH_MP_TAC
                                                                    CLOSURE_MINIMAL))
                                                                    (REWRITE_TAC
                                                                    [CLOSED_INTERVAL])];
                                                                    thenl_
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
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    MONO_EXISTS)
                                                                    (X_GEN_TAC
                                                                    `a:real^1`))
                                                                    (MATCH_MP_TAC
                                                                    MONO_EXISTS))
                                                                    (X_GEN_TAC
                                                                    `b:real^1`))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    INTERIOR_INTERVAL]))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    SUBST1_TAC
                                                                    SYM)))
                                                                    (CONV_TAC
                                                                    SYM_CONV))
                                                                    (TRANS_TAC
                                                                    EQ_TRANS
                                                                    `interior((q:num->real^1->bool) n)`))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    CONVEX_INTERIOR_CLOSURE)
                                                                    (REWRITE_TAC
                                                                    [CONVEX_CONNECTED_1]))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `s = IMAGE q UNIV
            ==> (!x. x IN s ==> connected x) ==> connected(q n)`)))))
                                                                    (REWRITE_TAC
                                                                    [IN_COMPONENTS_CONNECTED]);
                                                                    ALL_TAC])
                                                                    (MATCH_MP_TAC
                                                                    INTERIOR_OPEN))
                                                                    (MATCH_MP_TAC
                                                                    OPEN_IN_OPEN_TRANS))
                                                                    (EXISTS_TAC
                                                                    `interval(vec 0:real^1,vec 1)`))
                                                                    (REWRITE_TAC
                                                                    [OPEN_INTERVAL]))
                                                                    (MATCH_MP_TAC
                                                                    OPEN_IN_SUBSET_TRANS))
                                                                    (EXISTS_TAC
                                                                    `interval[vec 0:real^1,vec 1]`))
                                                                    (REWRITE_TAC
                                                                    [INTERVAL_OPEN_SUBSET_CLOSED]))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    OPEN_IN_TRANS)
                                                                    (EXISTS_TAC
                                                                    `s:real^1->bool`))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    OPEN_IN_COMPONENTS_LOCALLY_CONNECTED)
                                                                    CONJ_TAC)
                                                                    [ALL_TAC;
                                                                    ASM
                                                                    SET_TAC
                                                                    []])
                                                                    (MATCH_MP_TAC
                                                                    LOCALLY_OPEN_SUBSET))
                                                                    (EXISTS_TAC
                                                                    `interval[vec 0:real^1,vec 1]`))
                                                                    (SIMP_TAC
                                                                    [CONVEX_IMP_LOCALLY_CONNECTED;
                                                                    CONVEX_INTERVAL]);
                                                                    ALL_TAC])
                                                                    (EXPAND_TAC
                                                                    "s"))
                                                                    (MATCH_MP_TAC
                                                                    CONTINUOUS_OPEN_IN_PREIMAGE))
                                                                    (ASM_SIMP_TAC
                                                                    [
                                                                    GSYM path;
                                                                    RECTIFIABLE_PATH_IMP_PATH]))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    closed;
                                                                    FRONTIER_CLOSED]);
                                                                    thenl_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [OPEN_CLOSED_INTERVAL_1])
                                                                    (MATCH_MP_TAC
                                                                    (SET_RULE
                                                                    `(~(a IN t) /\ ~(b IN t)) /\ t SUBSET s
            ==> t SUBSET s DIFF {a,b}`)))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    CONJ_TAC
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `s = IMAGE q UNIV ==> ~(a IN UNIONS s) ==> ~(a IN q n)`)))))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    UNIONS_COMPONENTS]))
                                                                    (EXPAND_TAC
                                                                    "s"))
                                                                    (RULE_ASSUM_TAC
                                                                    (REWRITE_RULE
                                                                    [pathstart;
                                                                    pathfinish])))
                                                                    (ASM
                                                                    SET_TAC
                                                                    []);
                                                                    ALL_TAC]]])
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `s = IMAGE q UNIV
          ==> UNIONS s SUBSET t
              ==> q n SUBSET t`)))))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    UNIONS_COMPONENTS]))
                                                                    (EXPAND_TAC
                                                                    "s"))
                                                                    (REWRITE_TAC
                                                                    [SUBSET_RESTRICT]);
                                                                    REWRITE_TAC
                                                                    [SKOLEM_THM]])
                                                                    (MATCH_MP_TAC
                                                                    MONO_EXISTS))
                                                                    (X_GEN_TAC
                                                                    `a:num->real^1`))
                                                                    (MATCH_MP_TAC
                                                                    MONO_EXISTS))
                                                                    (X_GEN_TAC
                                                                    `b:num->real^1`))
                                                                    DISCH_TAC)
                                                                    (SUBGOAL_THEN
                                                                    `!n. drop((a:num->real^1) n) < drop(b n)`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    INTERVAL_NE_EMPTY_1])
                                                                    (FIRST_X_ASSUM
                                                                    (fun th
                                                                    ->
                                                                    GEN_REWRITE_TAC
                                                                    ((o)
                                                                    ((o)
                                                                    BINDER_CONV
                                                                    RAND_CONV)
                                                                    LAND_CONV)
                                                                    [GSYM th])))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `s = IMAGE q UNIV
        ==> (!c. c IN s ==> ~(c = {})) ==> !n. ~(q n = {})`)))))
                                                                    (REWRITE_TAC
                                                                    [IN_COMPONENTS_NONEMPTY]);
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `!n. interval((a:num->real^1) n,b n) SUBSET s`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    GEN_TAC
                                                                    (FIRST_X_ASSUM
                                                                    (fun th
                                                                    ->
                                                                    GEN_REWRITE_TAC
                                                                    LAND_CONV
                                                                    [GSYM th])))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `s = IMAGE q UNIV
        ==> (!c. c IN s ==> c SUBSET t) ==> q n SUBSET t`)))))
                                                                    GEN_TAC)
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (MATCH_MP
                                                                    IN_COMPONENTS_SUBSET))))
                                                                    (ASM
                                                                    SET_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `!n. closure(interval((a:num->real^1) n,b n)) SUBSET interval[vec 0,vec 1]`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    GEN_TAC
                                                                    (MATCH_MP_TAC
                                                                    CLOSURE_MINIMAL))
                                                                    (REWRITE_TAC
                                                                    [CLOSED_INTERVAL]))
                                                                    (ASM
                                                                    SET_TAC
                                                                    []);
                                                                    then_
                                                                    (ASM_SIMP_TAC
                                                                    [CLOSURE_OPEN_INTERVAL;
                                                                    INTERVAL_NE_EMPTY_1])
                                                                    DISCH_TAC])
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_LT_IMP_LE]))
                                                                    (MATCH_MP_TAC
                                                                    (TAUT
                                                                    `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`)))
                                                                    CONJ_TAC)
                                                                    [
                                                                    ASM_MESON_TAC
                                                                    [SUBSET;
                                                                    ENDS_IN_INTERVAL;
                                                                    INTERVAL_NE_EMPTY_1;
                                                                    REAL_LT_IMP_LE];
                                                                    STRIP_TAC])
                                                                    (ONCE_REWRITE_TAC
                                                                    [CONJ_ASSOC]))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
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
                                                                    CONJ_TAC
                                                                    (X_GEN_TAC
                                                                    `n:num`))
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `s:real^1->bool`;
                                                                    `interval((a:num->real^1) n,b n)`]
                                                                    IN_COMPONENTS_MAXIMAL)))
                                                                    (thenl_
                                                                    (then_
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    fst)
                                                                    EQ_IMP_RULE))
                                                                    ANTS_TAC)
                                                                    [
                                                                    then_
                                                                    (ASM_REWRITE_TAC
                                                                    [IN_IMAGE;
                                                                    IN_UNIV])
                                                                    (MESON_TAC
                                                                    []);
                                                                    DISCH_THEN
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    last)
                                                                    CONJUNCTS)]))
                                                                    [
                                                                    DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `(a:num->real^1) n INSERT interval(a n,b n)`));
                                                                    DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `(b:num->real^1) n INSERT interval(a n,b n)`))])
                                                                    (REWRITE_TAC
                                                                    [NOT_INSERT_EMPTY;
                                                                    INSERT_SUBSET;
                                                                    IMP_CONJ]))
                                                                    (thenl_
                                                                    ANTS_TAC
                                                                    [
                                                                    SET_TAC
                                                                    [];
                                                                    ALL_TAC]))
                                                                    (MATCH_MP_TAC
                                                                    (TAUT
                                                                    `q /\ ~s /\ r /\ (~t ==> p) ==> (p ==> q ==> r ==> s) ==> t`)))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    SET_RULE
                                                                    `x INSERT s = s <=> x IN s`;
                                                                    ENDS_IN_INTERVAL]))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (EXPAND_TAC
                                                                    "s"))
                                                                    (SIMP_TAC
                                                                    [IN_ELIM_THM;
                                                                    IN_DIFF;
                                                                    IN_UNIV]))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (MATCH_MP_TAC
                                                                    CONNECTED_INTERMEDIATE_CLOSURE))
                                                                    (EXISTS_TAC
                                                                    `interval((a:num->real^1) n,b n)`))
                                                                    (ASM_SIMP_TAC
                                                                    [CLOSURE_INTERVAL;
                                                                    INTERVAL_EQ_EMPTY_1]))
                                                                    (ASM_REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    REAL_NOT_LT;
                                                                    CONNECTED_INTERVAL]))
                                                                    (REWRITE_TAC
                                                                    [INSERT_SUBSET;
                                                                    ENDS_IN_INTERVAL]))
                                                                    (REWRITE_TAC
                                                                    [INTERVAL_OPEN_SUBSET_CLOSED;
                                                                    INTERVAL_NE_EMPTY_1]))
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_LT_IMP_LE]))
                                                                    (SET_TAC
                                                                    []);
                                                                    then_
                                                                    (then_
                                                                    (GEN_REWRITE_TAC
                                                                    I
                                                                    [EXTENSION])
                                                                    (REWRITE_TAC
                                                                    [IN_IMAGE;
                                                                    IN_ELIM_THM;
                                                                    IN_UNIV]))
                                                                    (ASM
                                                                    SET_TAC
                                                                    [])];
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `?h. (!n. simple_path (h n) /\
             rectifiable_path (h n) /\
             pathstart (h n) = pathstart g /\
             pathfinish (h n) = pathfinish g /\
             convex hull path_image (h n) = convex hull path_image g /\
             (!x y.
                x IN interval [vec 0,vec 1] /\ y IN interval [vec 0,vec 1]
                ==> dist (h n x,h n y) <= L * dist (x,y)) /\
             (!x.
                x IN UNIONS {interval (a m,b m) | m < n}
                ==> h n x IN frontier (convex hull path_image g)) /\
             (!x. ~(x IN UNIONS {interval (a m,b m) | m < n})
                  ==> h n x = g x)) /\
        (!n x. ~(x IN interval(a n,b n) /\
                 !m. m < n ==> ~(x IN interval(a m,b m)))
               ==> (h:num->real^1->real^2)(SUC n) x = h n x)`
                                                                    MP_TAC))
                                                                    [
                                                                    thenl_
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
                                                                    (thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    DEPENDENT_CHOICE)
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (EXISTS_TAC
                                                                    `g:real^1->real^2`)
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (REWRITE_TAC
                                                                    [LT]))
                                                                    (SET_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    `n:num`;
                                                                    `h:real^1->real^2`]))
                                                                    STRIP_TAC)
                                                                    (ASM_CASES_TAC
                                                                    `interval(a n,b n) = {} \/
      ?m. m:num < n /\
          interval(a(n):real^1,b(n)) SUBSET interval(a m,b m)`))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (thenl_
                                                                    (SUBGOAL_THEN
                                                                    `UNIONS {interval(a m:real^1,b m) | m < SUC n} =
        UNIONS {interval(a m:real^1,b m) | m < n}`
                                                                    SUBST1_TAC)
                                                                    [
                                                                    then_
                                                                    (REWRITE_TAC
                                                                    [LT;
                                                                    UNIONS_GSPEC])
                                                                    (ASM
                                                                    SET_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    (EXISTS_TAC
                                                                    `h:real^1->real^2`))
                                                                    (ASM_REWRITE_TAC
                                                                    []);
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (GEN_REWRITE_RULE
                                                                    I
                                                                    [DE_MORGAN_THM])))
                                                                    (REWRITE_TAC
                                                                    [INTERVAL_NE_EMPTY_1;
                                                                    NOT_EXISTS_THM]))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    TAUT
                                                                    `~(p /\ q) <=> p ==> ~q`]))
                                                                    STRIP_TAC])
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `h:real^1->real^2`;
                                                                    `(a:num->real^1) n`;
                                                                    `(b:num->real^1) n`;
                                                                    `L:real`]
                                                                    STEP_LEMMA)))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (SUBGOAL_THEN
                                                                    `(h:real^1->real^2)(a(n:num)) = g(a n) /\
      (h:real^1->real^2)(b(n:num)) = g(b n)`
                                                                    STRIP_ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    CONJ_TAC
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `s = {i n | n IN (:num)} ==> ~(x IN UNIONS s)
        ==> ~(x IN UNIONS {i n | P n})`)))))
                                                                    (REWRITE_TAC
                                                                    [UNIONS_INSERT;
                                                                    UNION_EMPTY;
                                                                    GSYM
                                                                    UNIONS_COMPONENTS]))
                                                                    (ASM
                                                                    SET_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `!x. x IN interval(a(n:num),b n) ==> (h:real^1->real^2) x = g x`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REPEAT
                                                                    STRIP_TAC)
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC))
                                                                    (REWRITE_TAC
                                                                    [UNIONS_GSPEC;
                                                                    IN_ELIM_THM]))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `(!m. m < n ==> ~(k n SUBSET k m))
        ==> x IN k n /\
            (!s t. s IN {k n | n IN (:num)} /\
                   t IN {k n | n IN (:num)} /\
                   ~(s = t)
                   ==> DISJOINT s t)
            ==> ~(?m. m < n /\ x IN k m)`)))))
                                                                    (ASM_REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    pairwise]))
                                                                    (FIRST_X_ASSUM
                                                                    (fun th
                                                                    ->
                                                                    GEN_REWRITE_TAC
                                                                    RAND_CONV
                                                                    [SYM th])))
                                                                    (REWRITE_TAC
                                                                    [PAIRWISE_INSERT;
                                                                    DISJOINT_EMPTY]))
                                                                    (REWRITE_TAC
                                                                    [PAIRWISE_DISJOINT_COMPONENTS]);
                                                                    ALL_TAC])
                                                                    ANTS_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (ASM_REWRITE_TAC
                                                                    [])
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `(!x. x IN s ==> h x = g x)
        ==> IMAGE g s INTER k = j
            ==> IMAGE h s INTER k = j`)))))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `s = {k n | n IN (:num)}
        ==> IMAGE g (UNIONS s) INTER f = {}
            ==> IMAGE g (k n) INTER f = {}`)))))
                                                                    (REWRITE_TAC
                                                                    [UNIONS_INSERT;
                                                                    UNION_EMPTY;
                                                                    GSYM
                                                                    UNIONS_COMPONENTS]))
                                                                    (ASM
                                                                    SET_TAC
                                                                    []);
                                                                    MATCH_MP_TAC
                                                                    MONO_EXISTS])
                                                                    (X_GEN_TAC
                                                                    `f:real^1->real^2`))
                                                                    STRIP_TAC)
                                                                    (ASM_REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    CONJ_ASSOC]))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    LIPSCHITZ_IMP_RECTIFIABLE_PATH)
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM dist]))
                                                                    (ASM_MESON_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    (REWRITE_TAC
                                                                    [LT;
                                                                    SET_RULE
                                                                    `{f x | x = a \/ P x} = (f a) INSERT {f x | P x}`]))
                                                                    (ASM_REWRITE_TAC
                                                                    [UNIONS_INSERT;
                                                                    FORALL_IN_UNION]))
                                                                    (REWRITE_TAC
                                                                    [IN_UNION;
                                                                    DE_MORGAN_THM]))
                                                                    (ASM_SIMP_TAC
                                                                    []))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    CONJ_ASSOC]))
                                                                    (REPEAT
                                                                    CONJ_TAC))
                                                                    [
                                                                    then_
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `IMAGE f c SUBSET t
        ==> i SUBSET c ==> !x. x IN i ==> f x IN t`))))
                                                                    (REWRITE_TAC
                                                                    [INTERVAL_OPEN_SUBSET_CLOSED]);
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (X_GEN_TAC
                                                                    `x:real^1`)
                                                                    DISCH_TAC)
                                                                    (SUBGOAL_THEN
                                                                    `(f:real^1->real^2) x = h x`
                                                                    (fun th
                                                                    ->
                                                                    ASM_SIMP_TAC
                                                                    [th])))
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `(!m. m < n ==> ~(k n SUBSET k m))
          ==> (x IN UNIONS {k m | m < n}) /\
              (!s t. s IN {k n | n IN (:num)} /\
                     t IN {k n | n IN (:num)} /\
                     ~(s = t)
                     ==> DISJOINT s t)
              ==> ~(x IN k n)`)))))
                                                                    (ASM_REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    pairwise]))
                                                                    (FIRST_X_ASSUM
                                                                    (fun th
                                                                    ->
                                                                    GEN_REWRITE_TAC
                                                                    RAND_CONV
                                                                    [SYM th])))
                                                                    (REWRITE_TAC
                                                                    [PAIRWISE_INSERT;
                                                                    DISJOINT_EMPTY]))
                                                                    (REWRITE_TAC
                                                                    [PAIRWISE_DISJOINT_COMPONENTS]);
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (X_GEN_TAC
                                                                    `x:real^1`)
                                                                    (ASM_CASES_TAC
                                                                    `x IN interval((a:num->real^1) n,b n)`))
                                                                    (ASM_SIMP_TAC
                                                                    []))
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MATCH_MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `(!m. m < n ==> ~(k n SUBSET k m))
         ==> x IN k n /\
            (!s t. s IN {k n | n IN (:num)} /\
                       t IN {k n | n IN (:num)} /\
                       ~(s = t)
                       ==> DISJOINT s t)
            ==> ~(!m. m < n ==> ~(x IN k m)) ==> p`)))))
                                                                    (ASM_REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    pairwise]))
                                                                    (FIRST_X_ASSUM
                                                                    (fun th
                                                                    ->
                                                                    GEN_REWRITE_TAC
                                                                    RAND_CONV
                                                                    [SYM th])))
                                                                    (REWRITE_TAC
                                                                    [PAIRWISE_INSERT;
                                                                    DISJOINT_EMPTY]))
                                                                    (REWRITE_TAC
                                                                    [PAIRWISE_DISJOINT_COMPONENTS])];
                                                                    REWRITE_TAC
                                                                    [SKOLEM_THM;
                                                                    FORALL_AND_THM]])
                                                                    (DISCH_THEN
                                                                    (X_CHOOSE_THEN
                                                                    `f:num->real^1->real^2`
                                                                    STRIP_ASSUME_TAC)))
                                                                    (SUBGOAL_THEN
                                                                    `!x. ?y. x IN interval[vec 0,vec 1]
            ==> eventually (\n. (f:num->real^1->real^2) n x = y) sequentially`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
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
                                                                    (X_GEN_TAC
                                                                    `x:real^1`)
                                                                    (ASM_CASES_TAC
                                                                    `(x:real^1) IN interval[vec 0,vec 1]`))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (ASM_CASES_TAC
                                                                    `(x:real^1) IN UNIONS {interval (a n,b n) | n IN (:num)}`))
                                                                    [ALL_TAC;
                                                                    then_
                                                                    (then_
                                                                    (EXISTS_TAC
                                                                    `(g:real^1->real^2) x`)
                                                                    (REWRITE_TAC
                                                                    [EVENTUALLY_SEQUENTIALLY]))
                                                                    (ASM
                                                                    SET_TAC
                                                                    [])])
                                                                    (FIRST_X_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (GEN_REWRITE_RULE
                                                                    I
                                                                    [IN_UNIONS]))))
                                                                    (REWRITE_TAC
                                                                    [EXISTS_IN_GSPEC;
                                                                    IN_UNIV]))
                                                                    (GEN_REWRITE_TAC
                                                                    LAND_CONV
                                                                    [num_WOP]))
                                                                    (DISCH_THEN
                                                                    (X_CHOOSE_THEN
                                                                    `n:num`
                                                                    STRIP_ASSUME_TAC)))
                                                                    (EXISTS_TAC
                                                                    `(f:num->real^1->real^2) (n + 1) x`))
                                                                    (REWRITE_TAC
                                                                    [EVENTUALLY_SEQUENTIALLY]))
                                                                    (EXISTS_TAC
                                                                    `n + 1`))
                                                                    (MATCH_MP_TAC
                                                                    (MESON
                                                                    [LE_EXISTS]
                                                                    `(!d:num. P(n + d)) ==> (!m. n <= m ==> P m)`)))
                                                                    INDUCT_TAC)
                                                                    (REWRITE_TAC
                                                                    [ADD_CLAUSES]))
                                                                    (FIRST_X_ASSUM
                                                                    (fun th
                                                                    ->
                                                                    GEN_REWRITE_TAC
                                                                    RAND_CONV
                                                                    [SYM th])))
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `n:num`))
                                                                    CONJUNCT2)))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (REWRITE_TAC
                                                                    [SKOLEM_THM]))
                                                                    (MATCH_MP_TAC
                                                                    MONO_EXISTS))
                                                                    (X_GEN_TAC
                                                                    `h:real^1->real^2`))
                                                                    (DISCH_THEN
                                                                    (LABEL_TAC
                                                                    "*")))
                                                                    (
                                                                    SUBGOAL_THEN
                                                                    `!x y. x IN interval[vec 0,vec 1] /\ y IN interval[vec 0,vec 1]
          ==> dist((h:real^1->real^2) x,h y) <= L * dist(x,y)`
                                                                    ASSUME_TAC))
                                                                 [then_
                                                                    (
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REPEAT
                                                                    GEN_TAC)
                                                                    STRIP_TAC)
                                                                    (REMOVE_THEN
                                                                    "*"
                                                                    (fun th
                                                                    ->
                                                                    then_
                                                                    (MP_TAC
                                                                    (SPEC
                                                                    `y:real^1`
                                                                    th))
                                                                    (MP_TAC
                                                                    (SPEC
                                                                    `x:real^1`
                                                                    th)))))
                                                                    (ASM_REWRITE_TAC
                                                                    [IMP_IMP;
                                                                    GSYM
                                                                    EVENTUALLY_AND]))
                                                                    (REWRITE_TAC
                                                                    [EVENTUALLY_SEQUENTIALLY]))
                                                                    (DISCH_THEN
                                                                    (X_CHOOSE_THEN
                                                                    `n:num`
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `n:num`)))))
                                                                    (REWRITE_TAC
                                                                    [LE_REFL]))
                                                                    (
                                                                    ASM_MESON_TAC
                                                                    []);
                                                                 ALL_TAC])
                                                              (MATCH_MP_TAC
                                                                 (TAUT
                                                                    `p /\ (p ==> q) ==> p /\ q`)))
                                                           CONJ_TAC)
                                                        [then_
                                                           (then_
                                                              (MATCH_MP_TAC
                                                                 LIPSCHITZ_IMP_RECTIFIABLE_PATH)
                                                              (REWRITE_TAC
                                                                 [GSYM dist]))
                                                           (ASM_MESON_TAC []);
                                                        DISCH_TAC])
                                                     (MATCH_MP_TAC
                                                        (TAUT
                                                           `p /\ (p ==> q) ==> p /\ q`)))
                                                  CONJ_TAC)
                                               [then_
                                                  (then_
                                                     (then_
                                                        (then_
                                                           (then_
                                                              (then_
                                                                 (then_
                                                                    (
                                                                    then_
                                                                    (then_
                                                                    (ASM_SIMP_TAC
                                                                    [simple_path;
                                                                    RECTIFIABLE_PATH_IMP_PATH])
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    `x:real^1`;
                                                                    `y:real^1`]))
                                                                    STRIP_TAC)
                                                                    (
                                                                    REMOVE_THEN
                                                                    "*"
                                                                    (fun th
                                                                    ->
                                                                    then_
                                                                    (MP_TAC
                                                                    (SPEC
                                                                    `y:real^1`
                                                                    th))
                                                                    (MP_TAC
                                                                    (SPEC
                                                                    `x:real^1`
                                                                    th)))))
                                                                 (ASM_REWRITE_TAC
                                                                    [IMP_IMP;
                                                                    GSYM
                                                                    EVENTUALLY_AND]))
                                                              (REWRITE_TAC
                                                                 [EVENTUALLY_SEQUENTIALLY]))
                                                           (DISCH_THEN
                                                              (X_CHOOSE_THEN
                                                                 `n:num`
                                                                 ((o) MP_TAC
                                                                    (
                                                                    SPEC
                                                                    `n:num`)))))
                                                        (REWRITE_TAC
                                                           [LE_REFL]))
                                                     (RULE_ASSUM_TAC
                                                        (REWRITE_RULE
                                                           [simple_path])))
                                                  (ASM_MESON_TAC []);
                                               DISCH_TAC])
                                            (MATCH_MP_TAC
                                               (TAUT
                                                  `p /\ (p ==> q) ==> p /\ q`)))
                                         CONJ_TAC)
                                      [then_
                                         (then_
                                            (then_
                                               (then_
                                                  (then_
                                                     (REMOVE_THEN "*"
                                                        (fun th ->
                                                           then_
                                                             (MP_TAC
                                                                (SPEC
                                                                   `vec 0:real^1`
                                                                   th))
                                                             (MP_TAC
                                                                (SPEC
                                                                   `vec 1:real^1`
                                                                   th))))
                                                     (REWRITE_TAC
                                                        [ENDS_IN_UNIT_INTERVAL;
                                                        IMP_IMP;
                                                        GSYM EVENTUALLY_AND]))
                                                  (REWRITE_TAC
                                                     [EVENTUALLY_SEQUENTIALLY]))
                                               (DISCH_THEN
                                                  (X_CHOOSE_THEN
                                                     `n:num`
                                                     ((o) MP_TAC
                                                        (SPEC
                                                           `n:num`)))))
                                            (REWRITE_TAC [LE_REFL]))
                                         (ASM_MESON_TAC
                                            [pathstart; pathfinish]);
                                      DISCH_TAC])
                                   (MATCH_MP_TAC
                                      (TAUT
                                         `p /\ (p ==> q) ==> p /\ q`)))
                                CONJ_TAC)
                             [then_
                                (then_ (ASM_REWRITE_TAC [])
                                   (MATCH_MP_TAC PATH_LENGTH_LIPSCHITZ))
                                (ASM_REWRITE_TAC [GSYM dist]);
                             DISCH_TAC])
                          (MATCH_MP_TAC
                             (TAUT `(p ==> q) /\ p ==> p /\ q`)))
                       CONJ_TAC)
                    [thenl_
                       (then_
                          (then_
                             (then_
                                (then_
                                   (then_
                                      (then_
                                         (then_
                                            (then_
                                               (DISCH_THEN
                                                  (fun th ->
                                                     then_
                                                       (SUBST1_TAC (SYM th))
                                                       (ASSUME_TAC th)))
                                               (CONV_TAC SYM_CONV))
                                            (MATCH_MP_TAC lemma3))
                                         (ASM_REWRITE_TAC []))
                                      (GEN_REWRITE_TAC LAND_CONV [path_image]))
                                   (REWRITE_TAC [SUBSET; FORALL_IN_IMAGE]))
                                (X_GEN_TAC `x:real^1`))
                             DISCH_TAC)
                          (ASM_CASES_TAC
                             `?n. x IN interval((a:num->real^1) n,b n)`))
                       [then_
                          (then_
                             (then_
                                (then_
                                   (then_
                                      (then_
                                         (then_
                                            (then_
                                               (then_
                                                  (then_
                                                     (FIRST_X_ASSUM
                                                        (X_CHOOSE_TAC
                                                           `n:num`))
                                                     (REMOVE_THEN "*"
                                                        ((o) MP_TAC
                                                           (SPEC
                                                              `x:real^1`))))
                                                  (ASM_REWRITE_TAC
                                                     [EVENTUALLY_SEQUENTIALLY]))
                                               (DISCH_THEN
                                                  (X_CHOOSE_THEN
                                                     `N:num`
                                                     ((o) MP_TAC
                                                        (SPEC
                                                           `N + SUC n`)))))
                                            (REWRITE_TAC [LE_ADD]))
                                         (DISCH_THEN ((o) SUBST1_TAC SYM)))
                                      (FIRST_X_ASSUM MATCH_MP_TAC))
                                   (REWRITE_TAC [UNIONS_GSPEC; IN_ELIM_THM]))
                                (EXISTS_TAC `n:num`))
                             (ASM_REWRITE_TAC [])) ARITH_TAC;
                       thenl_
                         (then_
                            (then_
                               (then_
                                  (then_
                                     (then_
                                        (REMOVE_THEN "*"
                                           ((o) MP_TAC
                                              (SPEC `x:real^1`)))
                                        (ASM_REWRITE_TAC
                                           [EVENTUALLY_SEQUENTIALLY]))
                                     (DISCH_THEN
                                        (X_CHOOSE_THEN `n:num`
                                           ((o) MP_TAC
                                              (SPEC `n:num`)))))
                                  (REWRITE_TAC [LE_REFL]))
                               (DISCH_THEN ((o) SUBST1_TAC SYM)))
                            (SUBGOAL_THEN
                               `(f:num->real^1->real^2) n x = g x`
                               SUBST1_TAC))
                         [then_
                            (then_ (FIRST_X_ASSUM MATCH_MP_TAC)
                               (REWRITE_TAC [UNIONS_GSPEC])) (ASM SET_TAC []);
                         then_
                           (then_
                              (FIRST_X_ASSUM
                                 ((o) MATCH_MP_TAC
                                    (MATCH_MP
                                       (SET_RULE
                                          `c = {k n | n IN (:num)}
          ==> ~(?n. x IN k n) /\ (~(g(x) IN t) ==> x IN UNIONS c)
              ==> g x IN t`))))
                              (ASM_REWRITE_TAC [GSYM UNIONS_COMPONENTS]))
                           (ASM SET_TAC [])]];
                    ALL_TAC]) (MATCH_MP_TAC SUBSET_ANTISYM)) CONJ_TAC)
           [then_
              (then_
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
                                                  (then_
                                                     (then_
                                                        (MATCH_MP_TAC
                                                           HULL_MINIMAL)
                                                        (REWRITE_TAC
                                                           [CONVEX_CONVEX_HULL]))
                                                     (GEN_REWRITE_TAC
                                                        LAND_CONV
                                                        [path_image]))
                                                  (REWRITE_TAC
                                                     [SUBSET;
                                                     FORALL_IN_IMAGE]))
                                               (X_GEN_TAC
                                                  `x:real^1`))
                                            DISCH_TAC)
                                         (REMOVE_THEN "*"
                                            ((o) MP_TAC
                                               (SPEC `x:real^1`))))
                                      (ASM_REWRITE_TAC
                                         [EVENTUALLY_SEQUENTIALLY]))
                                   (DISCH_THEN
                                      (X_CHOOSE_THEN `n:num`
                                         ((o) MP_TAC
                                            (SPEC `n:num`)))))
                                (REWRITE_TAC [LE_REFL]))
                             (DISCH_THEN ((o) SUBST1_TAC SYM)))
                          (SUBGOAL_THEN
                             `convex hull path_image g =
      convex hull path_image((f:num->real^1->real^2) n)`
                             SUBST1_TAC)) [ASM_MESON_TAC []; ALL_TAC])
                    (MATCH_MP_TAC HULL_INC)) (REWRITE_TAC [path_image]))
              (ASM SET_TAC []);
           ALL_TAC])
        (TRANS_TAC SUBSET_TRANS
           `convex hull IMAGE (g:real^1->real^2)
    (interval[vec 0,vec 1] DIFF UNIONS {interval(a n,b n) | n IN (:num)})`))
     CONJ_TAC)
  [then_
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
                                            (MATCH_MP_TAC
                                               (SET_RULE
                                                  `s = t ==> s SUBSET t`))
                                            (MATCH_MP_TAC
                                               CONVEX_HULL_REDUNDANT_SUBSET))
                                         (ASM_SIMP_TAC
                                            [COMPACT_PATH_IMAGE;
                                            SIMPLE_PATH_IMP_PATH]))
                                      (REWRITE_TAC [path_image])) CONJ_TAC)
                                [SET_TAC []; ALL_TAC])
                             (REWRITE_TAC [GSYM SET_DIFF_FRONTIER]))
                          (MATCH_MP_TAC
                             (SET_RULE
                                `p SUBSET c /\ DISJOINT (p DIFF q) f
      ==> p DIFF q SUBSET c DIFF f`)))
                       (REWRITE_TAC [HULL_SUBSET]))
                    (MATCH_MP_TAC
                       (SET_RULE
                          `(!x. x IN k /\ x IN j ==> ~(g x IN t))
      ==> DISJOINT (IMAGE g k DIFF IMAGE g (k DIFF j)) t`)))
                 (X_GEN_TAC `x:real^1`))
              (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))
           (FIRST_ASSUM
              (fun th ->
                 GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) RAND_CONV)
                   [SYM th])))
        (REWRITE_TAC [GSYM UNIONS_COMPONENTS; GSYM path_image]))
     (ASM SET_TAC []);
  then_
    (then_
       (then_
          (then_
             (then_
                (then_
                   (then_
                      (then_
                         (then_
                            (then_
                               (then_
                                  (then_
                                     (then_ (MATCH_MP_TAC HULL_MONO)
                                        (REWRITE_TAC [path_image]))
                                     (MATCH_MP_TAC
                                        (SET_RULE
                                           `(!x. x IN k DIFF j ==> h x = g x)
      ==> IMAGE g (k DIFF j) SUBSET IMAGE h k`)))
                                  (X_GEN_TAC `x:real^1`))
                               (SIMP_TAC
                                  [UNIONS_GSPEC;
                                  IN_DIFF;
                                  NOT_EXISTS_THM;
                                  IN_ELIM_THM;
                                  IN_UNIV])) STRIP_TAC)
                         (REMOVE_THEN "*"
                            ((o) MP_TAC (SPEC `x:real^1`))))
                      (ASM_REWRITE_TAC [EVENTUALLY_SEQUENTIALLY]))
                   (DISCH_THEN
                      (X_CHOOSE_THEN `n:num`
                         ((o) MP_TAC (SPEC `n:num`)))))
                (REWRITE_TAC [LE_REFL])) (DISCH_THEN ((o) SUBST1_TAC SYM)))
          (FIRST_X_ASSUM MATCH_MP_TAC)) (REWRITE_TAC [UNIONS_GSPEC]))
    (ASM SET_TAC [])];
|miz}));;

let ISOPERIMETRIC_CONVEXIFICATION_1 = Miz3_inline.prove
 (`!g:real^1->real^2.
        rectifiable_path g /\
        simple_path g /\
        pathfinish g = pathstart g /\
        ~convex(inside(path_image g))
        ==> ?h:real^1->real^2.
                rectifiable_path h /\
                simple_path h /\
                pathfinish h = pathstart h /\
                path_length h <= path_length g /\
                convex hull path_image h = convex hull path_image g /\
                path_image h = frontier (convex hull path_image g) /\
                measure(inside(path_image g)) < measure(inside(path_image h))`,
  ("@binding:100/isoperimetric.ml:3063:4:ISOPERIMETRIC_CONVEXIFICATION_1:0", {miz|!(g :real^1->real^2).
    rectifiable_path (g :real^1->real^2) /\
    simple_path (g :real^1->real^2) /\
    pathfinish (g :real^1->real^2) = pathstart (g :real^1->real^2) /\
    ~convex (inside (path_image (g :real^1->real^2)))
    ==> (?h.
             rectifiable_path h /\
             simple_path h /\
             pathfinish h = pathstart h /\
             real_le (path_length h) (path_length (g :real^1->real^2)) /\
             convex hull path_image h =
             convex hull path_image (g :real^1->real^2) /\
             path_image h =
             frontier (convex hull path_image (g :real^1->real^2)) /\
             real_lt
             (measure (inside (path_image (g :real^1->real^2))))
             (measure (inside (path_image h)))) [1]
proof
  !(g :real^1->real^2).
      ~convex (inside (path_image (g :real^1->real^2)))
      ==> pathfinish (g :real^1->real^2) =
          pathstart (g :real^1->real^2)
      ==> simple_path (g :real^1->real^2)
      ==> rectifiable_path (g :real^1->real^2)
      ==> (?h.
               rectifiable_path h /\
               simple_path h /\
               pathfinish h = pathstart h /\
               real_le (path_length h)
               (path_length (g :real^1->real^2)) /\
               convex hull path_image h =
               convex hull path_image (g :real^1->real^2) /\
               path_image h =
               frontier (convex hull path_image (g :real^1->real^2)) /\
               real_lt
               (measure (inside (path_image (g :real^1->real^2))))
               (measure (inside (path_image h)))) [2]
  proof
    let g be real^1->real^2;
    assume ~convex (inside (path_image g)) [3];
    assume pathfinish g = pathstart g [4];
    assume simple_path g [5];
    assume rectifiable_path g [6];
    !h.
    rectifiable_path h /\
    simple_path h /\
    pathfinish h = pathstart h /\
    real_le (path_length h) (path_length g) /\
    convex hull path_image h = convex hull path_image g /\
    path_image h = frontier (convex hull path_image g)
    ==> rectifiable_path h /\
    simple_path h /\
    pathfinish h = pathstart h /\
    real_le (path_length h) (path_length g) /\
    convex hull path_image h = convex hull path_image g /\
    path_image h = frontier (convex hull path_image g) /\
    real_lt (measure (inside (path_image g)))
    (measure (inside (path_image h))) [7]
    proof
      let h be real^1->real^2;
      path_image h = frontier (convex hull path_image g)
      ==> convex hull path_image h = convex hull path_image g
      ==> real_le (path_length h) (path_length g)
      ==> pathfinish h = pathstart h
      ==> simple_path h
      ==> rectifiable_path h
      ==> rectifiable_path h /\
          simple_path h /\
          pathfinish h = pathstart h /\
          real_le (path_length h) (path_length g) /\
          convex hull path_image h = convex hull path_image g /\
          path_image h = frontier (convex hull path_image g) /\
          real_lt (measure (inside (path_image g)))
          (measure (inside (path_image h))) [8]
      proof
        assume path_image h = frontier (convex hull path_image g) [9];
        assume convex hull path_image h = convex hull path_image g [10];
        assume real_le (path_length h) (path_length g) [11];
        assume pathfinish h = pathstart h [12];
        assume simple_path h [13];
        assume rectifiable_path h [14];
        inside (path_image g) SUBSET
        interior (convex hull path_image g) [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [INSIDE_SUBSET_INTERIOR_CONVEX_HULL]),6,5,4,3,14,13,12,11,10,9;
        measurable (inside (frontier (convex hull path_image g))) /\
        measurable (inside (path_image g)) /\
        inside (path_image g) SUBSET
        inside (frontier (convex hull path_image g)) [16] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM ((o) CONV_TAC (GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 6))
  [MEASURABLE_INSIDE;
  COMPACT_PATH_IMAGE;
  SIMPLE_PATH_IMP_PATH;
  COMPACT_FRONTIER;
  COMPACT_CONVEX_HULL;
  INSIDE_FRONTIER_EQ_INTERIOR;
  CONVEX_CONVEX_HULL;
  BOUNDED_CONVEX_HULL;
  BOUNDED_PATH_IMAGE;
  SIMPLE_PATH_IMP_PATH;
  MEASURABLE_MEASURE_POS_LT;
  MEASURABLE_DIFF;
  MEASURABLE_INTERIOR]),6,5,4,3,14,13,12,11,10,9,15;
        path_image g SUBSET frontier (convex hull path_image g) ==> F [17]
        proof
          assume path_image g SUBSET
                 frontier (convex hull path_image g) [18];
          frontier (convex hull path_image g) SUBSET
          frontier (convex hull frontier (convex hull path_image g))
          ==> path_image h =
              frontier
              (convex hull frontier (convex hull path_image g))
          ==> convex hull path_image h =
              convex hull frontier (convex hull path_image g)
          ==> real_le (path_length h) (path_length g)
          ==> pathfinish h = pathstart h
          ==> simple_path h
          ==> rectifiable_path h
          ==> ~convex (inside (frontier (convex hull path_image g)))
          ==> F [19]
          proof
            assume frontier (convex hull path_image g) SUBSET
                   frontier
                   (convex hull frontier (convex hull path_image g)) [20];
            assume path_image h =
                   frontier
                   (convex hull frontier (convex hull path_image g)) [21];
            assume convex hull path_image h =
                   convex hull frontier (convex hull path_image g) [22];
            assume real_le (path_length h) (path_length g) [23];
            assume pathfinish h = pathstart h [24];
            assume simple_path h [25];
            assume rectifiable_path h [26];
            assume ~convex
                    (inside (frontier (convex hull path_image g))) [27];
            convex (inside (frontier (convex hull path_image g))) [28] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM ((o) CONV_TAC (GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 4))
  [INSIDE_FRONTIER_EQ_INTERIOR;
  CONVEX_CONVEX_HULL;
  BOUNDED_CONVEX_HULL;
  BOUNDED_PATH_IMAGE;
  SIMPLE_PATH_IMP_PATH;
  CONVEX_INTERIOR]),6,5,4,26,25,24,23,22,21,20;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC (MATCH_MP (TAUT (parse_term "~p ==> p ==> F"))))),6,5,4,27,26,25,24,23,22,21,20,28;
          ~(frontier (convex hull path_image g) = path_image g) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),6,5,4,3,14,13,12,11,10,9,18,19;
          (simple_path g /\
           pathfinish g = pathstart g /\
           path_image g SUBSET frontier (convex hull path_image g)
           ==> frontier (convex hull path_image g) = path_image g)
          ==> F [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,14,13,12,11,10,9,18,29;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "g:real^1->real^2") lemma3)),6,5,4,3,14,13,12,11,10,9,18,30;
        ~(path_image g SUBSET frontier (convex hull path_image g)) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,14,13,12,11,10,9,17;
        path_image g SUBSET convex hull path_image g /\
        ~(path_image g SUBSET frontier (convex hull path_image g)) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HULL_SUBSET]),6,5,4,3,14,13,12,11,10,9,31;
        ~(path_image g INTER
          (convex hull path_image g DIFF
           frontier (convex hull path_image g)) =
          {}) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "p SUBSET c /\\ ~(p SUBSET f) ==> ~(p INTER (c DIFF f) = {})"))),6,5,4,3,14,13,12,11,10,9,32;
        ~(path_image g INTER interior (convex hull path_image g) = {}) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SET_DIFF_FRONTIER]),6,5,4,3,14,13,12,11,10,9,33;
        !x.
            x IN path_image g
            ==> (?e.
                     real_lt (real_of_num 0) e /\
                     ball (x,e) SUBSET convex hull path_image g)
            ==> (?x e.
                     real_lt (real_of_num 0) e /\
                     ball (x,e) SUBSET
                     interior (convex hull path_image g) DIFF
                     inside (path_image g)) [35]
        proof
          let x be real^2;
          assume x IN path_image g [36];
          !e.
              ball (x,e) SUBSET convex hull path_image g
              ==> real_lt (real_of_num 0) e
              ==> (?x e.
                       real_lt (real_of_num 0) e /\
                       ball (x,e) SUBSET
                       interior (convex hull path_image g) DIFF
                       inside (path_image g)) [37]
          proof
            let e be real;
            assume ball (x,e) SUBSET convex hull path_image g [38];
            assume real_lt (real_of_num 0) e [39];
            !y.
                y IN outside (path_image g) /\
                real_lt (distance (x,y)) (real_div e (real_of_num 2))
                ==> (?e.
                         real_lt (real_of_num 0) e /\
                         ball (y,e) SUBSET
                         interior (convex hull path_image g) DIFF
                         inside (path_image g)) [40]
            proof
              let y be real^2;
              real_lt (distance (x,y)) (real_div e (real_of_num 2))
              ==> y IN outside (path_image g)
              ==> (?e.
                       real_lt (real_of_num 0) e /\
                       ball (y,e) SUBSET
                       interior (convex hull path_image g) DIFF
                       inside (path_image g)) [41]
              proof
                assume real_lt (distance (x,y))
                       (real_div e (real_of_num 2)) [42];
                assume y IN outside (path_image g) [43];
                !d.
                    ball (y,d) SUBSET outside (path_image g)
                    ==> real_lt (real_of_num 0) d
                    ==> (?e.
                             real_lt (real_of_num 0) e /\
                             ball (y,e) SUBSET
                             interior (convex hull path_image g) DIFF
                             inside (path_image g)) [44]
                proof
                  let d be real;
                  assume ball (y,d) SUBSET outside (path_image g) [45];
                  assume real_lt (real_of_num 0) d [46];
                  inside (path_image g) INTER outside (path_image g) =
                  {} [47]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [INSIDE_INTER_OUTSIDE]),6,5,4,3,14,13,12,11,10,9,36,39,38,43,42,46;
                  DISJOINT (ball (y,d)) (inside (path_image g)) [48]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (SET_RULE
           (parse_term "b SUBSET t ==> s INTER t = {} ==> DISJOINT b s"))))),6,5,4,3,14,13,12,11,10,9,36,39,38,43,42,46,45,47;
                  real_lt (distance (x,y)) (real_div e (real_of_num 2))
                  ==> (!x'.
                           real_lt (distance (y,x'))
                           (real_div e (real_of_num 2))
                           ==> real_lt (distance (x,x')) e) [49]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC NORM_ARITH),6,5,4,3,14,13,12,11,10,9,36,39,38,43,46,45;
                  real_lt (distance (x,y)) (real_div e (real_of_num 2))
                  ==> ball (y,real_div e (real_of_num 2)) SUBSET
                      ball (x,e) [50]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_BALL]),6,5,4,3,14,13,12,11,10,9,36,39,38,43,46,45,49;
                  ball (y,real_div e (real_of_num 2)) SUBSET ball (x,e) [51]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "dist(x:real^2,y) < e / &2")),6,5,4,3,14,13,12,11,10,9,36,39,38,43,42,46,45,50;
                  ball (y,real_div e (real_of_num 2)) SUBSET ball (x,e) /\
                  ball (x,e) SUBSET convex hull path_image g [52]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,14,13,12,11,10,9,36,39,38,43,42,46,45,51;
                  ball (y,real_div e (real_of_num 2)) SUBSET
                  convex hull path_image g [53]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC SUBSET_TRANS (parse_term "ball(x:real^2,e)")),6,5,4,3,14,13,12,11,10,9,36,39,38,43,42,46,45,52;
                  ball (y,real_div e (real_of_num 2)) SUBSET
                  convex hull path_image g /\
                  open (ball (y,real_div e (real_of_num 2))) [54]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [OPEN_BALL]),6,5,4,3,14,13,12,11,10,9,36,39,38,43,42,46,45,53;
                  ball (y,real_div e (real_of_num 2)) SUBSET
                  interior (convex hull path_image g) [55]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERIOR_MAXIMAL),6,5,4,3,14,13,12,11,10,9,36,39,38,43,42,46,45,54;
                  DISJOINT (ball (y,d)) (inside (path_image g)) /\
                  ball (y,real_div e (real_of_num 2)) SUBSET
                  interior (convex hull path_image g) [56]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,14,13,12,11,10,9,36,39,38,43,42,46,45,48,55;
                  ball (y,d) INTER ball (y,real_div e (real_of_num 2)) SUBSET
                  interior (convex hull path_image g) DIFF
                  inside (path_image g) [57]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term "DISJOINT s v /\\ t SUBSET u ==> s INTER t SUBSET u DIFF v"))),6,5,4,3,14,13,12,11,10,9,36,39,38,43,42,46,45,56;
                  real_lt (real_of_num 0)
                  (real_min d (real_div e (real_of_num 2))) /\
                  ball (y,real_min d (real_div e (real_of_num 2))) SUBSET
                  interior (convex hull path_image g) DIFF
                  inside (path_image g) [58]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_LT_MIN; BALL_MIN_INTER; REAL_HALF]),6,5,4,3,14,13,12,11,10,9,36,39,38,43,42,46,45,57;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "min d (e / &2)")),6,5,4,3,14,13,12,11,10,9,36,39,38,43,42,46,45,58;
                (?e.
                     real_lt (real_of_num 0) e /\
                     ball (y,e) SUBSET outside (path_image g))
                ==> (?e.
                         real_lt (real_of_num 0) e /\
                         ball (y,e) SUBSET
                         interior (convex hull path_image g) DIFF
                         inside (path_image g)) [59]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:real") STRIP_ASSUME_TAC)),6,5,4,3,14,13,12,11,10,9,36,39,38,43,42,44;
                (y IN outside (path_image g)
                 ==> (?e.
                          real_lt (real_of_num 0) e /\
                          ball (y,e) SUBSET outside (path_image g)))
                ==> (?e.
                         real_lt (real_of_num 0) e /\
                         ball (y,e) SUBSET
                         interior (convex hull path_image g) DIFF
                         inside (path_image g)) [60]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,14,13,12,11,10,9,36,39,38,43,42,59;
                (!x.
                     x IN outside (path_image g)
                     ==> (?e.
                              real_lt (real_of_num 0) e /\
                              ball (x,e) SUBSET outside (path_image g)))
                ==> (?e.
                         real_lt (real_of_num 0) e /\
                         ball (y,e) SUBSET
                         interior (convex hull path_image g) DIFF
                         inside (path_image g)) [61]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "y:real^2")))),6,5,4,3,14,13,12,11,10,9,36,39,38,43,42,60;
                open (outside (path_image g))
                ==> (?e.
                         real_lt (real_of_num 0) e /\
                         ball (y,e) SUBSET
                         interior (convex hull path_image g) DIFF
                         inside (path_image g)) [62]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [OPEN_CONTAINS_BALL]),6,5,4,3,14,13,12,11,10,9,36,39,38,43,42,61;
                (closed (path_image g)
                 ==> open (outside (path_image g)))
                ==> (?e.
                         real_lt (real_of_num 0) e /\
                         ball (y,e) SUBSET
                         interior (convex hull path_image g) DIFF
                         inside (path_image g)) [63]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CLOSED_PATH_IMAGE; SIMPLE_PATH_IMP_PATH]),6,5,4,3,14,13,12,11,10,9,36,39,38,43,42,62;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "path_image g:real^2->bool") OPEN_OUTSIDE)),6,5,4,3,14,13,12,11,10,9,36,39,38,43,42,63;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,14,13,12,11,10,9,36,39,38,41;
            !x'.
                x' IN outside (path_image g) /\
                real_lt (distance (x,x')) (real_div e (real_of_num 2))
                ==> (?e.
                         real_lt (real_of_num 0) e /\
                         ball (x',e) SUBSET
                         interior (convex hull path_image g) DIFF
                         inside (path_image g)) [64]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:real^2")),6,5,4,3,14,13,12,11,10,9,36,39,38,40;
            (?x'.
                 x' IN outside (path_image g) /\
                 real_lt (distance (x,x')) (real_div e (real_of_num 2)))
            ==> (?x e.
                     real_lt (real_of_num 0) e /\
                     ball (x,e) SUBSET
                     interior (convex hull path_image g) DIFF
                     inside (path_image g)) [65]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),6,5,4,3,14,13,12,11,10,9,36,39,38,64;
            (?x'.
                 x' IN outside (path_image g) /\
                 real_lt (distance (x,x')) (real_div e (real_of_num 2))) /\
            (?x'.
                 ~(x' IN outside (path_image g)) /\
                 real_lt (distance (x,x')) (real_div e (real_of_num 2)))
            ==> (?x e.
                     real_lt (real_of_num 0) e /\
                     ball (x,e) SUBSET
                     interior (convex hull path_image g) DIFF
                     inside (path_image g)) [66]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT1)),6,5,4,3,14,13,12,11,10,9,36,39,38,65;
            (real_lt (real_of_num 0) (real_div e (real_of_num 2))
             ==> (?x'.
                      x' IN outside (path_image g) /\
                      real_lt (distance (x,x'))
                      (real_div e (real_of_num 2))) /\
                 (?x'.
                      ~(x' IN outside (path_image g)) /\
                      real_lt (distance (x,x'))
                      (real_div e (real_of_num 2))))
            ==> (?x e.
                     real_lt (real_of_num 0) e /\
                     ball (x,e) SUBSET
                     interior (convex hull path_image g) DIFF
                     inside (path_image g)) [67]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_HALF]),6,5,4,3,14,13,12,11,10,9,36,39,38,66;
            (!e.
                 real_lt (real_of_num 0) e
                 ==> (?x'.
                          x' IN outside (path_image g) /\
                          real_lt (distance (x,x')) e) /\
                     (?x'.
                          ~(x' IN outside (path_image g)) /\
                          real_lt (distance (x,x')) e))
            ==> (?x e.
                     real_lt (real_of_num 0) e /\
                     ball (x,e) SUBSET
                     interior (convex hull path_image g) DIFF
                     inside (path_image g)) [68]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "e / &2")))),6,5,4,3,14,13,12,11,10,9,36,39,38,67;
            (x IN frontier (outside (path_image g))) =
            (x IN path_image g)
            ==> (?x e.
                     real_lt (real_of_num 0) e /\
                     ball (x,e) SUBSET
                     interior (convex hull path_image g) DIFF
                     inside (path_image g)) [69]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FRONTIER_STRADDLE]),6,5,4,3,14,13,12,11,10,9,36,39,38,68;
            (!x.
                 (x IN frontier (outside (path_image g))) =
                 (x IN path_image g))
            ==> (?x e.
                     real_lt (real_of_num 0) e /\
                     ball (x,e) SUBSET
                     interior (convex hull path_image g) DIFF
                     inside (path_image g)) [70]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "x:real^2")))),6,5,4,3,14,13,12,11,10,9,36,39,38,69;
            frontier (outside (path_image g)) = path_image g
            ==> (?x e.
                     real_lt (real_of_num 0) e /\
                     ball (x,e) SUBSET
                     interior (convex hull path_image g) DIFF
                     inside (path_image g)) [71]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [EXTENSION]),6,5,4,3,14,13,12,11,10,9,36,39,38,70;
            ~(inside (path_image g) = {}) /\
            open (inside (path_image g)) /\
            connected (inside (path_image g)) /\
            ~(outside (path_image g) = {}) /\
            open (outside (path_image g)) /\
            connected (outside (path_image g)) /\
            bounded (inside (path_image g)) /\
            ~bounded (outside (path_image g)) /\
            inside (path_image g) INTER outside (path_image g) = {} /\
            inside (path_image g) UNION outside (path_image g) =
            (:real^2) DIFF path_image g /\
            frontier (inside (path_image g)) = path_image g /\
            frontier (outside (path_image g)) = path_image g
            ==> (?x e.
                     real_lt (real_of_num 0) e /\
                     ball (x,e) SUBSET
                     interior (convex hull path_image g) DIFF
                     inside (path_image g)) [72]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC last) CONJUNCTS)),6,5,4,3,14,13,12,11,10,9,36,39,38,71;
            (simple_path g /\ pathfinish g = pathstart g
             ==> ~(inside (path_image g) = {}) /\
                 open (inside (path_image g)) /\
                 connected (inside (path_image g)) /\
                 ~(outside (path_image g) = {}) /\
                 open (outside (path_image g)) /\
                 connected (outside (path_image g)) /\
                 bounded (inside (path_image g)) /\
                 ~bounded (outside (path_image g)) /\
                 inside (path_image g) INTER outside (path_image g) =
                 {} /\
                 inside (path_image g) UNION outside (path_image g) =
                 (:real^2) DIFF path_image g /\
                 frontier (inside (path_image g)) = path_image g /\
                 frontier (outside (path_image g)) = path_image g)
            ==> (?x e.
                     real_lt (real_of_num 0) e /\
                     ball (x,e) SUBSET
                     interior (convex hull path_image g) DIFF
                     inside (path_image g)) [73]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,14,13,12,11,10,9,36,39,38,72;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "g:real^1->real^2") JORDAN_INSIDE_OUTSIDE)),6,5,4,3,14,13,12,11,10,9,36,39,38,73;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "e:real") STRIP_ASSUME_TAC)),6,5,4,3,14,13,12,11,10,9,36,37;
        (?x.
             x IN path_image g /\
             (?e.
                  real_lt (real_of_num 0) e /\
                  ball (x,e) SUBSET convex hull path_image g))
        ==> (?x e.
                 real_lt (real_of_num 0) e /\
                 ball (x,e) SUBSET
                 interior (convex hull path_image g) DIFF
                 inside (path_image g)) [74]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "x:real^2") (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),6,5,4,3,14,13,12,11,10,9,35;
        ~(path_image g INTER interior (convex hull path_image g) = {})
        ==> interior
            (interior (convex hull path_image g) DIFF
             inside (path_image g)) =
            {}
        ==> F [75]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MEMBER_NOT_EMPTY; IN_INTER; IN_INTERIOR]),6,5,4,3,14,13,12,11,10,9,74;
        interior
        (interior (convex hull path_image g) DIFF
         inside (path_image g)) =
        {}
        ==> F [76] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "~(path_image g INTER interior(convex hull path_image g):real^2->bool = {})")
  MP_TAC),6,5,4,3,14,13,12,11,10,9,34,75;
        ~negligible
         (interior (convex hull path_image g) DIFF
          inside (path_image g)) [77]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP NEGLIGIBLE_EMPTY_INTERIOR))),6,5,4,3,14,13,12,11,10,9,76;
        real_lt (real_of_num 0)
        (measure
        (inside (frontier (convex hull path_image g)) DIFF
         inside (path_image g))) [78] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM ((o) CONV_TAC (GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 6))
  [MEASURABLE_INSIDE;
  COMPACT_PATH_IMAGE;
  SIMPLE_PATH_IMP_PATH;
  COMPACT_FRONTIER;
  COMPACT_CONVEX_HULL;
  INSIDE_FRONTIER_EQ_INTERIOR;
  CONVEX_CONVEX_HULL;
  BOUNDED_CONVEX_HULL;
  BOUNDED_PATH_IMAGE;
  SIMPLE_PATH_IMP_PATH;
  MEASURABLE_MEASURE_POS_LT;
  MEASURABLE_DIFF;
  MEASURABLE_INTERIOR]),6,5,4,3,14,13,12,11,10,9,77;
        measure
        (inside (frontier (convex hull path_image g)) DIFF
         inside (path_image g)) =
        real_sub
        (measure (inside (frontier (convex hull path_image g))))
        (measure (inside (path_image g)))
        ==> real_lt (real_of_num 0)
            (real_sub
             (measure (inside (frontier (convex hull path_image g))))
            (measure (inside (path_image g)))) [79]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),6,5,4,3,14,13,12,11,10,9,78;
        (measurable (inside (frontier (convex hull path_image g))) /\
         measurable (inside (path_image g)) /\
         inside (path_image g) SUBSET
         inside (frontier (convex hull path_image g))
         ==> measure
             (inside (frontier (convex hull path_image g)) DIFF
              inside (path_image g)) =
             real_sub
             (measure (inside (frontier (convex hull path_image g))))
             (measure (inside (path_image g))))
        ==> real_lt (real_of_num 0)
            (real_sub
             (measure (inside (frontier (convex hull path_image g))))
            (measure (inside (path_image g)))) [80]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,3,14,13,12,11,10,9,16,79;
        real_lt (real_of_num 0)
        (real_sub
         (measure (inside (frontier (convex hull path_image g))))
        (measure (inside (path_image g)))) [81] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (W
  ((o)
     ((o) ((o) MP_TAC (PART_MATCH ((o) rand rand) MEASURE_DIFF_SUBSET)) rand)
     snd)),6,5,4,3,14,13,12,11,10,9,80;
        real_lt (measure (inside (path_image g)))
        (measure (inside (frontier (convex hull path_image g)))) [82]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM REAL_SUB_LT]),6,5,4,3,14,13,12,11,10,9,81;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,14,13,12,11,10,9,82;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,8;
    (?h.
    rectifiable_path h /\
    simple_path h /\
    pathfinish h = pathstart h /\
    real_le (path_length h) (path_length g) /\
    convex hull path_image h = convex hull path_image g /\
    path_image h = frontier (convex hull path_image g))
    ==> (?h.
    rectifiable_path h /\
    simple_path h /\
    pathfinish h = pathstart h /\
    real_le (path_length h) (path_length g) /\
    convex hull path_image h = convex hull path_image g /\
    path_image h = frontier (convex hull path_image g) /\
    real_lt (measure (inside (path_image g)))
    (measure (inside (path_image h)))) [83]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),6,5,4,3,7;
    (rectifiable_path g /\ simple_path g /\ pathfinish g = pathstart g
    ==> (?h.
    rectifiable_path h /\
    simple_path h /\
    pathfinish h = pathstart h /\
    real_le (path_length h) (path_length g) /\
    convex hull path_image h = convex hull path_image g /\
    path_image h = frontier (convex hull path_image g)))
    ==> (?h.
    rectifiable_path h /\
    simple_path h /\
    pathfinish h = pathstart h /\
    real_le (path_length h) (path_length g) /\
    convex hull path_image h = convex hull path_image g /\
    path_image h = frontier (convex hull path_image g) /\
    real_lt (measure (inside (path_image g)))
    (measure (inside (path_image h)))) [84]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,83;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "g:real^1->real^2") ISOPERIMETRIC_CONVEXIFICATION)),6,5,4,3,84;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The grand finale.                                                         *)
(* ------------------------------------------------------------------------- *)

let ISOPERIMETRIC_THEOREM = Miz3_inline.prove
 (`!L g:real^1->real^2.
        rectifiable_path g /\
        simple_path g /\
        pathfinish g = pathstart g /\
        path_length g = L
        ==> measure(inside(path_image g)) <= L pow 2 / (&4 * pi) /\
            (measure(inside(path_image g)) =  L pow 2 / (&4 * pi)
             ==> ?a r. path_image g = sphere(a,r))`,
  ("@binding:100/isoperimetric.ml:3139:4:ISOPERIMETRIC_THEOREM:0", {miz|!L (g:real^1->real^2). (rectifiable_path g /\
simple_path g /\
pathfinish g = pathstart g /\
path_length g = L
==> measure (inside (path_image g)) <= L pow 2 / (&4 * pi) /\
    (measure (inside (path_image g)) = L pow 2 / (&4 * pi)
     ==> (exists a r. path_image g = sphere (a,r))))
proof
  let L be real;
  let g be real^1->real^2;
  assume rectifiable_path g /\
  simple_path g /\
  pathfinish g = pathstart g /\
  path_length g = L [hyp];
  rectifiable_path g [part] by MESON_TAC, hyp;
  simple_path g [part2] by MESON_TAC, hyp;
  pathfinish g = pathstart g [part3] by MESON_TAC, hyp;
  path_length g = L [part4] by MESON_TAC, hyp;
  path g [fact] by (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP SIMPLE_PATH_IMP_PATH)) THEN FIRST_ASSUM ACCEPT_TAC), part, part2, part3, part4;
  cases;
  suppose convex (inside (path_image g)) [case_hyp];
  qed by ASM_MESON_TAC [ISOPERIMETRIC_THEOREM_CONVEX], part, part2, part3, part4, fact, case_hyp;
  suppose ~convex (inside (path_image g)) [case_hyp2];
    now [sufficient3]
      let h be real^1->real^2;
      assume rectifiable_path h [hyp2];
      assume simple_path h [hyp3];
      assume pathfinish h = pathstart h [hyp4];
      assume path_length h <= L [hyp5];
      assume convex hull path_image h = convex hull path_image g [hyp6];
      assume path_image h = frontier (convex hull path_image g) [hyp7];
      assume measure (inside (path_image g)) < measure (inside (path_image h)) [hyp8];
      thus measure (inside (path_image g)) <= L pow 2 / (&4 * pi) /\
      (measure (inside (path_image g)) = L pow 2 / (&4 * pi)
       ==> (exists a r. path_image g = sphere (a,r)))
      proof
        rectifiable_path h /\
        simple_path h /\
        pathfinish h = pathstart h /\
        convex (inside (path_image h)) /\
        path_length h = path_length h [first] by ASM_SIMP_TAC
          [INSIDE_FRONTIER_EQ_INTERIOR;
          CONVEX_CONVEX_HULL;
          BOUNDED_CONVEX_HULL;
          BOUNDED_PATH_IMAGE;
          CONVEX_INTERIOR], part, part2, part3, part4, fact, case_hyp2, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8;
        measure (inside (path_image h)) <= path_length h pow 2 / (&4 * pi) /\
        (measure (inside (path_image h)) = path_length h pow 2 / (&4 * pi)
         ==> (exists a r. path_image h = sphere (a,r)))
        ==> measure (inside (path_image g)) <= L pow 2 / (&4 * pi) /\
            (measure (inside (path_image g)) = L pow 2 / (&4 * pi)
             ==> (exists a r. path_image g = sphere (a,r))) [second]
        proof
          &0 <= path_length h /\ path_length h <= L [sufficient10] by ASM_SIMP_TAC [PATH_LENGTH_POS_LE], part, part2, part3, part4, fact, case_hyp2, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8;
          abs (path_length h) <= abs L [sufficient9] by MATCH_MP_TAC
            (REAL_ARITH `&0 <= x /\ x <= y ==> abs x <= abs y`), sufficient10;
          path_length h pow 2 <= L pow 2 [sufficient8] by REWRITE_TAC [GSYM REAL_LE_SQUARE_ABS], sufficient9;
          measure (inside (path_image g)) < measure (inside (path_image h)) /\
          path_length h pow 2 / (&4 * pi) <= L pow 2 / (&4 * pi) [sufficient7] by ASM_SIMP_TAC
            [REAL_LE_DIV2_EQ; PI_POS; REAL_ARITH `&0 < &4 * x <=> &0 < x`], part, part2, part3, part4, fact, case_hyp2, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient8;
          measure (inside (path_image h)) <= path_length h pow 2 / (&4 * pi)
          ==> measure (inside (path_image g)) < L pow 2 / (&4 * pi) [sufficient6] by MATCH_MP_TAC
            (REAL_ARITH `g:real < h /\ m <= l ==> h <= m ==> g < l`), sufficient7;
          measure (inside (path_image h)) <= path_length h pow 2 / (&4 * pi)
          ==> measure (inside (path_image g)) <= L pow 2 / (&4 * pi) /\
              ~(measure (inside (path_image g)) = L pow 2 / (&4 * pi)) [sufficient5] by REWRITE_TAC [GSYM REAL_LT_LE], sufficient6;
        qed by MATCH_MP_TAC
          (TAUT `(p ==> q /\ ~r) ==> (p /\ s ==> q /\ (r ==> t))`), sufficient5;
        (rectifiable_path h /\
         simple_path h /\
         pathfinish h = pathstart h /\
         convex (inside (path_image h)) /\
         path_length h = path_length h
         ==> measure (inside (path_image h)) <= path_length h pow 2 / (&4 * pi) /\
             (measure (inside (path_image h)) = path_length h pow 2 / (&4 * pi)
              ==> (exists a r. path_image h = sphere (a,r))))
        ==> measure (inside (path_image g)) <= L pow 2 / (&4 * pi) /\
            (measure (inside (path_image g)) = L pow 2 / (&4 * pi)
             ==> (exists a r. path_image g = sphere (a,r))) [sufficient4] by ANTS_TAC, part, part2, part3, part4, fact, case_hyp2, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, first, second;
      qed by MP_TAC
        (SPECL
           [`path_length(h:real^1->real^2)`;
           `h:real^1->real^2`] ISOPERIMETRIC_THEOREM_CONVEX), part, part2, part3, part4, fact, case_hyp2, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient4;
    end;
    (exists h.
         rectifiable_path h /\
         simple_path h /\
         pathfinish h = pathstart h /\
         path_length h <= L /\
         convex hull path_image h = convex hull path_image g /\
         path_image h = frontier (convex hull path_image g) /\
         measure (inside (path_image g)) < measure (inside (path_image h)))
    ==> measure (inside (path_image g)) <= L pow 2 / (&4 * pi) /\
        (measure (inside (path_image g)) = L pow 2 / (&4 * pi)
         ==> (exists a r. path_image g = sphere (a,r))) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `h:real^1->real^2` STRIP_ASSUME_TAC), part, part2, part3, part4, fact, case_hyp2, sufficient3;
    (rectifiable_path g /\
     simple_path g /\
     pathfinish g = pathstart g /\
     ~convex (inside (path_image g))
     ==> (exists h.
              rectifiable_path h /\
              simple_path h /\
              pathfinish h = pathstart h /\
              path_length h <= path_length g /\
              convex hull path_image h = convex hull path_image g /\
              path_image h = frontier (convex hull path_image g) /\
              measure (inside (path_image g)) <
              measure (inside (path_image h))))
    ==> measure (inside (path_image g)) <= L pow 2 / (&4 * pi) /\
        (measure (inside (path_image g)) = L pow 2 / (&4 * pi)
         ==> (exists a r. path_image g = sphere (a,r))) [sufficient] by ASM_REWRITE_TAC [], part, part2, part3, part4, fact, case_hyp2, sufficient2;
  qed by MP_TAC (SPEC `g:real^1->real^2` ISOPERIMETRIC_CONVEXIFICATION_1), part, part2, part3, part4, fact, case_hyp2, sufficient;
end;
|miz}));;
